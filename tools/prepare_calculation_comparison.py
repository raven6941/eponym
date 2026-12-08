#!/usr/bin/env python3
"""Verify and materialize solution-hidden #588 task bundles.

Bundles are source-only inputs. They deliberately omit Git metadata and the
producer repository; the study runner must provide the pinned compiler/tool
snapshot separately without exposing the hidden solution sources.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import sys
from pathlib import Path
from typing import Any

SCHEMA = "eponym.calculation-comparison-starter/v1"
BUNDLE_ROOT = Path("experiments/calculation-comparison/starter-bundles")
SOLUTION_DECLS = {
    "reversal": ("revAcc", "revAccCorrect", "revAccNil"),
    "fold-fusion": ("cataMapFusion",),
}
REQUIRED_DECLS = {
    "reversal": (("lib/reverse.ep", "reverse"),),
    "fold-fusion": (("lib/schemes.ep", "cataList"), ("lib/list.ep", "map")),
}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def bundle_digest(payload: dict[str, Any]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return sha256(canonical)


def read_manifest(root: Path) -> tuple[dict[str, Any], dict[str, str]]:
    try:
        manifest = json.loads((root / "bundle.json").read_text())
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"cannot read {root / 'bundle.json'}: {exc}") from exc
    if manifest.get("schema") != SCHEMA:
        raise ValueError(f"unsupported schema in {root / 'bundle.json'}")
    task = manifest.get("task")
    if task not in SOLUTION_DECLS:
        raise ValueError(f"unsupported task in {root / 'bundle.json'}: {task!r}")
    files = manifest.get("files")
    if not isinstance(files, dict) or not files:
        raise ValueError(f"manifest has no file map: {root / 'bundle.json'}")
    if any(Path(name).is_absolute() or ".." in Path(name).parts for name in files):
        raise ValueError(f"manifest contains an unsafe path: {root / 'bundle.json'}")
    payload = {key: value for key, value in manifest.items() if key != "bundleSha256"}
    actual_digest = bundle_digest(payload)
    if manifest.get("bundleSha256") != actual_digest:
        raise ValueError(f"manifest digest mismatch for {task}: {actual_digest}")
    return manifest, files


def validate_bundle(root: Path) -> tuple[str, str]:
    manifest, files = read_manifest(root)
    task = manifest["task"]
    expected = set(files) | {"bundle.json"}
    actual = {
        path.relative_to(root).as_posix()
        for path in root.rglob("*")
        if path.is_file()
    }
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        raise ValueError(f"{task} file set mismatch: missing={missing}, extra={extra}")
    if any(path.name == ".git" for path in root.rglob(".git")):
        raise ValueError(f"{task} bundle must not contain Git metadata")

    for name, expected_hash in files.items():
        file_path = root / name
        if file_path.is_symlink() or not file_path.is_file():
            raise ValueError(f"{task} manifest path is not a regular file: {name}")
        actual_hash = sha256(file_path.read_bytes())
        if actual_hash != expected_hash:
            raise ValueError(f"{task} hash mismatch for {name}: {actual_hash}")

    for name, declaration in REQUIRED_DECLS[task]:
        source = (root / name).read_text()
        if not re.search(rf"(?m)^\s*proc\s+{re.escape(declaration)}\b", source):
            raise ValueError(f"{task} required declaration missing: {name}:{declaration}")

    for name, declarations in ((n, SOLUTION_DECLS[task]) for n in files if n.endswith(".ep")):
        source = (root / name).read_text()
        for declaration in declarations:
            if re.search(rf"(?m)^\s*proc\s+{re.escape(declaration)}\b", source):
                raise ValueError(f"{task} solution declaration leaked into bundle: {name}:{declaration}")
        for imported in re.findall(r'(?m)^\s*import\s+"([^"]+)"', source):
            import_path = (root / name).parent / imported
            if not import_path.is_file():
                raise ValueError(f"{task} import is outside the bundle: {name} imports {imported}")

    return task, manifest["bundleSha256"]


def materialize(root: Path, destination: Path) -> tuple[str, str]:
    task, digest = validate_bundle(root)
    destination = destination.resolve()
    if destination.exists():
        raise ValueError(f"destination already exists: {destination}")
    if destination == root.resolve() or root.resolve() in destination.parents:
        raise ValueError("destination must be outside the source bundle")
    destination.mkdir(parents=True)
    for relative in [*read_manifest(root)[1], "bundle.json"]:
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / relative, target)
    copied_task, copied_digest = validate_bundle(destination)
    if (copied_task, copied_digest) != (task, digest):
        shutil.rmtree(destination)
        raise ValueError("materialized bundle failed validation")
    return task, digest


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true", help="validate both checked-in bundles")
    group.add_argument("--materialize", choices=sorted(SOLUTION_DECLS), help="copy one bundle to a new clean directory")
    parser.add_argument("--destination", type=Path, help="new destination directory for --materialize")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1], help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.materialize and args.destination is None:
        parser.error("--materialize requires --destination")
    if args.check and args.destination is not None:
        parser.error("--destination is only valid with --materialize")

    bundle_base = args.root / BUNDLE_ROOT
    try:
        if args.check:
            for task in sorted(SOLUTION_DECLS):
                name, digest = validate_bundle(bundle_base / task)
                print(f"{name}: {digest}")
            return 0
        name, digest = materialize(bundle_base / args.materialize, args.destination)
        print(f"materialized {name}: {digest} -> {args.destination.resolve()}")
        return 0
    except (OSError, ValueError) as exc:
        print(f"calculation-comparison bundle error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
