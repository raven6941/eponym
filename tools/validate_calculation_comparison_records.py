#!/usr/bin/env python3
"""Validate paired run records for the #588 calculation comparison pilot."""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

SCHEMA = "eponym.calculation-comparison-run/v1"
TASKS = {"reversal", "fold-fusion"}
ARMS = {"A", "B"}
REVERSAL_SIZES = {"100", "200", "400", "800", "1600"}
HEX_256 = re.compile(r"^[0-9a-f]{64}$")


class RecordError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RecordError(message)


def sha(value: Any, label: str) -> None:
    require(isinstance(value, str) and HEX_256.fullmatch(value) is not None,
            f"{label} must be a lowercase SHA-256 digest")


def integer(value: Any, label: str, minimum: int = 0) -> None:
    require(type(value) is int and value >= minimum,
            f"{label} must be an integer >= {minimum}")


def number(value: Any, label: str, minimum: float = 0) -> None:
    require(type(value) in (int, float) and value >= minimum,
            f"{label} must be a number >= {minimum}")


def validate_record(record: Any, source: str) -> dict[str, Any]:
    require(isinstance(record, dict), f"{source}: record must be a JSON object")
    require(record.get("schema") == SCHEMA, f"{source}: unsupported schema")
    require(isinstance(record.get("studyId"), str) and record["studyId"],
            f"{source}: studyId is required")
    require(record.get("task") in TASKS, f"{source}: task must be reversal or fold-fusion")
    require(isinstance(record.get("pairId"), str) and record["pairId"],
            f"{source}: pairId is required")
    require(record.get("arm") in ARMS, f"{source}: arm must be A or B")
    integer(record.get("order"), f"{source}: order", 1)
    require(record["order"] in (1, 2), f"{source}: order must be 1 or 2")

    pinned = record.get("pinned")
    require(isinstance(pinned, dict), f"{source}: pinned configuration is required")
    for key in ("modelId", "nimVersion", "repoCommit"):
        require(isinstance(pinned.get(key), str) and pinned[key],
                f"{source}: pinned.{key} is required")
    for key in ("systemPromptSha256", "taskPromptSha256", "armInstructionSha256",
                "starterBundleSha256", "toolSnapshotSha256",
                "acceptanceHarnessSha256"):
        sha(pinned.get(key), f"{source}: pinned.{key}")
    require(isinstance(pinned.get("compilerFlags"), list)
            and all(isinstance(x, str) for x in pinned["compilerFlags"]),
            f"{source}: pinned.compilerFlags must be a string array")
    integer(pinned.get("contextLimit"), f"{source}: pinned.contextLimit", 1)
    require(isinstance(pinned.get("sampling"), dict),
            f"{source}: pinned.sampling must be an object")
    budgets = pinned.get("budgets")
    require(isinstance(budgets, dict), f"{source}: pinned.budgets is required")
    for key in ("wallSeconds", "totalTokens", "toolCalls"):
        integer(budgets.get(key), f"{source}: pinned.budgets.{key}", 1)

    artifacts = record.get("artifacts")
    require(isinstance(artifacts, dict), f"{source}: artifacts is required")
    for key in ("sourceSha256", "proofArtifactSha256"):
        value = artifacts.get(key)
        if value is not None:
            sha(value, f"{source}: artifacts.{key}")
    sha(artifacts.get("checkerLogSha256"), f"{source}: artifacts.checkerLogSha256")

    outcome = record.get("outcome")
    require(isinstance(outcome, dict), f"{source}: outcome is required")
    require(type(outcome.get("accepted")) is bool,
            f"{source}: outcome.accepted must be Boolean")
    require(type(outcome.get("budgetExhausted")) is bool,
            f"{source}: outcome.budgetExhausted must be Boolean")
    require(not (outcome["accepted"] and outcome["budgetExhausted"]),
            f"{source}: an accepted run cannot be budget-exhausted")
    require(isinstance(outcome.get("finalCheck"), str)
            and outcome["finalCheck"] in {"passed", "failed", "not-run"},
            f"{source}: outcome.finalCheck must be passed, failed, or not-run")
    require(outcome["accepted"] == (outcome["finalCheck"] == "passed"),
            f"{source}: accepted must agree with finalCheck")
    require(not outcome["accepted"] or
            (artifacts.get("sourceSha256") is not None
             and artifacts.get("proofArtifactSha256") is not None),
            f"{source}: accepted runs must include source and proof artifact digests")

    usage = record.get("usage")
    require(isinstance(usage, dict) and usage.get("providerReported") is True,
            f"{source}: provider-reported usage is required")
    integer(usage.get("inputTokens"), f"{source}: usage.inputTokens")
    integer(usage.get("outputTokens"), f"{source}: usage.outputTokens")
    integer(usage.get("totalTokens"), f"{source}: usage.totalTokens")
    require(usage["totalTokens"] >= usage["inputTokens"] + usage["outputTokens"],
            f"{source}: totalTokens cannot be less than inputTokens + outputTokens")
    integer(usage.get("toolCalls"), f"{source}: usage.toolCalls")
    number(usage.get("billedCost"), f"{source}: usage.billedCost")

    effort = record.get("effort")
    require(isinstance(effort, dict), f"{source}: effort is required")
    number(effort.get("wallSeconds"), f"{source}: effort.wallSeconds")
    first = effort.get("timeToFirstPassingProofSeconds")
    require(first is None or (type(first) in (int, float) and first >= 0),
            f"{source}: timeToFirstPassingProofSeconds must be null or >= 0")
    if outcome["accepted"]:
        number(first, f"{source}: timeToFirstPassingProofSeconds")
    for key in ("proofChecks", "failedProofChecks", "editsAfterFailedCheck", "auxiliaryLemmas"):
        integer(effort.get(key), f"{source}: effort.{key}")
    require(effort["failedProofChecks"] <= effort["proofChecks"],
            f"{source}: failedProofChecks cannot exceed proofChecks")
    budgets = pinned["budgets"]
    exceeded = (effort["wallSeconds"] > budgets["wallSeconds"]
                or usage["totalTokens"] > budgets["totalTokens"]
                or usage["toolCalls"] > budgets["toolCalls"])
    require(outcome["budgetExhausted"] == exceeded,
            f"{source}: budgetExhausted must reflect whether a recorded cap was exceeded")

    runtime = record.get("runtime")
    require(isinstance(runtime, dict) and type(runtime.get("applicable")) is bool,
            f"{source}: runtime.applicable must be Boolean")
    samples = runtime.get("samples")
    if runtime["applicable"]:
        require(isinstance(samples, dict) and samples,
                f"{source}: applicable runtime measurement needs samples")
        for size, values in samples.items():
            require(size.isdigit() and int(size) > 0,
                    f"{source}: runtime sample size keys must be positive integers")
            require(isinstance(values, list) and values,
                    f"{source}: runtime sample lists cannot be empty")
            for sample in values:
                number(sample, f"{source}: runtime sample")
    else:
        require(samples is None or samples == {},
                f"{source}: non-applicable runtime samples must be null or empty")
    if record["task"] == "reversal":
        require(runtime["applicable"], f"{source}: reversal requires runtime measurements")
        require(set(samples) == REVERSAL_SIZES,
                f"{source}: reversal runtime samples must cover 100, 200, 400, 800, and 1600")

    reviews = record.get("reviews", [])
    require(isinstance(reviews, list), f"{source}: reviews must be an array")
    for review in reviews:
        require(isinstance(review, dict), f"{source}: each review must be an object")
        require(isinstance(review.get("reviewerId"), str) and review["reviewerId"],
                f"{source}: review reviewerId is required")
        for key in ("readability", "maintainability", "behaviorFidelity"):
            integer(review.get(key), f"{source}: review.{key}", 1)
            require(review[key] <= 5, f"{source}: review.{key} must be at most 5")
        number(review.get("reviewSeconds"), f"{source}: review.reviewSeconds")
        require(isinstance(review.get("defects"), list)
                and all(isinstance(x, str) for x in review["defects"]),
                f"{source}: review.defects must be a string array")
    return record


def validate_pairs(records: list[dict[str, Any]], complete_pilot: bool) -> None:
    pairs: dict[tuple[str, str, str], list[dict[str, Any]]] = {}
    for record in records:
        key = (record["studyId"], record["task"], record["pairId"])
        pairs.setdefault(key, []).append(record)
    task_orders: dict[str, list[int]] = {task: [] for task in TASKS}
    for key, pair in pairs.items():
        label = "/".join(key)
        require(len(pair) == 2, f"pair {label} must contain exactly two arm records")
        require({record["arm"] for record in pair} == ARMS,
                f"pair {label} must contain one A and one B record")
        require({record["order"] for record in pair} == {1, 2},
                f"pair {label} must record complementary run order (1 and 2)")
        a = next(record for record in pair if record["arm"] == "A")
        b = next(record for record in pair if record["arm"] == "B")
        pinned_a = {key: value for key, value in a["pinned"].items()
                    if key != "armInstructionSha256"}
        pinned_b = {key: value for key, value in b["pinned"].items()
                    if key != "armInstructionSha256"}
        require(pinned_a == pinned_b,
                f"pair {label} has mismatched pinned model, prompts, bundle, or tools")
        require(a["pinned"]["armInstructionSha256"]
                != b["pinned"]["armInstructionSha256"],
                f"pair {label} must pin distinct arm-specific instructions")
        task_orders[key[1]].append(a["order"])

    if complete_pilot:
        for task, orders in task_orders.items():
            require(len(orders) == 6,
                    f"complete pilot needs six pairs for {task}; found {len(orders)}")
            require(orders.count(1) == 3 and orders.count(2) == 3,
                    f"complete pilot needs three pairs in each arm order for {task}")
        for record in records:
            require(len(record.get("reviews", [])) >= 2,
                    f"complete pilot needs two blind reviews per arm record")
            ids = [review["reviewerId"] for review in record["reviews"]]
            require(len(ids) == len(set(ids)), "reviewer IDs must be unique within a run")
        for key, pair in pairs.items():
            a = next(record for record in pair if record["arm"] == "A")
            b = next(record for record in pair if record["arm"] == "B")
            ids_a = {review["reviewerId"] for review in a["reviews"]}
            ids_b = {review["reviewerId"] for review in b["reviews"]}
            require(ids_a == ids_b,
                    f"pair {'/'.join(key)} must use the same blind reviewers for both arms")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="+", type=Path, help="JSON run-record files")
    parser.add_argument("--complete-pilot", action="store_true",
                        help="also require six pairs/task, balanced order, and two reviews")
    args = parser.parse_args()
    try:
        records = []
        for path in args.records:
            try:
                parsed = json.loads(path.read_text())
            except (OSError, json.JSONDecodeError) as exc:
                raise RecordError(f"{path}: cannot read JSON: {exc}") from exc
            records.append(validate_record(parsed, str(path)))
        validate_pairs(records, args.complete_pilot)
    except RecordError as exc:
        print(f"calculation-comparison record error: {exc}", file=sys.stderr)
        return 1
    print(f"validated {len(records)} run records across {len(records) // 2} pairs")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
