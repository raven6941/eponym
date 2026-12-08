"""Regression checks for immutable, solution-hidden #588 starter bundles."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / "tools/prepare_calculation_comparison.py"
TASKS = ("reversal", "fold-fusion")
HIDDEN = ("revAcc", "revAccCorrect", "revAccNil", "cataMapFusion")


class CalculationComparisonBundles(unittest.TestCase):
    def run_tool(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(TOOL), *args],
            cwd=ROOT,
            check=True,
            text=True,
            capture_output=True,
        )

    def test_checked_in_manifests_validate(self) -> None:
        result = self.run_tool("--check")
        self.assertIn("reversal:", result.stdout)
        self.assertIn("fold-fusion:", result.stdout)

    def test_materialized_inputs_are_clean_and_solution_hidden(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            for task in TASKS:
                destination = Path(temporary) / task
                self.run_tool(
                    "--materialize", task, "--destination", str(destination)
                )
                self.assertTrue((destination / "bundle.json").is_file())
                self.assertFalse((destination / ".git").exists())
                source = "\n".join(
                    path.read_text()
                    for path in destination.rglob("*.ep")
                )
                for declaration in HIDDEN:
                    self.assertNotRegex(
                        source,
                        rf"(?m)^\s*proc\s+{declaration}\b",
                    )
                manifest = json.loads((destination / "bundle.json").read_text())
                expected = set(manifest["files"]) | {"bundle.json"}
                actual = {
                    path.relative_to(destination).as_posix()
                    for path in destination.rglob("*")
                    if path.is_file()
                }
                self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
