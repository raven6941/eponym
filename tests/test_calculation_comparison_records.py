"""Validation tests for paired #588 run records."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / "tools/validate_calculation_comparison_records.py"
DIGEST = "a" * 64


def record(arm: str, order: int) -> dict:
    return {
        "schema": "eponym.calculation-comparison-run/v1",
        "studyId": "pilot-1",
        "pairId": "reversal-01",
        "task": "reversal",
        "arm": arm,
        "order": order,
        "pinned": {
            "modelId": "model-snapshot",
            "systemPromptSha256": DIGEST,
            "taskPromptSha256": DIGEST,
            "armInstructionSha256": "b" * 64 if arm == "A" else "c" * 64,
            "starterBundleSha256": DIGEST,
            "toolSnapshotSha256": DIGEST,
            "acceptanceHarnessSha256": DIGEST,
            "repoCommit": "0123456789abcdef",
            "nimVersion": "2.4.0",
            "compilerFlags": ["--hints:off"],
            "contextLimit": 100000,
            "sampling": {"temperature": 0},
            "budgets": {"wallSeconds": 1800, "totalTokens": 80000, "toolCalls": 50},
        },
        "artifacts": {
            "sourceSha256": DIGEST,
            "proofArtifactSha256": DIGEST,
            "checkerLogSha256": DIGEST,
        },
        "outcome": {"accepted": True, "budgetExhausted": False, "finalCheck": "passed"},
        "usage": {
            "providerReported": True,
            "inputTokens": 100,
            "outputTokens": 50,
            "totalTokens": 150,
            "billedCost": 0.01,
            "toolCalls": 4,
        },
        "effort": {
            "wallSeconds": 600,
            "timeToFirstPassingProofSeconds": 400,
            "proofChecks": 5,
            "failedProofChecks": 1,
            "editsAfterFailedCheck": 1,
            "auxiliaryLemmas": 2,
        },
        "runtime": {
            "applicable": True,
            "samples": {str(size): [size / 1000, size / 1000 + 0.01]
                        for size in (100, 200, 400, 800, 1600)},
        },
        "reviews": [],
    }


class CalculationComparisonRecords(unittest.TestCase):
    def run_tool(self, records: list[dict], *flags: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as temporary:
            paths = []
            for index, item in enumerate(records):
                path = Path(temporary) / f"{index}.json"
                path.write_text(json.dumps(item))
                paths.append(str(path))
            return subprocess.run(
                [sys.executable, str(TOOL), *flags, *paths],
                cwd=ROOT,
                text=True,
                capture_output=True,
            )

    def test_valid_pair(self) -> None:
        result = self.run_tool([record("A", 1), record("B", 2)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("validated 2 run records", result.stdout)

    def test_rejects_mismatched_pinned_inputs(self) -> None:
        second = record("B", 2)
        second["pinned"]["modelId"] = "different-model"
        result = self.run_tool([record("A", 1), second])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("mismatched pinned", result.stderr)

    def test_rejects_incomplete_pair(self) -> None:
        result = self.run_tool([record("A", 1)])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("exactly two arm records", result.stderr)

    def test_rejects_acceptance_without_passing_final_check(self) -> None:
        first = record("A", 1)
        first["outcome"]["finalCheck"] = "failed"
        result = self.run_tool([first, record("B", 2)])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("accepted must agree", result.stderr)

    def test_rejects_unreported_budget_exhaustion(self) -> None:
        first = record("A", 1)
        first["usage"]["totalTokens"] = 80001
        result = self.run_tool([first, record("B", 2)])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("budgetExhausted must reflect", result.stderr)


if __name__ == "__main__":
    unittest.main()
