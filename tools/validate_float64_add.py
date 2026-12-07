#!/usr/bin/env python3
"""Optional #674 experiment: compare a compiled Nim/Eponym adapter to IEEE FP.

Requires Nim 2.4.0 and the optional `z3-solver` Python package. This is an
experiment tool, not a dependency of Eponym or its normal CI test matrix.
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import time
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[1]
NIM = os.environ.get("NIM_BIN", "nim")
F64 = z3.FPSort(11, 53)
RNE = z3.RNE()


def fp_from_bits(bits: int):
    return z3.fpBVToFP(z3.BitVecVal(bits, 64), F64)


def is_nan_bits(bits: int) -> bool:
    return (bits & 0x7FF0000000000000) == 0x7FF0000000000000 and (
        bits & 0x000FFFFFFFFFFFFF
    ) != 0


def expected_add_bits(left: int, right: int) -> int | None:
    result = z3.simplify(z3.fpAdd(RNE, fp_from_bits(left), fp_from_bits(right)))
    if z3.is_true(z3.simplify(z3.fpIsNaN(result))):
        return None  # IEEE does not require a particular NaN payload/sign.
    return z3.simplify(z3.fpToIEEEBV(result)).as_long()


def encode_pairs(pairs: list[tuple[int, int]]) -> str:
    return "".join(f"{left:016x} {right:016x}\n" for left, right in pairs)


def run_probe(binary: Path, mode: str, pairs: list[tuple[int, int]]) -> list[int]:
    completed = subprocess.run(
        [str(binary), mode],
        input=encode_pairs(pairs),
        text=True,
        check=True,
        capture_output=True,
    )
    return [int(line, 16) for line in completed.stdout.splitlines()]


def main() -> int:
    version = subprocess.run(
        [NIM, "--version"], capture_output=True, check=True, text=True
    ).stdout
    if "Nim Compiler Version 2.4.0" not in version:
        raise RuntimeError("this experiment is pinned to Nim 2.4.0")

    pairs = [
        (0x3FF0000000000000, 0x4000000000000000),  # 1 + 2
        (0x3FF0000000000000, 0x3CA0000000000000),  # halfway, rounds to even
        (0x3FF0000000000001, 0x3CA0000000000000),  # halfway, odd rounds up
        (0x0000000000000001, 0x0000000000000001),  # min subnormal + min subnormal
        (0x000FFFFFFFFFFFFF, 0x0000000000000001),  # subnormal -> min normal
        (0x7FEFFFFFFFFFFFFF, 0x7FEFFFFFFFFFFFFF),  # overflow to +infinity
        (0x0000000000000000, 0x8000000000000000),  # +0 + -0 -> +0 in RNE
        (0x8000000000000000, 0x8000000000000000),  # -0 + -0 -> -0
        (0x7FF0000000000000, 0xBFF0000000000000),  # +infinity + -1
        (0x7FF0000000000000, 0xFFF0000000000000),  # +infinity + -infinity
        (0x7FF8000000000001, 0x3FF0000000000000),  # quiet NaN + 1
        (0x3FD5555555555555, 0x3FC999999999999A),  # ordinary inexact sum
    ]

    with tempfile.TemporaryDirectory(prefix="eponym-fp64-") as temporary:
        binary = Path(temporary) / "float64_add_probe"
        start = time.perf_counter()
        subprocess.run(
            [
                NIM,
                "c",
                "--hints:off",
                "-d:release",
                "--passC:-fno-fast-math",
                f"--nimcache:{Path(temporary) / 'nimcache'}",
                f"--path:{ROOT / 'src'}",
                f"--path:{ROOT / 'src/eponym'}",
                f"--out:{binary}",
                str(ROOT / "tests/test_float64_add_semantics.nim"),
            ],
            cwd=ROOT,
            check=True,
            capture_output=True,
            text=True,
        )
        compile_seconds = time.perf_counter() - start

        host_start = time.perf_counter()
        actual = run_probe(binary, "--probe-add", pairs)
        host_seconds = time.perf_counter() - host_start

        for index, ((left, right), got) in enumerate(zip(pairs, actual, strict=True)):
            expected = expected_add_bits(left, right)
            if expected is None:
                valid = is_nan_bits(got)
            else:
                valid = got == expected
            if not valid:
                raise AssertionError(
                    f"case {index}: {left:016x} + {right:016x}: "
                    f"SMT expects {expected!s}, Nim returned {got:016x}"
                )

        # Ask Z3 for a finite input where a deliberately wrong `a - b` adapter
        # differs from IEEE `a + b`, then confirm the compiled checked wrappers
        # exhibit exactly that counterexample.
        a = z3.FP("a", F64)
        b = z3.FP("b", F64)
        solver = z3.Solver()
        solver.add(z3.Not(z3.fpIsNaN(a)), z3.Not(z3.fpIsNaN(b)))
        solver.add(z3.Not(z3.fpIsInf(a)), z3.Not(z3.fpIsInf(b)))
        solver.add(z3.fpAdd(RNE, a, b) != z3.fpSub(RNE, a, b))
        solver_start = time.perf_counter()
        result = solver.check()
        solver_seconds = time.perf_counter() - solver_start
        if result != z3.sat:
            raise AssertionError(f"expected a wrong-adapter counterexample, got {result}")
        model = solver.model()
        witness = tuple(
            z3.simplify(z3.fpToIEEEBV(model.eval(term, model_completion=True))).as_long()
            for term in (a, b)
        )
        correct_witness = run_probe(binary, "--probe-add", [witness])[0]
        wrong_witness = run_probe(binary, "--probe-wrong", [witness])[0]
        model_expected = expected_add_bits(*witness)
        if model_expected is None or correct_witness != model_expected:
            raise AssertionError("compiled checked addition disagrees on solver witness")
        if wrong_witness == model_expected:
            raise AssertionError("deliberately wrong adapter escaped the harness")

    print(f"Nim: {NIM}; Z3: {z3.get_version_string()}; cases: {len(pairs)}")
    print(f"Nim compile + checked wrapper: {compile_seconds:.3f}s")
    print(f"Nim probe process for {len(pairs)} cases: {host_seconds:.6f}s")
    print(f"Z3 wrong-adapter query: {solver_seconds:.6f}s ({result})")
    print(
        "wrong-adapter counterexample: "
        f"a={witness[0]:016x}, b={witness[1]:016x}, "
        f"expected add={model_expected:016x}, wrong subtract={wrong_witness:016x}"
    )
    print("All Nim results matched the SMT IEEE-754 binary64 addition model.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
