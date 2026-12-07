# Nim `Float` addition semantics experiment (#674)

This experiment checks one host binding used by checked applications:

```nim
proc hostAddFloat(left, right: float64): float64 = left + right
```

In Eponym, `Float` remains opaque. Its `addFloat : Float -> Float -> Float`
postulate lets the checker verify where values flow, while `bindPostulate`
supplies the Nim implementation. That signature alone does not prove what the
host implementation computes.

## Selected semantics and assumptions

The reference operation is IEEE-754 binary64 addition with round-to-nearest,
ties-to-even (`fp.add RNE` over SMT-LIB's `(_ FloatingPoint 11 53)`). The
experiment maps Eponym `Float` to Nim `float64` and compiles with Nim 2.4.0 on
Linux x86_64, using the C backend and `-fno-fast-math`. It does not change the
process floating-point rounding mode; the runtime is assumed to start in the
IEEE default round-to-nearest mode. It does not inspect floating-point
exception flags.

For non-NaN results, the differential harness compares exact binary64 bits,
including signed zero and subnormal results. For NaN results, it checks only
that the result is a NaN: IEEE-754 does not require a particular NaN sign or
payload. The cases cover ordinary and inexact sums, both sides of a
ties-to-even midpoint, subnormal addition, the subnormal/normal boundary,
overflow, signed zeros, infinities, and NaNs.

The solver checks the IEEE operation and finds a concrete finite-input
counterexample for a deliberately wrong `left - right` adapter. The Python
harness then runs that witness through both compiled Eponym wrappers and
confirms that the wrong binding disagrees. The solver does **not** inspect
Nim-generated C or machine code. Connecting Nim's `float64` `+` to IEEE
`fp.add RNE`, including the target/compiler honoring the selected flags, is
still a stated compiler/runtime assumption. This result does not establish
semantics for multiplication, subtraction, transcendental functions, vector
kernels, other targets, dynamic rounding modes, or arbitrary Nim code.

**Conclusion:** SMT's floating-point theory is a useful independent reference
and counterexample engine for a narrowly specified primitive. It does not
establish what an arbitrary compiled Nim adapter does. Differential checks of
the actual generated wrapper provide concrete target evidence; the
source-to-machine-code correspondence remains trusted. A broader pure Nim
guarantee should come from translating a supported subset into checked Eponym
terms, not from adding a solver to Eponym's normal runtime.

## Reproduce

The Nim-only boundary regression is in the normal CI suite:

```sh
nim c -r --hints:off --path:src --path:src/eponym \
  tests/test_float64_add_semantics.nim
```

The fixture calls `requireCompiled()` so the arithmetic must cross the typed
generated-code boundary; it cannot silently pass through the Value
interpreter.

The optional SMT differential harness needs Python 3.10+ and Z3. It is not an
Eponym runtime or CI dependency:

```sh
python3 -m pip install z3-solver==5.5.0.0
NIM_BIN=nim python3 tools/validate_float64_add.py
```

The script checks the Nim version supplied by `NIM_BIN` and compiles the test
fixture with `-fno-fast-math`. It compares 12 fixed edge/ordinary cases to Z3's
IEEE model, then asks Z3 for and validates a counterexample against the wrong
adapter.

## Recorded run

On 2026-12-07, using Nim 2.4.0, GCC 14.2.0, and Z3 5.5.0 on Linux x86_64:

- All 12 compiled Nim/Eponym results matched the SMT binary64 model.
- The wrong-adapter query returned `sat`; the generated witness caused the
  subtraction wrapper to disagree with both the addition wrapper and model.
- One observed witness was `a=b03bffffffffff0d`, `b=2d9771929ce4142d`;
  expected addition was `b03bfffffffff931` and subtraction produced
  `b03c0000000004e9`.
- The checked Nim fixture compiled in about 4.8 seconds. The probe process for
  12 cases took about 3.5 ms; the Z3 counterexample query took about 0.12 s.

These timings describe one local run, not a general performance guarantee.
The remaining trusted step is the Nim/C compiler and target implementation of
binary64 addition under the documented flags and runtime rounding mode.
