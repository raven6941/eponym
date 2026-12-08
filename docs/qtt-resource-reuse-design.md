# QTT and storage reuse: semantic boundary

This note records what quantity-one proves, what it leaves to the host
boundary, and the conditions needed before a fresh-allocation calculation can
be replaced by mutation. It is a design analysis for #587, not a new codegen
optimization.

## What quantity one guarantees

For a checked binder annotated with quantity `1`, Eponym requires exactly one
runtime use in the binder's body. Supported `if` and eliminator shapes are
checked per runtime path; the usage checker is deliberately conservative for
other shapes. The term-level checker does not count type mentions as runtime
uses. See `docs/tutorial.md` (linearity) and `src/eponym/usage_check.nim`.

That guarantee is about occurrences of an Eponym value in a checked term. It
does not prove that the value has one physical owner, that it does not share
storage with another value, that a Nim caller has relinquished its reference,
or that a host operation is pure. It also does not imply that the value is
mutable. These distinctions are documented in `docs/trust-model.md` and
`docs/known-limitations.md`.

Quantity zero is distinct: the value is erased from runtime computation.
Anything whose execution matters (including effects) must be in a runtime
quantity position; an erased argument cannot be used to justify a mutation or
an observable action.

## Candidate calculation

The existing narrow candidate is a straight-line chain over a non-vector
`seq` representation:

```text
let x1 = step1(x0) in
let x2 = step2(x1) in
... result(xN)
```

The functional program allocates/returns a new sequence at each step. An
equivalent owned-buffer implementation uses one mutable accumulator and
updates it at each step. Issue #413 already implements a conservative version
of this transformation: `tryChainLift` in `src/eponym/codegen.nim` accepts
homogeneous sequence or integer representations, rejects sequence alias heads,
rejects use under closure-forming binders, and requires each chain binding to
be used once. `tests/test_codegen_q1_inplace.nim` and
`tests/test_codegen_q1_inplace_scalar.nim` exercise this lift and differential
behavior. `docs/known-limitations.md` describes its wrapper ownership rule.

For a sequence chain, the required semantic condition is stronger than
linearity:

1. Each intermediate is consumed once, on every reachable path, and is not
   captured, stored, returned elsewhere, or observed before its successor.
2. The head has exclusive ownership. It is freshly allocated in the checked
   computation, or copied once at the host boundary, or received through an
   explicit ownership-transfer contract. A `sink` formal alone does not make
   an lvalue's caller abandon its value; Nim preserves value semantics by
   copying when needed.
3. Each step's in-place implementation is observationally equivalent to its
   functional specification for an exclusively owned input. It must preserve
   the Eponym result and exception behavior.
4. The representation remains compatible throughout the chain. In
   particular, changing the length of a `Vec[T,n]` would violate its index,
   so sequence mutation cannot be generalized to `Vec` without a proof that
   the index is preserved.
5. Any host primitive used by a step has a stated effect contract. Unless it
   is pure/deterministic or its effects are modeled, replacing allocation
   with mutation may change alias-visible state, exceptions, or action
   ordering even when the Eponym input is used once.

Under those conditions, mutation is an implementation refinement of the
functional chain. Quantity one discharges the no-second-use part of condition
1; ownership, representation preservation, and host semantics remain
separate obligations.

## Scope and evidence boundary

The #413 implementation already demonstrates one restricted form and its
Nim-level benefit for `seq` chains through in-place operations. Its scalar
integer case is a constant-factor fast-path improvement, not an asymptotic
allocation win. The current source and tests do not establish a general
ownership or effect system for arbitrary Nim adapters. This note therefore
does not propose extending the optimization to arbitrary types or host
operations.

The project roadmap explicitly holds #587 behind the comparison gate in #588
(`docs/verified-calculation-roadmap.md`). This note supplies the semantic
boundary for that later research; it does not claim a new benchmark result or
reopen implementation work ahead of that gate.

Before a broader #587 claim, a next experiment should name one supported
sequence operation and its pure functional specification, specify how the
wrapper obtains exclusive ownership, test that aliases at the wrapper retain
value semantics, and compare generated output against the interpreter on
success and failure cases. Broader effects, opaque representations, and
indexed vectors should stay out of scope until their additional contracts are
represented and checked.
