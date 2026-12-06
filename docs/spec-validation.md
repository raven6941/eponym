# Validating specifications for checked calculations

Issue #590 asks what it should mean for a checked calculation's
specification to be trusted. A proof that a result meets a specification
does not establish that the specification captures the user's intent. The
evidence needs to keep those claims separate.

## Evidence levels

Record these as distinct facts rather than a single `certified` bit:

1. **Specified:** identify the intended behavior, domain, preconditions,
   and the exact specification revision or content hash.
2. **Reviewed:** record who or what reviewed the specification against the
   request and any examples. Review can identify a mismatch; it is not a
   proof of the implementation.
3. **Example-tested:** report executable examples, negative cases, and
   differential or property tests. These are evidence over the tested
   inputs, not universal proof.
4. **Proof-checked:** report the checked theorem and its complete reachable
   assumptions. This establishes the theorem relative to its specification
   and trust base.
5. **Semantics-connected:** when the claim concerns a host implementation
   or a mathematical meaning assigned to an expression tree, show the
   checked relation between that meaning and the host operations. If this
   relation is assumed, report it as an assumption.

The first four levels do not imply the fifth. A future trust policy (#586)
should make the specification revision and permitted assumptions explicit,
reject unauthorized changes or open goals, and preserve these evidence
levels in its machine-readable result. Changing the specification or trust
policy must invalidate the corresponding acceptance result and require
revalidation.

## Small, reviewed specification: reversal

The #583 example defines `reverse` by structural recursion on lists and
derives the accumulator implementation `revAcc`. Its core claim is

```text
forall xs, revAcc(xs, []) = reverse(xs)
```

This is a good small example because the requested behavior is recognizable:
the output list contains the input elements in reverse order. The specification
should state that meaning and the empty-list and singleton cases before the
calculation is accepted. The checked proof in `lib/reverse.ep` establishes
the equation for every list in Eponym's `List` model; it does not decide
whether list reversal is the behavior a caller wanted.

Useful supporting evidence already exists:

- `tests/test_reversal.nim` checks empty, singleton, and longer concrete
  lists against Nim's `reversed` operation, and checks that the generated
  implementations agree with the oracle.
- The refinement artifact records the two justified steps and the
  `revAccNil` projection. The proof uses existing list lemmas and introduces
  no new postulate.
- The algorithmic scaling check compares the quadratic reference with the
  linear accumulator implementation. It is performance evidence, not a
  correctness proof.

For a calculation based on this spec to count as validated, retain the
reviewed behavior statement, the revision/hash of `reverse`, the tests and
their inputs, the checked theorem, and its reachable assumptions. Report
the theorem as kernel-checked relative to Eponym's kernel and library, and
report the finite tests separately. Do not describe those tests as proving
the specification correct for all lists.

## Non-obvious specification: logistic/DCP

`examples/embedded/convex_opt_vec.nim` builds the logistic objective as an
indexed expression:

```text
sum_i softplus((A * x)_i - b_i)
```

`lrCert` supplies an affine certificate for the expression passed to
`cvLogSum`; `lrProb` passes that expression and certificate to `minimize`.
The example also checks dimension-indexed expression constructors and
rejects representative invalid cases, including non-DCP vector
multiplication. The DCP composition rule is less self-evident than the
reversal recurrence, so the specification needs to say which objective,
data shapes, and mathematical convention for softplus are intended.

The current checks establish a narrower claim than “the logistic
implementation is mathematically certified”:

- Eponym checks that the expression tree has the declared dimensions and
  that the declared `Convex` certificate can be constructed by the encoded
  rules.
- The encoded tree does not itself define a checked denotational semantics
  for `CExpr` or prove that its constructors denote the advertised real
  functions. In particular, the example explicitly postulates
  `vafMatVec`, the dimension-changing affine rule.
- `tests/test_runtime_cexpr_logsum.nim` builds the checked logistic residual
  AST, runs generated CExpr and VExpr eliminators over it, and compares the
  resulting loss with an independent host calculation. The residual evaluator
  returns `Vec Float n`, and generated folds check each intermediate vector's
  length against its index. Same-index vector subtraction uses checked
  `vzipWith`; its generated boundary validates both sequence lengths. The
  checked structure selects variable lookup, scalar Float subtraction,
  matrix-vector, and softplus operations. The data constructor stores a
  checked `Vec Float n` directly. These host operations
  remain explicit trusted Nim `bindPostulate` assumptions; the test does not
  prove their implementations or establish a general denotational semantics
  for the AST.
- The full `logistic_lbfgs.nim` optimizer still uses separate host loss and
  gradient callbacks. There is no checked theorem connecting the DCP
  certificate or generated AST execution to those callbacks, and the Nim
  host kernels are not verified by Eponym.

To claim that the mathematical objective is convex, the trust record must
therefore include the soundness assumptions for the DCP rules (including
`vafMatVec`) or replace them with checked proofs, and connect the expression
tree's meaning to the host loss and gradient. To claim only that the
dimension-indexed DCP encoding accepts this expression, state that limited
claim and list its postulates. The existing positive and negative
compile-time checks, plus the small optimizer/oracle comparison in
`tests/test_logistic_lbfgs.nim`, are useful evidence for that narrower
claim; they do not discharge the semantic gap. The test checks the expected
optimum and gradient on a small symmetric data set. Its checked and plain
optimizer paths call the same host loss and gradient functions, so their
agreement validates the wrapper path and this fixture, not an independent
implementation of the general objective.

## Requirements for the #586 acceptance policy

The first strict implementation is deliberately narrow: the reversal v1.1
artifact can be verified with `tools/verify_refinement_artifact.nim` and
`examples/trust-policies/reversal-v1.json`. The verifier checks the exact
artifact and five-file `.ep` import-closure hashes, composes the checked step
certificates into the declared equality, checks `revAccNil` at the same
endpoints, and rejects reachable postulates outside the caller-pinned policy.
Its result records the verifier commit/source identities and actual
assumptions. It does not independently authenticate the verifier build; the
consumer must trust the checker/kernel identity and the policy digest they
supplied. This profile says nothing about the Nim host implementation.

It does not yet support arbitrary refinements, branches, open steps, or the
logistic/DCP example. `eponym/replay` continues to report source-only replay
as unverified. General acceptance policy, host adapters, and
semantics-connected evidence remain follow-up work.

For both examples, an independent verifier should receive enough information
to reproduce the verdict without producer-local state:

- the immutable specification reference and requested claim;
- the exact refinement artifact or checked source revision;
- the allowed postulates, host adapters, and kernel/runtime boundary;
- test and review evidence, each labeled by what it establishes;
- the checker and policy version used to accept the result.

Acceptance should fail when the spec hash changes without renewed evidence,
an unapproved postulate or adapter enters the transitive dependency set, or
an unresolved goal remains. The policy may report a theorem as checked
relative to an approved trusted base while declining to label the user-level
specification or host semantics as proven. That distinction lets consumers
decide whether the evidence fits their use without hiding the remaining
assumptions.
