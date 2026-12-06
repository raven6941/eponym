# Verified calculation program roadmap

This roadmap records the ordering, dependencies, and decision gates for the
verified-calculation issues (#583–#593). Status reflects the public issue
states and merged work through 2026-12-06.

## Current status

| Issue | State | Status and dependency |
| --- | --- | --- |
| #583 | Closed | Reversal calculation and executable example landed in PR #605. |
| #584 | Closed | Refinement artifacts and v1.1 projection emitter landed in PRs #607 and #610. |
| #585 | In progress | Merged support includes lemma application, named equality rewrite, checked definition proposals, source-only replay, and an in-memory accepted-root commit (#644). Broader protocol integration remains open. |
| #586 | Open | The strict v1.1 verifier pins spec identity to the source closure (#645); #649 adds a fail-closed v1.2 profile for the exact reversal generalization. Broader artifact, adapter, and host-semantics policy remains open. |
| #587 | Open | Research extension; hold for the comparison gate in #588. |
| #588 | Open | Comparison protocol and machine-side rehearsal are in `docs/calculation-comparison.md`; paired model runs and human review remain pending. |
| #589 | Open | Short-circuit semantics for translated Nim `and`/`or` landed in #643; the broader verified pure Nim subset remains an investigation coordinated with #581. |
| #590 | Closed | Specification authorship and validation guidance landed. |
| #591 | Closed | Reversal per-step elaboration profile landed. |
| #592 | Closed | Fresh consumer harness landed in #638; it verifies without producer worktree state or `.git` metadata. |
| #593 | Open | This is the roadmap spine; ticket cross-links remain outstanding. |
| #609 | Closed | Checked v1.2 generalize transition landed in #641; strict policy support is limited to the pinned reversal generalization profile. |
| #581 | In progress | Typed indexed AST construction and folds landed in #640, #642, and #646; #648 executes generated checked CExpr/VExpr evaluation for logistic loss. #652 adds `VectorData[index]` fold results; #653 adds `Vec A index` results and is under CI. The logistic residual evaluator now returns `Vec Float n`, retaining dimensions through the generated fold. Variable lookup, data conversion, vector operations, and softplus remain trusted host bindings; LBFGS remains host-driven. |

The strict reversal verifier applies the existing checked-definition
dependency graph and reports exact `.ep` import hashes, policy, checker,
and reachable postulates. The LSP source replay from #636 remains explicitly
source-only and unverified; the strict verifier does not change that response.
PR #645 also requires the artifact's specification hash to match the pinned
source-closure hash and reports that identity in the verifier result. The
broader #586 policy still needs host-adapter and non-reversal coverage. The
v1.2 generalize emitter checks its instance equality and specializes later
steps through recorded instances. Strict consumer verification now supports
the specific reversal profile with `acc = nil A`; it remains fail-closed for
other v1.2 shapes and transitions.

## Recommended order

1. **Continue #581 by shrinking the trusted runtime boundary.** The logistic
   example now constructs and evaluates a checked CExpr/VExpr computation
   through generated code, including the index-changing `vMatVec` fold. Its
   data conversion, vector subtraction, matrix multiplication, and softplus
   are still explicit trusted Nim bindings, dependent-result eliminators are
   unsupported, and LBFGS remains host-driven. The next acceptance step
   should move one remaining computation into the checked/generated path and
   retain an independent result check.
2. **Finish #585's protocol integration.** The server can now record a fully
   checked, client-adopted root and leave the prior root intact on rejection.
   Complete the remaining integration and use the accepted root as the entry
   point for policy-enforced verification.
3. **Broaden #586.** The strict v1.1 verifier now pins spec identity to the
   source closure and allowed assumptions. Add host-adapter and non-reversal
   policy coverage. Use #590's evidence levels so a checked theorem is not
   presented as proof that its specification or host implementation matches
   intent.
4. **Run #588 as the investment gate.** Follow `docs/calculation-comparison.md`
   to compare checked incremental calculation with conventional
   implementation-then-proof on matched reversal and fold-fusion tasks. Use
   the paired results to decide whether more calculation machinery earns
   investment.
5. **Continue #589 within a stated semantic subset.** The short-circuit fix
   removes one Nim/Eponym surprise; define which pure Nim forms, evaluation
   order, and effects the bridge supports before claiming broader coverage.
   Keep #587 behind the comparison result from #588.

The v1.1 producer-to-consumer path is complete: #637 checks a pinned reversal
derivation, and #638 repeats acceptance in a fresh source tree. The v1.2
generalization transition is merged. The independent consumer accepts the
pinned v1.1 and reversal-generalization v1.2 profiles; broader v1.2 verifier
coverage remains a separate artifact milestone.

## Companion evidence and gates

The #591 profile found reversal artifact steps at 15.8 ms and 16.4 ms median
once the shared context is loaded; the generalized proof took 48.8 ms. Its
current verdict is that the reversal workflow is feasible as-is, with no
conversion-cache work required before the agent protocol. This result is
specific to reversal and does not establish latency for larger calculations.

The #590 design note distinguishes reviewed intent, examples, checked
proofs, and semantics connected to host implementations. The strict policy
in #586 should carry those as separate evidence fields and invalidate a
result when the spec hash or allowed trust base changes.

Program acceptance remains the combination stated in #593: the independent
consumer result from #592 and the measured comparative verdict from #588.
If #588 finds that checked calculation does not justify its added workflow,
pause #587/#589 and record the narrower result rather than extending the
program by default.

## Ticket synchronization

This repository document is local preparation. The #593 acceptance
criterion also requires each participating issue to link back to this
roadmap; those GitHub issue updates have not been made.
