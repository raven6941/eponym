# Verified calculation program roadmap

This roadmap records the ordering, dependencies, and decision gates for the
verified-calculation issues (#583–#593). Status reflects the public issue
states and merged work on 2026-12-06.

## Current status

| Issue | State | Status and dependency |
| --- | --- | --- |
| #583 | Closed | Reversal calculation and executable example landed in PR #605. |
| #584 | Closed | Refinement artifacts and v1.1 projection emitter landed in PRs #607 and #610. |
| #585 | In progress | Merged support includes lemma application, named equality rewrite, checked definition proposals, and source-only replay; this PR adds an in-memory accepted-root commit. |
| #586 | Open | Strict source-pinned reversal verifier landed in #637; broader artifacts, logistic policy, and host-semantics evidence remain open. |
| #587 | Open | Research extension; hold for the comparison gate in #588. |
| #588 | Open | Controlled comparison; gate before investing in #587 or #589. |
| #589 | Open | Pure Nim subset investigation; coordinate with active codegen work in #581. |
| #590 | Closed | Specification authorship and validation guidance landed. |
| #591 | Closed | Reversal per-step elaboration profile landed. |
| #592 | Closed | Fresh consumer harness landed in #638; it verifies without producer worktree state or `.git` metadata. |
| #593 | Open | This is the roadmap spine; ticket cross-links remain outstanding. |
| #609 | In progress | v1.2 generalize transition is being implemented on `issue-609-generalize`; it keeps the v1.1 verifier profile unchanged. |

The strict reversal verifier applies the existing checked-definition
dependency graph and reports exact `.ep` import hashes, policy, checker,
and reachable postulates. The LSP source replay from #636 remains explicitly
source-only and unverified; the strict verifier does not change that response.
The broader #586 policy still needs host-adapter and non-reversal coverage.
The v1.2 generalize emitter checks its instance equality and specializes later
steps through recorded instances; the strict verifier and #592 consumer profile
remain pinned to v1.1 until a v1.2 policy explicitly supports those semantics.

## Recommended order

1. **Finish #585 and #609.** Complete the protocol's remaining `define`/`replay`
   and stdio work, and make generalization an explicit checked transition.
   Keep accepted-state and rejection-safety behavior in the agent protocol;
   keep the schema/emitter as a consumer of Eponym's checked definitions.
2. **Broaden #586.** Extend source and assumption pins beyond the reversal
   profile, then add policy for host adapters and unresolved goals. Use #590's
   evidence levels so a checked theorem is not presented as proof that its
   specification or host implementation matches intent.
3. **Run #588 as the investment gate.** Compare checked incremental
   calculation with conventional implementation-then-proof on the same
   reversal task, tools, and budget. Use the result to decide whether more
   calculation machinery earns investment.
4. **Only then take up #587 and #589.** Keep #589 coordinated with #581 and
   limit its Nim claim to the semantics and effects the experiment actually
   models.

The v1.1 producer-to-consumer path is now complete: #637 checks a pinned
reversal derivation, and #638 repeats acceptance in a fresh source tree. The
next artifact milestone is #609's explicit generalization, followed by
deliberate v1.2 support in the strict policy verifier rather than an implicit
schema widening.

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
