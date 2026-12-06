# Verified calculation program roadmap

This roadmap records the ordering, dependencies, and decision gates for the
verified-calculation issues (#583–#593). It reflects the public issue states
and comments on 2026-12-04; local-only work is called out separately from
merged work.

## Current status

| Issue | State | Status and dependency |
| --- | --- | --- |
| #583 | Closed | Reversal calculation and executable example landed in PR #605. |
| #584 | Closed | Refinement artifact design and v1.1 projection emitter landed in PRs #607 and #610. |
| #585 | In progress | Round 1 merged in #611; round 2 part 1 is on `585-agent-protocol-round2`, and round 3 has been dispatched. |
| #586 | In progress | Strict reversal verifier is in PR #637; general artifacts, logistic policy, and host-semantics evidence remain open. |
| #587 | Open | Research extension; hold for the comparison gate in #588. |
| #588 | Open | Controlled comparison; gate before investing in #587 or #589. |
| #589 | Open | Pure Nim subset investigation; coordinate with active codegen work in #581. |
| #590 | Open | Specification authorship and validation; local draft commit `4f787be` in `/workspace/eponym-590`. |
| #591 | Open | Per-step elaboration profile; local draft commit `623ad54` in `/workspace/eponym-591`. |
| #592 | In progress | Fresh-consumer harness is implemented on top of PR #637; it runs without producer worktree state or `.git` metadata. |
| #593 | Open | This is the roadmap spine; ticket cross-links remain outstanding. |

The strict reversal verifier applies the existing checked-definition
dependency graph and reports the exact `.ep` import hashes, policy, checker,
and allowed postulates. The LSP source replay from #636 remains explicitly
source-only and unverified; the strict verifier does not change that response.
The broader #586 policy still depends on trust reports from #576/#579 and the
agent workflow from #585, especially for host adapters and non-reversal claims.

## Recommended order

1. **Finish #585.** Complete the in-progress `define`/`replay` and adaptive
   stdio work. Keep the protocol's accepted-state and rejection-safety
   behavior as the basis for a policy-enforced workflow.
2. **Review #576, #579, and #578.** These are already implemented locally.
   Land the assumption and LSP trust reports before #586; keep the Vec
   representation guidance aligned with #581's codegen/boundary work.
3. **Complete #586.** Generalize the strict reversal profile's source and
   assumption pins to other artifacts, then add policy for host adapters and
   unresolved goals. Use #590's evidence levels so a checked theorem is not
   presented as proof that its specification or host implementation matches
   intent.
4. **Complete #592.** Confirm that the fresh consumer run reaches the expected
   verdict with the artifact, pinned policy, verifier/kernel sources, and
   exact `.ep` closure. The report documents what it trusts and excludes host
   runtime adapters; finish after PR #637 and this harness pass CI.
5. **Run #588 as the investment gate.** Compare checked incremental
   calculation with conventional implementation-then-proof on the same
   reversal task, tools, and budget. Use the result to decide whether more
   calculation machinery earns investment.
6. **Only then take up #587 and #589.** Keep #589 coordinated with #581 and
   limit its Nim claim to the semantics and effects the experiment actually
   models.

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
