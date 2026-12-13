# Verified calculation program roadmap

This roadmap records the ordering, dependencies, and decision gates for the
verified-calculation issues (#583–#593) and their follow-ups. Status reflects
`main` at `98472a3` and public issue/PR states checked on 2026-12-13. Open
pull requests are identified as pending and are not treated as landed work.

For the current runtime/codegen support contract and evidence, use
[`docs/runtime-fragment-contract.md`](runtime-fragment-contract.md) and
[`docs/runtime-capabilities.json`](runtime-capabilities.json); this roadmap
tracks the verified-calculation workflow and its dependencies.

## Current status

| Issue | State | Status and dependency |
| --- | --- | --- |
| #583 | Closed | Reversal calculation and executable example landed in PR #605. |
| #584 | Closed | Refinement artifacts and v1.1 projection emitter landed in PRs #607 and #610. |
| #585 | In progress | Merged support includes lemma application (#760), parameterized equality rewrites (#762), checked definition proposals, source-only replay, an in-memory accepted-root commit (#644), an end-to-end stdio define-to-commit flow (#659), a checked-source receipt (#692), lemma-citation provenance in transition DAGs (#754), malformed commit/replay envelope rejection (#793), and the fold-fusion producer flow exercised by #899. The receipt remains distinct from artifact acceptance; broader protocol capabilities remain open. |
| #586 | In progress | Strict verification covers pinned reversal v1.1/v1.2 and fold-fusion v1.1 (#662). #665 pins checker and Nim identity in every profile; #775/#778/#785 reject open steps, adapter declarations, and unknown fields; #806 requires the exact reachable-assumption set; #808 rejects duplicate JSON keys; #812 pins the full checker source closure; and #814 embeds that identity at compile time. The fresh-consumer flow in #899 now exercises acceptance under the pinned fold-fusion claim and policy. General claim schemas, adapter semantics, and host-semantics enforcement remain open. |
| #587 | Open | Research extension; hold for the comparison gate in #588. |
| #588 | Open | Comparison protocol, machine-side rehearsal, and hash-pinned solution-hidden starter bundles/materializer (#755) are in `docs/calculation-comparison.md` and `tests/fixtures/calculation-comparison/`; paired model runs and human review remain pending. |
| #589 | Closed (issue state) | PR #643 adds short-circuit semantics for translated Nim `and`/`or`; PR #761 adds a checked double-negation/identity example; PR #765 adds a checked Boolean policy refactoring. These are narrow examples; they do not establish the broader pure Nim subset or settle evaluation order, overflow, exceptions, and effects. Any further work needs a follow-up issue and remains coordinated with #581. |
| #590 | Closed | Specification authorship and validation guidance landed. |
| #591 | Closed | Reversal per-step elaboration profile landed. |
| #592 | Closed | Fresh consumer harness landed in #638; it verifies without producer worktree state or `.git` metadata. Follow-up #662 adds the same independent-consumer shape for fold fusion. |
| #593 | Open | This is the roadmap spine; linked issues now point back here. The program still awaits #588's empirical gate. |
| #609 | Closed | Checked v1.2 generalize transition landed in #641; strict policy support covers the pinned reversal generalization plus the separate fold-fusion v1.1 profile. Other shapes remain closed by default. |
| #581 | In progress | Runtime coverage remains partial and compositionality is the current priority. Use the runtime-fragment contract and codegen inventory as the support source of truth; #802 orders the shared runtime-plan work and persistent agent-to-consumer milestone, with R0 tracked by #803. R1 has since added recursive checked representation identity, q0-aware export analysis, plan-driven typed/direct boundary checks and adapters, dependent-record validation, and plan-derived wrapper spellings including symbolic Vec lengths (#901) under #805. Indexed-family support continues in #867: PRs #900, #902, and #903 add container, parameterized-family, and computed-index cases. These are bounded slices; the authoritative plan and full compositional closure remain unfinished. The generated logistic AST structure is executable, while numerical primitives and LBFGS remain host implementations. |
| #662 | Closed | Added a fail-closed `cataMapFusion` profile with pinned checker/source identity, refreshed-pin mutation rejection, and fresh-consumer verification. |
| #811 | Open | PR #899 now demonstrates the persisted producer-to-consumer path for fold fusion: develop through the public stdio protocol (#585), export the checked result and pinned policy, accept it in a fresh consumer through the strict verifier (#586), compile and run the implementation through ordinary Nim, and reject a behavior mutant. The public bundle format (`eponym.agent-refinement-bundle/v1`), exporter, and consumer tool remain limited to the supported fold-fusion profile; broader claim shapes and runtime coverage remain open. This is distinct from #592's fixed-artifact consumer demo and depends on the evolving #585/#586 acceptance contract. |

The strict verifier applies the existing checked-definition
dependency graph and reports exact `.ep` import hashes, policy, checker,
and reachable postulates for the exact profiles it accepts: reversal v1.1,
reversal v1.2 generalization, and `cataMapFusion` fold fusion v1.1. PR #665
also pins checker source and Nim-version identity in each profile; PR #814
makes the source-closure identity reflect the verifier binary's compile-time
sources rather than whichever source files happen to be present at run time.
The LSP source replay from #636 remains explicitly source-only and unverified; the
strict verifier does not change that response. PR #645 also requires the
artifact's specification hash to match the pinned source-closure hash and
reports that identity in the verifier result. The broader #586 policy still
needs general artifact, host-adapter, and host-semantics coverage.

## Recommended order

1. **Continue #581 through the shared compositional work order in #802.**
   Define the runtime fragment and evidence before changing admission rules;
   then make representation, boundary obligations, operations, and generic
   calls consume shared recursive plans. Do not turn each successful nested
   type into a new production exception. Once the shared boundary is stable,
   select an application-specific host-operation contract for reducing the
   logistic example's remaining trusted primitives. The logistic example
   constructs and evaluates a checked CExpr/VExpr computation through
   generated code, including the index-changing `vMatVec` fold. Its
   scalar vector subtraction and matrix multiplication remain explicit
   trusted Nim bindings; scalar softplus, float addition, scalar
   subtraction, and the zero seed are host primitives, while vector traversal,
   softplus traversal, and accumulation are checked. PR #668 adds generated
   same-index zip with runtime checks for both input lengths. PRs #689/#691
   add exact dependent callback boundaries; follow-up #693 permits distinct direct
   scalar input/output representations while retaining length checks. Callback
   semantics and purity remain trusted. The data AST
   constructor directly stores `Vec Float n`, removing the host identity
   conversion. Its narrow
   internal indexed-callback lowering does not add general support for
   dependent callbacks crossing a Nim boundary. Other dependent-result
   eliminators remain unsupported, and LBFGS remains host-driven. Continue
   shrinking the remaining host kernels while retaining independent result
   checks. With #738 and #757 closed by PRs #739 and #759, choose the next
   trusted operation from an application-specific contract.
2. **Connect #585 commits to independent acceptance.** The server can record
   a fully checked, client-adopted root and leave the prior root intact on
   rejection. PR #692 returns a content receipt for the adopted document and
   generated sources, but it is not persistent and does not invoke the strict
   artifact verifier. Bind the exact committed source and claim to a
   caller-pinned policy before reporting independent acceptance.
3. **Broaden #586 beyond fixed profiles.** The strict verifier now covers
   three fixed claims. Add a data-driven policy mechanism only after multiple
   profiles establish the common contract; keep host-adapter and
   specification-fidelity evidence distinct from kernel checking.
4. **Run #588 as the investment gate when trial telemetry and reviewers are
   available.** Follow `docs/calculation-comparison.md` to compare checked
   incremental calculation with conventional implementation-then-proof on
   matched reversal and fold-fusion tasks. The current environment cannot
   collect provider usage or blinded review data, so it cannot support a
   credible paired-trial result.
5. **Extend the pure Nim bridge only after the comparison gate.** #589 is
   currently closed in GitHub, but its two checked examples (#761 and #765)
   do not resolve the broader subset questions. If #588 justifies continued
   investment, track that work in a follow-up issue and define the supported
   forms, evaluation order, overflow, exceptions, and effects before claiming
   broader coverage. Keep #587 behind the comparison result from #588.

The producer-to-consumer path now has pinned reversal v1.1 and v1.2 profiles.
Follow-up #662 adds one non-reversal fold-fusion profile and repeats acceptance
in a fresh source tree; #665 pins the checker identity across all three
profiles. These are three concrete cases, not broad verifier support.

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

All ten issue descriptions from #583 through #592 link back to this roadmap;
this was checked against GitHub on 2026-12-10. No issue-description link is
currently missing. The related #811 acceptance slice links to #585, #586,
#592, and #802, but its description does not link back to this roadmap. The
#811 roadmap link remains an issue-description follow-up; we have not edited
that description in this documentation-only update. The roadmap issue #593
itself remains open for program acceptance after the #588 comparison gate.
