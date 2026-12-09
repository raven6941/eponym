# Verified calculation program roadmap

This roadmap records the ordering, dependencies, and decision gates for the
verified-calculation issues (#583–#593) and their follow-ups. Status reflects
the public issue states and merged work through 2026-12-09.

## Current status

| Issue | State | Status and dependency |
| --- | --- | --- |
| #583 | Closed | Reversal calculation and executable example landed in PR #605. |
| #584 | Closed | Refinement artifacts and v1.1 projection emitter landed in PRs #607 and #610. |
| #585 | In progress | Merged support includes lemma application, named equality rewrite, checked definition proposals, source-only replay, an in-memory accepted-root commit (#644), an end-to-end stdio define-to-commit flow (#659), a checked-source receipt (#692), and lemma-citation provenance in transition DAGs (#754). The receipt is not an artifact-verification result; broader protocol capabilities remain open. |
| #586 | Open | Strict verification covers pinned reversal v1.1/v1.2 and one concrete fold-fusion v1.1 profile (#662); #665 pins checker source and Nim-version identity in every profile. #692 adds a checked-source receipt but does not connect commits to the strict verifier. General artifact policy, adapters, and host-semantics enforcement remain open. |
| #587 | Open | Research extension; hold for the comparison gate in #588. |
| #588 | Open | Comparison protocol, machine-side rehearsal, and hash-pinned solution-hidden starter bundles/materializer (#755) are in `docs/calculation-comparison.md` and `tests/fixtures/calculation-comparison/`; paired model runs and human review remain pending. |
| #589 | Closed (issue state) | PR #643 adds short-circuit semantics for translated Nim `and`/`or`; PR #761 adds a checked double-negation/identity example; PR #765 adds a checked Boolean policy refactoring. These are narrow examples; they do not establish the broader pure Nim subset or settle evaluation order, overflow, exceptions, and effects. Any further work needs a follow-up issue and remains coordinated with #581. |
| #590 | Closed | Specification authorship and validation guidance landed. |
| #591 | Closed | Reversal per-step elaboration profile landed. |
| #592 | Closed | Fresh consumer harness landed in #638; it verifies without producer worktree state or `.git` metadata. Follow-up #662 adds the same independent-consumer shape for fold fusion. |
| #593 | Open | This is the roadmap spine; linked issues now point back here. The program still awaits #588's empirical gate. |
| #609 | Closed | Checked v1.2 generalize transition landed in #641; strict policy support covers the pinned reversal generalization plus the separate fold-fusion v1.1 profile. Other shapes remain closed by default. |
| #581 | In progress | Typed indexed AST construction and folds landed in #640, #642, and #646; #648 executes generated checked CExpr/VExpr evaluation for logistic loss. #652/#653 add dependent fold results; #660 adds supported pure-length generic `Vec` codegen. PR #664 checks softplus traversal and accumulation; #668 adds generated same-index `vzipWith` and replaces the logistic vector-subtraction loop. PRs #689/#691 add checked same-index dependent Nim callback boundaries with dynamic length checks; #693 extends that boundary to different mapped scalar representations. Runtime checks now cover nested indexed payloads (#732/#734/#735), direct scalar boundaries (#739), recursive `Vec` values (#741), and `Vec`/`List` of supported `Sigma` values (#743/#746/#749/#752); generic `List` folds are supported by #753. PR #759 closed #757 by adding scalar-domain validation inside non-indexed `Sigma` boundaries. PR #788 adds inline specialization for simple checked generic helpers in generic List folds; PR #791 closes #789 with concrete structural element composition, and PR #792 closes #790 with explicit structural witnesses and recursive boundary validation for supported generic carriers. Automatic derivation from arbitrary Nim structure, unsupported dependent callback shapes, and broader dependent motive shapes remain open under the #581 public-boundary audit. Scalar Float operations, lookup, matrix multiplication, and LBFGS behavior remain host operations; several are trusted primitives. |
| #662 | Closed | Added a fail-closed `cataMapFusion` profile with pinned checker/source identity, refreshed-pin mutation rejection, and fresh-consumer verification. |

The strict verifier applies the existing checked-definition
dependency graph and reports exact `.ep` import hashes, policy, checker,
and reachable postulates for the exact profiles it accepts: reversal v1.1,
reversal v1.2 generalization, and `cataMapFusion` fold fusion v1.1. PR #665
also pins checker source and Nim-version identity in each profile. The LSP
source replay from #636 remains explicitly source-only and unverified; the
strict verifier does not change that response. PR #645 also requires the
artifact's specification hash to match the pinned source-closure hash and
reports that identity in the verifier result. The broader #586 policy still
needs general artifact, host-adapter, and host-semantics coverage.

## Recommended order

1. **Continue #581 by shrinking the trusted runtime boundary.** The logistic
   example now constructs and evaluates a checked CExpr/VExpr computation
   through generated code, including the index-changing `vMatVec` fold. Its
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

The participating issues link back to this roadmap from their descriptions.
