# Runtime plan migration table (#805, Gate 1 of #581)

One row per semantic decision. "Source of truth" is where the decision
is made today; "remaining duplicate" names any second walker that
still independently admits/rejects the same construct, or the bounded
compatibility path retained on purpose. A row is done when every
strict public boundary derives the decision from the plan and the
remaining paths are enumerated, justified, and fail closed.

| # | Decision | Source of truth | Consumers | Remaining duplicate / bounded path | Deletion or fallback proof | Acceptance fixture |
|---|---|---|---|---|---|---|
| 1 | Checked/nominal identity, public vs internal carrier | `ReprType.identityName/identityRef`, `sourcePath`, trust/capability/conversion fields (`classifyReprPlan`) | direct entry, typed/dynamic/runtimeValue wrappers, boundary preview | Codec-mapped positions enter the plan as opaque carrier; `runtimeRecordTrusted` dependent records plan structurally. Internal body entry is wrapper-nested, not exported (PR #917). | Same-layout types (Int/Nat/Bool-as-int) distinguished by plan facts, not carrier. | `test_runtime_plan_identity.nim`, `test_checked_body_visibility.sh` |
| 2 | Binder classification (source/runtime/static/q0), index environments | `BinderClassification` record + per-block cache; `NatIndexPlan`/`lowerNatIndexPlan` | all six former `genericRuntimeInfo` sites, direct + typed index lowering | Vec denotation is recorded in the plan (`indexPlan`, classified from the checked index term against the recorded binder environment; Sigma/Pi binder names and markers recorded); only conditional/defined-function indices and unannotated internal plans fall back to classifying surface Vec syntax. Generic-binder formals spell from classification (plan has no generic-binder position). | Differing flag combinations are recorded per surface, not recomputed; parenthesized/command index spellings agree across boundaries. | `test_binder_classification_recorded.nim`, `test_adapter_plan_from_plan.nim` |
| 3 | Type spelling and ABI (symbolic arrays, proc pragmas) | `nimSurfaceType` from plan nodes (data + callback), aligned-plan admission for typed wrappers (PR #920) | typed, dynamic, runtimeValue wrappers | Surface walk retained for: Value-only wrappers with no aligned plan, q0 binders, Nim-written proc types (pragmas/grouping are surface facts), ordinary runtime-binder symbolic arrays, record-field host types. | Plan spelling is admission for aligned compiled typed wrappers; walk cannot admit what the plan rejects there. | `test_surface_type_from_plan.nim`, `test_wrapper_spelling_from_plan.nim` |
| 4 | Recursive data validation and conversion | One `appendBoundaryChecks` walk over the plan (shape phase before scalar phase); direct entry is the one Vec-length authority | direct entry, postulate forwarders, eliminator motive validation | Typed conversion discharges only Bool-canonicality via the private body entry; Nat/length/result checks stay. Checked-body call sites still call the checked entry (optimization, not a gate blocker). | Identity containers emit no rebuild; one length check per Vec. | `test_boundary_validation_precedence.nim`, `test_vec_length_authority.nim`, `test_identity_container_rebuild.nim`, `test_checked_entry_body_split.nim` |
| 5 | Callback adaptation and invocation checks | `reprPlanNeedsInvocationAdapter` from plan fields; `boundaryAdapterPlan` recurses on plan nodes | typed wrapper, direct invocation adapter, dependent-Vec/dependent-callable telescopes | Surface spelling consulted only for carrier-shape validation where the walk spelled the position and symbolic array length expression. | No-conversion callable crosses unwrapped; obligation delegated to direct invocation adapter, one authority. | `test_adapter_plan_from_plan.nim`, `test_callback_scalar_validation.nim`, `test_dependent_callable_signatures.nim` |
| 6 | Generic/import/export registration, signature closure | `classifyRuntimeClosure` follows signature references transitively; dependency-ordered emission; direct-entry guard uses export registry | compileBlockProcs, typed index lowering, cross-block reuse | Cross-block body-entry names not threaded through export registry (wrapper falls back to checked entry); generic helper in signature index: direct compiles, typed fail-closed. | Signature-only helper (`double` in `Vec[Nat, double(n)]`) registers and checks like an early export. | generic/signature-closure suites in `tools/ci-local.sh` |
| 7 | Record/indexed-family metadata, trusted codec | Descriptor metadata + plan nodes; codec positions `trust=codec`, transport-only | boundary validation, eliminators, Value codec, postulate forwarders | Scrutinee-value-dependent motives and non-uniform parameters reject by name (representation-changing, Gate 3 design decision). | Forged wrong-index/forged-payload rejection at typed, direct, codec, forwarder boundaries. | `test_dependent_record_fields.nim`, `test_indexed_family_*.nim`, `test_codec_plan_position.nim` |
| 8 | Boundary diagnostics, public vs trusted-internal entries | `runtimeTypeFailureReason` path-specific reasons; plan `sourcePath` in diagnostics | typed wrapper failures, array/seq diagnostic, strict rejection | Diagnostics not yet consolidated into one path-specific scheme across all consumers (contract: "consolidating path-specific diagnostics" remains). | Unsupported index/host meaning rejects naming the sub-shape and remedy. | embedded error-path fixtures |

## Status

Rows 1, 4, 5, 7 are plan-authoritative for strict public boundaries,
with the bounded paths above. Rows 2, 3, 6, 8 retain enumerated
compatibility paths: conditional/defined-function Vec denotation fallback, Value-only/q0/
proc-type spelling, cross-block body-entry fallback, and diagnostic
consolidation. Those are the remaining Gate 1 work; none is a second
admission authority for an aligned strict typed boundary.

Optimization candidates that do not block this gate: checked-body
call-site discharge, cross-block body-entry threading.
