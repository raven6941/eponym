# Code generation coverage and Nim boundaries

This document scopes issue [#581](https://github.com/raven6941/eponym/issues/581).
It separates two related promises: checked Eponym programs should have a
runtime path, and values crossing between Eponym and Nim should use the
cheapest representation that preserves the declared contract.

The current target, composition laws, and explicit exclusions are in the
[runtime-fragment contract](runtime-fragment-contract.md). Its machine-readable
[capability manifest](runtime-capabilities.json) records representation,
typed/direct boundaries, operations, generic/import behavior, trust, backend,
evidence, and gaps separately. The manifest test verifies that cited fixtures
exist and run in the local CI matrix. A concrete fixture is evidence for its
rule; it does not imply unrestricted recursive closure.

The independent generated closure baseline in
[`test_runtime_closure_generator.py`](../tools/test_runtime_closure_generator.py)
samples Nat/Bool leaves composed with List, Option, and nondependent Sigma to
depth three. It checks strict typed and direct identity calls, plus a generic
`List[A]` identity at five representative nested and product shapes. Generated
operations cover typed/direct library `List.length`, `List.append`, and
identity-callback `List.map` across the eight selected List child shapes,
including rejection of invalid nested Nat and direct Bool inputs and invalid
callback results. Generic
append is tested at five representative `List[A]` instantiations. The fixed
`List[Option[Nat]]` map case also checks callback capture and result validation.
Separate alternate-result map fixtures cover all eight selected `List[A]`
input shapes mapped to `List[Option[Nat]]`, checking typed and direct callbacks
and nested Nat-result rejection for each shape.
It checks malformed scalar payloads and revalidation after host mutation.
The generator also crosses the shapes landed after the base grammar:
runtime-length and static Vec, dependent Sigma, a dependent record, a
dependent callable result, helper-calling-helper, a checked closure return,
and an accumulator-changing vecElim fold (typed and direct, wrong-length and
noncanonical rejection), plus an indexed family with container and
higher-order occurrences and an eliminator-computed index (wrong-index
rejection). It asserts no evaluator/Value-backend symbols in the generated
strict main-module C, and that the known rejected array-Vec-into-seq-callback
form fails with the no-O(n)-conversion diagnostic and plan path. A
shape-by-operation/context cross-product crosses eight specimen shapes
with identity, construction, projection, fold, callback, and helper-chain
operations in plain, nested-container, Sigma, and record-field contexts
at both boundaries, and imported helper chains compose List/Option and
Vec library helpers across producer/consumer modules. The full coverage
matrix is in
[`runtime-fragment-contract.md`](runtime-fragment-contract.md#generated-closure-evidence-gate-2--r6);
with the cross-product and helper chains in place the Gate 2 exit
criterion is met for the declared grammar (List-of-dependent-callback in
one block remains the separate qualified-imports issue #898).

## Current pipeline

Checking and runtime generation are separate stages. The elaborator can
accept a term that has no Nim representation. The generated runtime then has
three possible routes:

| Route | Generated runtime | Boundary cost | Ordinary `eponymBlock` (strict by default) |
| --- | --- | --- | --- |
| Interpreter | Evaluate checked `Value` terms | Value conversion and interpreter dispatch | Rejected |
| Value backend | Ahead-of-time Nim procedures over Eponym `Value`s | Typed codecs encode/decode values | Rejected |
| Representation backend | Nim procedures over mapped host types (`int`, `seq[T]`, arrays, tuples, closures, opaque mapped types) | Identity when the wrapper types agree; required checks remain | Accepted |

The compiler reports the emitted backend per definition. A backend report
does not by itself guarantee that a typed Nim wrapper can be generated; the
wrapper must also reconstruct the checked Pi telescope and map each live
argument and result to a Nim type. `compileTimeOnly(name)` explicitly opts a
definition out of runtime generation. An unmarked runtime definition that
cannot be represented must fail strict compilation with a reason naming the
missing representation or operation.

Checked quantity-zero binders are removed from the generated Nim signature
before their types are mapped. This includes proof-type binders with no runtime
representation. The checked binder remains in the Pi telescope; Value-backed
calls use an inert unit witness, while direct representation calls omit it.

For built-in `Bool`, `runtimeType(Bool, int)` retains the direct backend's
integer encoding (`true = 1`, `false = 0`); typed wrappers expose Nim `bool`
and convert at the call and result boundary, including inside callback
arguments and results wherever the callable sits (argument, product/list
element, or definition result); see
[`test_callback_bool_int_adaptation.nim`](../tests/test_callback_bool_int_adaptation.nim).
Curried callback telescopes (`Bool -> Bool -> Bool`) and parenthesized
higher-order arguments adapt through the same plan; see
[`test_curried_callback_adaptation.nim`](../tests/test_curried_callback_adaptation.nim).
With `runtimeType(Bool, bool)`,
the direct backend uses native Nim `bool`, including for constructors and
`boolElim`.

Direct typed wrappers validate plain-`int` `Nat` arguments and results.
Exported `eponymCompiledRepr_*` procedures validate `Nat` and Bool-as-`int`
arguments and results, including calls that bypass ordinary typed wrappers.
`Int` remains unrestricted. Focused embedded coverage is in
[`test_runtime_direct_scalar_boundary.nim`](../tests/test_runtime_direct_scalar_boundary.nim).
The same scalar validation recurses through Sigma/List/Option/Vec payloads,
postulate forwarders (which also validate indexed-family stored indices on
arguments and result, #867), and — via a generated invocation adapter — callback
signatures wherever the callable sits, so a noncanonical value is rejected
on the call even when checked code consumes it internally; see
[`test_callback_scalar_validation.nim`](../tests/test_callback_scalar_validation.nim);
the postulate-forwarder indexed check is
[`test_indexed_family_postulate_forwarder.nim`](../tests/test_indexed_family_postulate_forwarder.nim).
Vec length indices are one language at both boundaries: the direct
analysis classifies the checked index term and the typed analysis the
surface AST into a shared `NatIndexPlan`, lowered once to checked host
arithmetic, so parenthesized/command spellings (`Vec[Nat, (add n m)]`)
validate typed and direct alike;
[`test_vec_callback_signature.nim`](../tests/test_vec_callback_signature.nim)
is the evidence.

Typed boundary adapters are compositional: identity-mapped element types keep
the direct `seq[T]` path, and a supported element conversion is lifted through
`Vec` while retaining its direct representation. For example, with
`runtimeType(Bool, bool)`, the wrapper and generated direct code both use
`Vec[Bool,n]` as `seq[bool]`, so the boundary is an identity conversion. The
dynamic vector length check is retained, with one authority: the direct
entry checks each Vec length once (data positions in its shape checks,
callback positions in the invocation adapter), and the typed wrapper's
elementwise conversion -- which rebuilds into a seq of the input's length,
so it creates no new length obligation -- does not re-check it. Wrong
lengths still reject at the typed wrapper, raised by the direct entry.
`tests/test_vec_length_authority.nim` pins the generated-code counts and
both boundaries' rejection; the direct entry's shape and scalar
validation phases come from one plan recursion, shape phase first
(`tests/test_boundary_validation_precedence.nim`); end-to-end coverage is in
`tests/test_codegen_phase2_vec_e2e.nim`. Container rebuild has one
identity decision: a container rebuilds elementwise only when some
contained plan converts, and identity-layout subtrees pass through for
the direct entry to validate. Literal/static-length Vec arrays are
containers in that decision too -- a converting element inside
`array[3, bool]` rebuilds into `array[3, int]` of the same static
length instead of rejecting the definition;
`tests/test_identity_container_rebuild.nim` is the evidence. The
checked entry also splits for internal callers: a definition whose
signature carries a validation obligation emits a private body
entry (genSym proc, threaded through the cross-block export
registry) omitting every boundary check, where a caller can
select it (referenced from a checked body or signature,
wrapper-selectable, or import-origin; demand-driven, since
emission recompiles the body). Checked-body call sites
select it, since values inside checked code are canonical; the
typed wrapper selects it only when the wrapper itself discharged
every obligation: its Bool conversion (`bool -> 0/1` under
`runtimeType(Bool, int)`, canonical by construction), or its
indexed-family guard walk on every indexed argument and result
position. The checked direct entry keeps every check for
importing callers.
`tests/test_checked_entry_body_split.nim`,
`tests/test_record_validation_authority.nim`,
`tests/test_indexed_family_validation_authority.nim`,
`tests/test_crossblock_body_entry.nim`, and
`tests/test_checked_body_visibility.sh` are the evidence.

## Core term-kind inventory for direct representation codegen

This inventory distinguishes a core term constructor from its supported
runtime shapes. “Supported” does not mean every checked term of that kind is
representable: the enclosing signature, mapping, quantity, and type-directed
guards still apply. New core term kinds and new runtime forms must update this
table and add a strict-codegen fixture (issue #699).

| Core term kind | Direct representation backend |
| --- | --- |
| `tV` | Supported when the bound slot has a selected representation. |
| `tR` | Supported for a mapped runtime value, emitted definition/postulate forwarder, or recognized constructor/eliminator. Bare eliminators without a result motive and unmapped references fail with named diagnostics. |
| `tInt`, `tNatLit` | Integer and natural literals lower to Nim `int` literals when the expected representation is `repInt`. |
| `tPrim` | `addInt`, `subInt`, and `mulInt` lower to Nim arithmetic when fully applied to `repInt` operands. |
| `tPair`, `tFst`, `tSnd` | Supported as Nim tuples/projections for representable Sigma components; a dependent `Sig(n: Nat, Vec[T, n])` (or `Sig(q: Sig(Nat, Bool), Vec[T, fst q])`, projecting a Nat leaf) validates the Vec length against the first component at the boundary, while other live dependent indices are rejected by name. |
| `tLet` | Supported when the bound value and body are representable. Linear straight-line `int`/non-Vec sequence chains may use the destination-passing optimization; other lets keep ordinary bindings. |
| `tApp` | Supported for representable direct calls, primitive applications, beta-reduced lambdas, and eliminators whose exact representation/motive/method shape has a lowering. Other applications fail closed. |
| `tLam` | Supported only when a closure representation is known or the lambda is immediately applied. That includes a lambda argument to a higher-order callback binder, whose domain representation supplies the expected closure type. An untyped lambda argument without an expected closure type is rejected. |
| `tC`, `tAbsurd` | Not general runtime values in this backend; no direct lowering is currently defined. |
| `tPi`, `tSi`, `tNatSing`, `tType` | Used in checked types and indices, not emitted as ordinary runtime values. A restricted `Pi`-valued closure is a value only when its flattened signature is representable. |
| `tMeta` | Never a valid post-elaboration runtime term; unresolved metavariables fail closed. |

Representative fixtures: scalar terms and eliminators are in
[`test_codegen_phase2.nim`](../tests/test_codegen_phase2.nim); collection
representations are in [`test_codegen_phase2_vec.nim`](../tests/test_codegen_phase2_vec.nim),
[`test_codegen_phase2_list.nim`](../tests/test_codegen_phase2_list.nim),
[`test_codegen_phase2_option.nim`](../tests/test_codegen_phase2_option.nim), and
[`test_codegen_phase2_vec_e2e.nim`](../tests/test_codegen_phase2_vec_e2e.nim);
closures are in [`test_codegen_pi_result.nim`](../tests/test_codegen_pi_result.nim)
and [`test_codegen_dependent_callback.nim`](../tests/test_codegen_dependent_callback.nim);
Sigma tuples and dependent boundary checks are in
[`test_require_compiled_paxos.nim`](../tests/test_require_compiled_paxos.nim).
The strict-mode scalar, direct-call, closure, and nondependent Sigma
acceptance path is exercised by
[`test_codegen_strict_forms.nim`](../tests/test_codegen_strict_forms.nim);
strict public-wrapper paths for `List` and `Option` eliminators are covered by
[`test_codegen_strict_list.nim`](../tests/test_codegen_strict_list.nim) and
[`test_codegen_strict_option.nim`](../tests/test_codegen_strict_option.nim);
`List[Option[Nat]]` and `List[Option[Sig(Nat, Bool)]]` compositions, including
nested Nat/Bool boundary checks and the Bool/int adapter, are covered by
[`test_list_option_composition.nim`](../tests/test_list_option_composition.nim);
recursive List/Option nesting and products with nested List/Option fields,
including negative Nat rejection through typed and direct wrappers, are
covered by
[`test_nested_list_option_composition.nim`](../tests/test_nested_list_option_composition.nim);
finite `runtimeDerive` record products compose through direct `List`, `Option`,
and `Vec` boundaries with recursive Nat-field validation, covered by
[`test_runtime_record_collections.nim`](../tests/test_runtime_record_collections.nim);
`List[Pi(Nat, Nat)]` callback elements, including an Eponym `lam` stored in
the List and invoked by `listElim`, are covered by
[`test_list_callable_composition.nim`](../tests/test_list_callable_composition.nim);
`Vec[Pi(Nat, Nat), n]` elements, including captured Nim closures and a checked
Eponym `lam` stored in the Vec and invoked by `vecElim`, are covered by
[`test_vec_callable_composition.nim`](../tests/test_vec_callable_composition.nim);
`Option[Pi(Nat, Nat)]` payloads preserve host closures and checked lambdas
through typed/direct boundaries and `optionElim`, covered by
[`test_option_callable_composition.nim`](../tests/test_option_callable_composition.nim);
`List[Option[Pi(Nat, Nat)]]` composes both collection layers and callable
payloads through typed/direct boundaries, including a checked lambda called
through nested eliminators, covered by
[`test_list_option_callable_composition.nim`](../tests/test_list_option_callable_composition.nim);
callbacks stored in a List may return `Option[List[Nat]]`; typed and direct
wrappers preserve `none`/`some` and reject a negative Nat in the nested
result, covered by
[`test_list_callback_nested_result.nim`](../tests/test_list_callback_nested_result.nim);
a dependent callback with type `Pi(n: Nat, Pi(xs: Vec[Nat, n], Vec[Nat, n]))`
also composes as an `Option` payload; typed and direct entries reject a
wrong-length result even when the surrounding checked function consumes it,
covered by
[`test_dependent_callable_composition.nim`](../tests/test_dependent_callable_composition.nim);
general dependent callable signatures (dependent later domains, dependent
results, Pi payloads in Vec/Option/Sigma, dependent Sigma/record-field
callables) admit under per-invocation index validation, covered by
[`test_dependent_callable_signatures.nim`](../tests/test_dependent_callable_signatures.nim);
bare and partially-applied constructor values (`suc` passed to `map`,
`cons Nat x` awaiting its tail) eta-expand at expected function positions,
covered by
[`test_ctor_function_value.nim`](../tests/test_ctor_function_value.nim);
bare and partially-applied generic helpers (`map[Nat, Nat]` as a definition
body, `map[Nat, Nat](suc)` awaiting its list) eta-expand the same way,
covered by
[`test_generic_helper_eta.nim`](../tests/test_generic_helper_eta.nim);
the same Option payloads are supported as Vec elements, with dynamic-length
wrappers and nested scalar validation covered by
[`test_vec_option_composition.nim`](../tests/test_vec_option_composition.nim);
generic indexed constructor layouts and cross-module type reuse are exercised
by [`test_runtime_indexed_family_generic.nim`](../tests/test_runtime_indexed_family_generic.nim);
mutual-family boundaries and folds, including host-mutated scalar payloads,
are covered by [`test_runtime_mutual_family_group.nim`](../tests/test_runtime_mutual_family_group.nim)
and, for Bool-indexed and mixed Nat/Bool groups,
[`test_indexed_family_mutual_bool_groups.nim`](../tests/test_indexed_family_mutual_bool_groups.nim),
for mixed indexed/unindexed groups and external family payloads,
[`test_indexed_family_unindexed_group_payload.nim`](../tests/test_indexed_family_unindexed_group_payload.nim),
for a grouped conditional cross-family child index and the
`<Family>RuntimeNode` carrier alias,
[`test_indexed_family_conditional_group_carrier.nim`](../tests/test_indexed_family_conditional_group_carrier.nim),
[`test_runtime_scalar_boundary_group.nim`](../tests/test_runtime_scalar_boundary_group.nim),
dependent mutual-group motives by
[`test_indexed_family_mutual_dependent_motives.nim`](../tests/test_indexed_family_mutual_dependent_motives.nim),
higher-order recursive occurrences (mutual and single-family,
dependent telescope index, parameterized group, wrong-index and
wrong-family produced-node rejection) by
[`test_indexed_family_mutual_ho_occurrences.nim`](../tests/test_indexed_family_mutual_ho_occurrences.nim),
and the negative motive fixtures
[`test_runtime_mutual_family_group_rejects_bad_motive.sh`](../tests/test_runtime_mutual_family_group_rejects_bad_motive.sh)
and
[`test_runtime_mutual_family_group_rejects_value_motive.sh`](../tests/test_runtime_mutual_family_group_rejects_value_motive.sh).
`ReprType` identity preservation across equal layouts, recursive List
children, nominal identity fields, signature source paths, and the
queryable trust-class/capability/conversion plan fields (aggregated over
children, printed by the boundary preview) is checked by
[`test_runtime_plan_identity.nim`](../tests/test_runtime_plan_identity.nim)
and the boundary-preview snapshots. Binder classification recorded
once per block and read consistently by the typed, dynamic, and
runtimeValue surfaces is checked by
[`test_binder_classification_recorded.nim`](../tests/test_binder_classification_recorded.nim).
`unitTy`/`unitv` is an ordinary runtime value with the Nim `tuple[]`
carrier (issue #864): it crosses typed and direct boundaries and composes
in containers, Sigma components, and callback signatures, with no
boundary validation (the carrier has exactly one value). Evidence:
[`test_unit_runtime_carrier.nim`](../tests/test_unit_runtime_carrier.nim).
Compile-time-only and rejection behavior is covered by
[`test_embedded_macro_forms.nim`](../tests/test_embedded_macro_forms.nim) and
[`test_embedded_error_path.nim`](../tests/test_embedded_error_path.nim),
including the rejection of runtime callers of explicitly compile-time-only
definitions in
[`embedded_err_compiletime_runtime_reference.nim`](../tests/fixtures/embedded_err_compiletime_runtime_reference.nim).
Strict Bool elimination is covered by
[`test_codegen_strict_forms.nim`](../tests/test_codegen_strict_forms.nim), and
the inline-lambda beta-reduction form by
[`test_codegen_strict_beta_red.nim`](../tests/test_codegen_strict_beta_red.nim).

The direct-representation inventory rows map to their executable or
intentional-rejection evidence as follows:

| Inventory row | Fixture evidence |
| --- | --- |
| `tV`, `tR`, `tInt`, `tNatLit`, `tPrim` | [`test_codegen_phase2.nim`](../tests/test_codegen_phase2.nim), [`test_require_compiled.nim`](../tests/test_require_compiled.nim) |
| `tPair`, `tFst`, `tSnd` | [`test_codegen_strict_forms.nim`](../tests/test_codegen_strict_forms.nim), [`test_require_compiled_paxos.nim`](../tests/test_require_compiled_paxos.nim) |
| `tLet` | [`test_codegen_phase2.nim`](../tests/test_codegen_phase2.nim), [`test_codegen_q1_inplace_scalar.nim`](../tests/test_codegen_q1_inplace_scalar.nim) |
| `tApp` | [`test_codegen_generic_apply.nim`](../tests/test_codegen_generic_apply.nim), [`test_codegen_strict_list.nim`](../tests/test_codegen_strict_list.nim), [`test_codegen_strict_option.nim`](../tests/test_codegen_strict_option.nim) |
| `tLam` | [`test_codegen_strict_beta_red.nim`](../tests/test_codegen_strict_beta_red.nim), [`test_codegen_pi_result.nim`](../tests/test_codegen_pi_result.nim), [`test_codegen_dependent_callback.nim`](../tests/test_codegen_dependent_callback.nim) |
| `tC`, `tAbsurd` | [`test_unit_runtime_carrier.nim`](../tests/test_unit_runtime_carrier.nim) compiles `unitv` strict as the `tuple[]` carrier; [`test_embedded_macro_forms.nim`](../tests/test_embedded_macro_forms.nim) keeps an absurd definition compile-time-only. |
| `tPi`, `tSi`, `tNatSing`, `tType` | [`test_codegen_strict_forms.nim`](../tests/test_codegen_strict_forms.nim), [`test_require_compiled_paxos.nim`](../tests/test_require_compiled_paxos.nim), [`embedded_err_require_compiled_erased_vec_index.nim`](../tests/fixtures/embedded_err_require_compiled_erased_vec_index.nim) |
| `tMeta` | Metavariables are not post-elaboration runtime terms; [`test_sheds.nim`](../tests/test_sheds.nim) covers their editor-facing state, and incomplete runtime definitions are gated in [`test_embedded_error_path.nim`](../tests/test_embedded_error_path.nim). |

The Value-level compiled backend has a separate term inventory and must not be
used to imply that a term has a direct Nim representation. This table is the
starting census, not the completion proof: #699 requires fixtures to exercise
each listed runtime form and the strict-mode boundary.

## Target contract

For every checked definition reachable from a runtime entry point, either:

1. Eponym emits a callable Nim implementation and a boundary that preserves
   the checked signature; or
2. the programmer explicitly marks the definition `compileTimeOnly`, in
   which case it cannot be called from Nim or from a runtime definition.

This contract is about Eponym's checked language. It does not mean arbitrary
Nim bodies are verified, nor that a Nim type proves a dependent index it
cannot express. Runtime checks remain necessary when the host type cannot
encode an Eponym invariant, such as a sequence length indexed by a dynamic
Nat. A `runtimeType` mapping remains a trusted claim about host layout.

## Representation selection

At a callable boundary, classify each Pi binder consistently:

| Eponym binder | Nim boundary form |
| --- | --- |
| `Univ` type parameter | Nim generic type parameter when the body is parametric in it |
| Pure length/index parameter used only in types | `static[int]` generic parameter |
| Computational index | Ordinary runtime formal with the mapped primitive representation |
| Quantity-zero binder | Erased before host type mapping; no runtime formal |
| Other runtime value | Mapped Nim formal, with a codec only when representations differ |

A `runtimeCodec` type is a mapped formal of this
kind: its declared host carrier enters the direct plan as an opaque
representation (`trust=codec`, `conversion=adapting`), transported
through data, container, Sigma, and callback positions without checked
code inspecting it; family constructors/eliminators remain outside the
fragment. [`tests/test_codec_plan_position.nim`](../tests/test_codec_plan_position.nim)
covers the positions.

The mapped Nim formal's spelling for a data or arrow/Pi callback
position is derived from
the direct representation plan node when the plan aligns with the
source telescope (`nimSurfaceType`; Pi binder names are recorded in
the plan, anonymous binders spell `runtimeCallbackArg<i>`), so
carrier selection has one
authority; the surface-syntax walk remains for Nim proc types
(pragmas/grouping are surface facts) and wrappers without an aligned
plan. Typed first-order symbolic arrays use the source binder name recorded
on the plan node when that binder is declared as a wrapper static generic;
the adapter rebuild's output array length is that same recorded
name, with the surface length as carrier validation only; an ordinary
runtime binder that only appears in Vec length positions compiled as
a static parameter, so the plan cannot spell it and the boundary
rejects by name. The
dynamic and runtimeValue wrappers spell their argument/result
positions from the plan the same way, in the seq discipline
throughout; generic-binder formals keep the recorded binder
classification's spellings. A quantity-0 binder's witness formal
spells from its recorded slot classification (`Q0SlotPlan`); a
recorded absence (proof/unmapped domain) declares no formal. A
mapped record field's host carrier derives from its field plan
node (`recordFieldHostTypes`), recorded once and read by
admission, diagnostics, and the Value codec.
[`tests/test_surface_type_from_plan.nim`](../tests/test_surface_type_from_plan.nim),
[`tests/test_wrapper_spelling_from_plan.nim`](../tests/test_wrapper_spelling_from_plan.nim),
[`tests/test_q0_slot_spelling.nim`](../tests/test_q0_slot_spelling.nim),
and [`tests/test_record_field_host_types.nim`](../tests/test_record_field_host_types.nim)
pin the generated signatures.

The direct representation backend supports finite nested `Vec` types over
scalar `Int`, `Bool`, or opaque host elements, for example
`Vec[Vec[Vec[Float, k], n], m]` as `seq[seq[seq[float]]]` for runtime
dimensions. Entry checks validate each vector length recursively. Other
composite collection elements remain outside this representation fragment except
for a non-dependent two-field `Sig` pair with scalar or opaque fields as a
`Vec` element. That shape maps to `seq[(repr[A], repr[B])]`; generated entry
checks validate the outer vector length and revalidate `Nat` fields inside
each pair. Native `Bool` fields use Nim `bool`, so their host values are
canonical. With `runtimeType(Bool, int)`, public Nim wrappers expose `bool`
and adapt each field to the direct representation's integer encoding; the
exported direct-representation boundary validates every field as `0` or `1`.
[`tests/test_checked_vec_sigma.nim`](../tests/test_checked_vec_sigma.nim)
demonstrates the native-Bool case and Nat validation, while
[`tests/test_checked_vec_sigma_bool_int.nim`](../tests/test_checked_vec_sigma_bool_int.nim)
covers Bool/int adaptation and validation. A non-dependent Sigma may also
contain nested `Vec`s over scalar or opaque leaves; those nested lengths and
scalar guards are checked recursively, as covered by
[`tests/test_checked_nested_vec_sigma.nim`](../tests/test_checked_nested_vec_sigma.nim).
The same non-dependent scalar/opaque pair is supported as a `List` element,
represented as `seq[(repr[A], repr[B])]`; entry checks revalidate `Nat` fields.
[`tests/test_checked_list_sigma.nim`](../tests/test_checked_list_sigma.nim)
covers a `listElim` fold and host-mutation rejection. For `Bool -> int`, the
typed `seq` boundary converts Bool fields to the direct canonical integer
encoding and validates direct-representation payloads, as covered by
[`tests/test_checked_list_sigma_bool_int.nim`](../tests/test_checked_list_sigma_bool_int.nim).
This List adapter allocates and converts the collection when the public and
direct representations differ.
The same non-dependent scalar/opaque pair is supported as an `Option` element,
represented as `Option[(repr[A], repr[B])]`; its `Some` payload is checked at
typed and direct-representation boundaries. With `Bool -> int`, the typed
wrapper converts the `Some` payload while the direct representation keeps
canonical integer Bool values. Coverage is in
[`tests/test_option_sigma_composition.nim`](../tests/test_option_sigma_composition.nim)
and [`tests/test_option_sigma_bool_int.nim`](../tests/test_option_sigma_bool_int.nim).
A dependent Sigma whose second component mentions the first only in `Vec`
length indices the boundary can evaluate from it — Nat arithmetic over a
runtime `Nat` first component (`Sig(n: Nat, Vec[T, n])` as `(int, seq[T])`),
or over `Nat` leaves projected (`fst`/`snd`) from a Sigma first component
(`Sig(q: Sig(Nat, Bool), Vec[T, fst q])` as `((int, bool), seq[T])`, first
component validated recursively) — is supported: typed and direct
boundaries validate the Vec length against the projected leaf, composing
through `Vec`/`Option` elements, nested dependent Sigma, callbacks stored in
or taking the pair, and Bool-as-int element adaptation. Pair construction
compiles each component under its Sigma descriptor, so a literal first
component with a literal-length `cons` chain builds the descriptor's `seq`
second component (through `Option` and nested Sigma), a non-dependent
literal-length component keeps its `array`, and an existing Vec value of
the other shape fails closed by name instead of being coerced. The expected
descriptor propagates into saturated eliminator branch results
(`vecElim`/`listElim`/`optionElim`/`natElim`/`boolElim`/`eqElim`), so a
component produced by branches constructing literal-length `cons` chains
selects the descriptor shape at the construction site; scrutinees compile
without the descriptor, a varying-length fold accumulator into a fixed
array descriptor fails closed by name, and indexed-family/CExpr/indexed-Nat folds fail
closed by name where the descriptor contains a Vec shape they cannot
select.
[`tests/test_dependent_sigma_boundary.nim`](../tests/test_dependent_sigma_boundary.nim)
is the evidence. An eliminator fold length index over the bound
value (`natElim`/`optionElim`/`listElim`/`vecElim` over a denoted
container, `eqElim` base branch; motive not evaluated, so
dependent/defined motives admit) admits through the shared index
plan (evaluation at both boundaries), as do the same fold indices
in dependent callable codomains, dependent record fields, and
signature-side indexed-family indices, and descriptor
constructor indices computed by an eliminator fold over a
constructor argument (`EFam (natElim ... n)`,
`listElim`/`optionElim`/`vecElim` over a direct payload field,
`eqElim` base), evaluated at construction, validation,
eliminator matching, and the Value codec
([`tests/test_eliminator_computed_indices.nim`](../tests/test_eliminator_computed_indices.nim),
[`tests/test_eliminator_index_heads.nim`](../tests/test_eliminator_index_heads.nim),
[`tests/test_indexed_family_elim_indices.nim`](../tests/test_indexed_family_elim_indices.nim)).
Dependent Sigma whose length index requires a seq step mentioning
the tail value, a non-denoted scrutinee, or a stored-callback
application over the bound value remains
a named compile-time rejection, naming the admitted shapes, in
[`embedded_err_require_compiled_vec_dependent_sigma.nim`](../tests/fixtures/embedded_err_require_compiled_vec_dependent_sigma.nim),
as do bound values in other structural collection
elements outside the supported fragment. Bound values in
indexed-family indices admit (#867): the second component may carry
a family indexed by the bound Bool, by Nat arithmetic over a Nat
first component, or by fst/snd leaves, validated against the first
component at the boundary.
For `List[A]` with a `Univ` type parameter, direct codegen emits `A` as a Nim
generic type and the list as `seq[A]`. Generic `listElim` folds, append, and
map through a generic Nim callback use this path without an Eponym scalar
mapping for `A`; each operation and result must still fit the supported
representation fragment.
[`tests/test_codegen_generic_list.nim`](../tests/test_codegen_generic_list.nim)
checks length and append with `int` and tuple elements, plus callback map from
tuple elements to strings through both the typed wrapper and direct-
representation entry point. Generic List folds can also inline a checked
generic helper such as `genericIdentity[A]` or `genericListIdentity[A]` in the
cons case, through both the typed wrapper and direct-representation entry
point. The wrapper `genericListMapViaStdlib[A, B]` also calls the imported
standard-library `map A B f xs` with a Nim closure callback; both its typed
and direct-representation entries compile and run in the same fixture.
The generated producer/consumer suite also exercises an imported generic
`List.map` callback across eight selected depth-0–3 element shapes at typed and
direct boundaries. This specific imported generic helper is supported, but
does not establish general imported generic call-chain support. Structural elements are covered
when the enclosing checked definition
has a concrete Eponym element type: `structuralListMapViaHelper` specializes
those helpers for `List[Option[Sig(Nat, Bool)]]`, with nested Nat/Bool checks
at both runtime boundaries. The generic `genericListMapViaHelper[A]` is also
instantiated with `Option[Sig(Nat, Bool)]` through both its typed wrapper and
direct-representation entry point; malformed nested Nat and Bool payloads are
rejected at those boundaries. For a generic `A: Univ`, declare
`runtimeTypeWitness(EponymType, NimType)` to select a closed structural type
and host carrier explicitly; the existing recursive codec and scalar-domain
checks then apply at typed and direct-representation entry points. No mapping
is inferred from an ambiguous carrier such as `int`. Unmatched generic host
types retain the opaque pass-through behavior. The generic route is not
List-specific (#866): whenever the direct backend lowers the checked body
with the type parameters abstract -- transport, projection, pair
construction, container eliminators over abstract types, callback
application -- one Nim generic proc is emitted and Nim call sites
instantiate it (`tests/test_univ_generic_procs.nim`,
`examples/embedded/generic_procs.nim`). Unsupported helper bodies,
dependent function shapes, and other unsupported representation
combinations retain the established call-site specialization path for
checked callers and fail closed by name standalone. A type parameter
mentioned only in the body admits standalone with explicit
instantiation at the typed wrapper and direct entry
(`tests/test_generic_body_only_type_param.nim`). Equality elimination over a generic type parameter admits
standalone for a block-local or imported definition (the erased proof passes
the base value through at the abstract carrier, dependent motive results
included; `tests/test_generic_eqelim.nim`). An imported eqElim helper whose
erased body calls a generic helper with no standalone lowering keeps
call-site specialization without a doomed probe, preserving the
logistic_lbfgs macro VM budget. Checked call sites still specialize, preserving concrete
scalar validation; a phantom or erased-only type parameter is dropped
from the direct proc while the typed wrapper keeps the checked
interface. Generic structural witnesses support closed Eponym types for which the
selected runtime mappings already provide a recursive representation; they
do not add a codec for arbitrary host object layouts. Witnesses also
derive automatically for bounded Option/List/Sigma compositions of
registered leaves whose Nim carrier is unambiguous (shape size at most
4, at most 96 derived shapes), so structural instantiations such as
`Option[tuple[first: int, second: bool]]` over Nat and native-Bool
leaves validate without a declaration; ambiguous carriers such as
`int` shared by Nat and Bool-as-int derive nothing and still need the
explicit declaration (`tests/test_derived_structural_witness.nim`).
The embedded
`tests/test_checked_nested_vec_matvec.nim` example computes matrix-vector
products with checked vector folds; its only host bindings are scalar float
addition, multiplication, and the zero seed. The higher-rank fixture
`tests/test_checked_nested_vec_tensor.nim` checks recursive validation and
sums a three-dimensional tensor using nested checked folds. The matrix
fold's destination-passing lowering allocates the result element type, which
can differ from the input row type.

Emit standalone Nim generic procedures where the checked body supports them.
Keep call-site specialization as a fallback for generic shapes that cannot be
expressed safely as a Nim generic proc. The generated signature and call
lowering must use the same classification; a generic declaration must not be
silently treated as compile-time-only merely because the current compiler
inlines it.

For transparent data families, indices may be erased from the host layout
only when the direct representation retains enough information to validate
the family constructor and payload. An explicit opaque host mapping is a
trusted exception: it may erase indices because the host mapping and adapters
are the trust anchor, not because the generated representation validates
them. `RuntimeVariant` is a useful checked Value codec, but its string tag
and `Value` payloads are not a zero-cost representation. There are now two
distinct cases:

- **Opaque postulated family:** map the family to a Nim host type with
  `runtimeType`, then bind its checked operations with typed `bindPostulate`
  adapters. For this mapped opaque-postulate case, codegen emits direct host
  calls for indexed AST construction,
  including indices erased from nullary host adapters. The checker sees only
  the postulated signatures: the mapping and adapters are trusted, and this
  route does not establish constructor disjointness or reduce transparent
  family eliminators. See `tests/test_indexed_host_ast.nim` for an end-to-end
  example.
- **Transparent Eponym `data` family:** `runtimeIndexedNat(F)` now supports
  one parameter-free `F : Nat -> Univ` family with exactly two constructors,
  `at(n: Nat): F[n]`, `atVec(n: Nat, xs: Vec Float n): F[n]`, or
  `atData(n: Nat, xs: VectorData[n]): F[n]`, and nullary `base(): F[zero]`,
  preserving and checking constructor tag and index through direct
  constructor/eliminator lowering, codecs, and typed wrapper boundaries. The
  Vec payload form requires `runtimeVector(Vec)` and
  `runtimeType(Float, float64)`; VectorData requires
  `runtimeType(VectorData, FVec)` with `FVec = seq[float64]` compatible. Both
  check payload length against the index; Vec decoding also validates tail
  indices. Its saturated eliminator requires a two-binder motive with an
  atomic index-independent mapped result and a syntactic method lambda for the
  dynamic case. Other payloads, recursive fields, and indexed results remain
  unsupported. The logistic `VExpr[n]` has typed payload codecs and a direct
  recursive eliminator subset below. `RuntimeVariant`
  continues to provide the checked Value boundary, but not
  direct repr codegen.
- **Declaration-derived indexed constructors:** `runtimeIndexedFamily(F)` is
  the first generic representation slice. It accepts a parameter-free
  `F : Nat -> Univ` declaration with nullary constructors at literal indices,
  constructors with Nat arguments and scalar/opaque or `Vec A n` payload
  fields, and recursive fields. Constructor tags
  follow checked declaration order. Payloads use a structural nested
  sum-of-products `RuntimeEither` layout; recursive children use a fixed-size
  array on the common typed node, so independently compiled producer and
  consumer blocks derive the same Nim type without `Value` payloads. Generated
  constructors reject mismatched Vec lengths and recursive child indices.
  Index-changing constructors can express result, recursive-child, Vec, and
  Mat indices as direct constructor Nat arguments or non-negative literals;
  child indices and Mat row/column dimensions are stored and checked from the
  same descriptor.
  Descriptor-driven wrapper validation checks expected and fixed indices,
  tag/layout agreement, exact child arity, child family/index, and Vec lengths
  recursively, including after host mutation. Explicit Value encode/decode
  boundaries use the same recursive validator; Value is only the transient
  boundary representation, while typed nodes retain their structural payload
  layout and fixed-size child array.
  Unsupported result-index or payload shapes fail during macro expansion with
  the constructor identified in the diagnostic. Suc/add/mul over constructor
  Nat arguments and non-negative literals is supported in result,
  recursive-child, Vec, and Mat indices (#867, checked host arithmetic, the
  Vec length-index language). Bool-indexed families admit literal and
  direct-Bool-argument result/recursive-child indices as the canonical
  0/1 carrier, with payload-carrying literal-index constructors and
  wrong/noncanonical index rejection at typed and direct boundaries;
  other computed index forms and mutual-family edges remain
  unsupported and fail closed by name. Covered by
  [`test_indexed_family_arithmetic_indices.nim`](../tests/test_indexed_family_arithmetic_indices.nim),
  including a dependent Vec-valued motive, and
  [`test_indexed_family_bool_indices.nim`](../tests/test_indexed_family_bool_indices.nim).
  Uniform Univ parameters before the index admit (#867): the
  layout template carries one placeholder per parameter,
  substituted with each instantiation argument's carrier at use
  sites, each payload's scalar domain validates against its own
  parameter's instantiation, and
  construction/eliminator/containers/dependent
  Sigma/callbacks/generic definitions/Value codec compose;
  non-uniform parameters fail closed by name. Covered by
  [`test_indexed_family_parameterized.nim`](../tests/test_indexed_family_parameterized.nim)
  and [`test_indexed_family_multi_parameterized.nim`](../tests/test_indexed_family_multi_parameterized.nim).
  A parameterized unindexed family (`PTree : Univ -> Univ`) admits
  the same way, storing the fixed index 0 with payload validation
  against the instantiation, and mutual-group members may share
  one uniform Univ parameter telescope; covered by
  [`test_indexed_family_parameterized_unindexed.nim`](../tests/test_indexed_family_parameterized_unindexed.nim).
  Group members may mix indexed and unindexed shapes, and an
  external family payload -- parameterized unindexed concretely
  instantiated included -- validates recursively at typed, direct,
  container, and codec boundaries; covered by
  [`test_indexed_family_unindexed_group_payload.nim`](../tests/test_indexed_family_unindexed_group_payload.nim).
  A grouped cross-family child index may be conditional on a Bool
  constructor argument, and the declaration emits a spellable
  `<Family>RuntimeNode` carrier alias (generic over parameters)
  for host record fields; covered by
  [`test_indexed_family_conditional_group_carrier.nim`](../tests/test_indexed_family_conditional_group_carrier.nim).
  Containers of an indexed family admit in element positions (#867):
  Option/List/Vec elements, Sigma components, record fields, nested
  containers, and callback argument/result positions, with per-element
  stored-index validation at typed and direct boundaries and through
  the Value codec, dependent Sigma/record indices included; the
  direct entry now also validates a bare value's index. Covered by
  [`test_indexed_family_containers.nim`](../tests/test_indexed_family_containers.nim).
  For mapped `Nat`/`Bool` payloads, the same generated boundary walk validates
  scalar values nested through supported `Vec`, `List`, and `Option` containers
  (#734); host-mutation coverage is in
  [`test_runtime_scalar_boundary_group.nim`](../tests/test_runtime_scalar_boundary_group.nim)
  and [`test_runtime_nested_list_scalar.nim`](../tests/test_runtime_nested_list_scalar.nim),
  using [`runtime_nested_list_scalar.ep`](../tests/fixtures/runtime_nested_list_scalar.ep).
  Dependent record fields are planned in declared order and validated
  against earlier fields under the dependent-Sigma Vec-length rule
  (#865), covered by
  [`test_dependent_record_fields.nim`](../tests/test_dependent_record_fields.nim).
  Structurally mapped record/Sigma fields compose with those checks (#735),
  covered by [`test_runtime_nested_record_scalar.nim`](../tests/test_runtime_nested_record_scalar.nim)
  and [`runtime_nested_record_scalar.ep`](../tests/fixtures/runtime_nested_record_scalar.ep).
  Recursive mapped records fail closed; custom codecs remain trusted. The
  generic descriptor path supports unindexed families and cross-family indexed payload fields,
  as well as descriptor-driven folds for the accepted method shapes. Recursive
  induction hypotheses whose child index is a constructor Nat binder or
  a literal zero/Bool child index are supported.
- **Mutually recursive indexed-family groups:**
  `runtimeIndexedFamilyGroup(F, G, ...)` derives one canonical structural
  payload layout for families whose members may mix Nat-indexed,
  Bool-indexed, and unindexed shapes and share one uniform Univ
  parameter telescope (#867), listed from the same
  checked source. Each shared node stores its family tag and constructor tag;
  recursive children store descriptor-derived target-family tags and indices.
  Separate producer and consumer blocks derive the same Nim type. Generated
  constructors and typed wrapper/Value boundaries validate family identity,
  tag/layout agreement, child family, and child index, including after host
  mutation. Direct generated mutual folds support bounded
  groups with a common mapped result carrier
  (index-dependent per member, validated per node) and matching
  constructor methods. Nested container occurrences
  (`Option`/`List`/`Vec`/`Sigma` layers over a member at
  arbitrary depth, dependent Sigma included; a Sigma other
  component below the outermost layer must be Nat or Bool)
  admit for groups and single families: leaves store
  type-erased in the layout (deeper layers boxed) and every
  boundary walk validates each leaf's family and index; the
  induction hypothesis packages each layer's element with
  its hypothesis recursively. Indirect or
  constructor-index group occurrences remain rejected. Direct `Nat` and `Bool` payload fields mapped to `int` are
  also checked at the external boundary after host mutation (`Nat >= 0`,
  Bool is `0` or `1`) during that same traversal. Nested container and
  structurally mapped record scalar contents are also checked (#732, #734,
  #735); opaque/custom codec semantics remain trusted.
- **Declaration-derived indexed-family fixtures:** the distinct constructor,
  index-changing, and cross-family paths are exercised by
  [`test_runtime_indexed_nat_matvec.nim`](../tests/test_runtime_indexed_nat_matvec.nim),
  [`test_runtime_indexed_vector_data.nim`](../tests/test_runtime_indexed_vector_data.nim),
  [`test_runtime_indexed_family_generic.nim`](../tests/test_runtime_indexed_family_generic.nim),
  and [`test_runtime_mutual_family_group.nim`](../tests/test_runtime_mutual_family_group.nim).
- **Typed recursive subset:** `runtimeIndexedNatRecursive(F)` accepts three
  same-index constructors, optionally followed by an index-changing
  matrix-vector constructor: a nullary `F[n]`, `F[n]` with one `Vec Float n`
  or `VectorData[n]` payload, and `F[n]` with two recursive `F[n]` children.
  The Vec form uses `runtimeVector(Vec)` and `runtimeType(Float,float64)`;
  the opaque VectorData form uses `runtimeType(VectorData,FVec)`.
  Optional `vMatVec(m,n,Mat[m,n],F[n]):F[m]` requires a Mat mapping
  compatible with `seq[seq[float64]]`; codecs check rows=m and every row
  length=n. The opaque `runtimeType(Mat,FMat)` mapping alone does not establish
  shape. Direct representation-backend eliminator lowering supports only the
  exact three-constructor same-index family, or that family with its optional
  final `vMatVec` constructor. The two-binder motive must return an
  index-independent mapped atomic type, `VectorData[index]`, or `Vec A index`;
  every constructor needs its matching syntactic method. Dependent vector
  results are checked against the expected length at each fold node. For
  `vMatVec`, the recursive child is folded at the stored input index, while
  node validation checks the output index, input index, and matrix dimensions
  before dispatch. Other constructors, indexed results, and method shapes
  remain unsupported. The typed boundary fully validates the host tree; the
  generated recursive fold then checks each node shallowly as it visits it,
  rather than rescanning every descendant at every fold step.
- **Generic unindexed and cross-family families:** `runtimeIndexedFamily(F)`
  supports unindexed `F : Univ` families as well as indexed families. An
  unindexed family may contain an indexed payload from another mapped family;
  for example, unindexed `CExpr` can contain `VExpr[n]`. Their host layouts
  remain distinct and descriptor-derived. Boundary validation checks the
  node's stored result index against the constructor's declared result-index
  expression, and checks each child's stored expected index against the
  descriptor-derived child index before recursively validating it. The
  descriptor-driven fold is constructor-name-agnostic and reconstructs method
  arguments and recursive hypotheses from declaration metadata. Indexed
  folds accept index-independent result types or dependent
  `VectorData[index]` and `Vec A index` results, whose lengths are checked at
  each recursive fold node. Other index-dependent motives fail with a named
  compile-time diagnostic.
- **Unindexed expression family:** `runtimeIndexedFamily(CExpr)` accepts
  `vLogSum(n:Nat, VExpr[n]):CExpr`, optionally one recursive binary
  `cAdd(CExpr,CExpr):CExpr`, optionally one scalar `cConst(Float):CExpr`,
  and optionally one mixed `cScale(Float,CExpr):CExpr` node,
  and requires the typed recursive VExpr mapping.
  Its tagged host node supports direct construction, checked Value conversion,
  and a saturated direct fold with an index-independent mapped atomic result.
  The vLogSum method may call the VExpr eliminator; cAdd receives each child
  and its induction hypothesis; cConst receives its Float value; cScale
  receives its Float factor, child, and folded child value. Other CExpr
  constructors and proof families remain unsupported. Recursive IH lowering
  accepts child-index expressions that refer directly to a
  constructor Nat binder or a literal zero/Bool child index. The numeric kernels
  used by the focused logistic evaluation and its small LBFGS exercise are
  explicit trusted host bindings, not verified Nim implementations. The
  gradient and optimizer stay in Nim.

## Boundary costs and trust

On an identity boundary, a value already represented as its declared Nim
type should pass directly to the generated code. A codec must not encode a
value into `Value` and decode it again when the generated proc accepts the
same Nim type. When Eponym cannot express a host-side invariant in Nim's type
system, retain a runtime validator and identify it in the boundary report.
This distinction is especially important for dependent indices: avoiding
redundant conversion is safe; dropping a necessary index check is not.

Inbound host values have a distinct trust story from generated output. Nim's
static type checks the declared host type, while Eponym's runtime codec may
still need to validate constructor identity, payload types, or dynamic
indices. Codec derivation can remove duplicated hand-written conversion
logic, but it does not turn an arbitrary host implementation into a proof.

## Implementation sequence

1. **Generic procedures — probe-decided (#866):** the repr backend emits
   one reusable Nim generic proc for every `Univ`-polymorphic body it can
   lower with the type parameters abstract, generic callback application,
   and selected pure-length `Vec` binders; Nim call sites instantiate it.
   The typed wrapper and generated proc must agree on their host
   representation; pure-length vectors use the array boundary when the
   reusable proc preserves it. Call-site specialization remains the fallback
   for bodies outside this fragment (checked callers; standalone definitions
   fail closed by name). This does not establish parity for every
   checked generic definition.
2. **Indexed data — useful end-to-end slice present:** the generic descriptor
   mapping provides typed recursive `VExpr` values and an unindexed `CExpr`
   value with a cross-family `VExpr[n]` payload. Both can construct, cross
   checked boundaries, and evaluate the logistic AST used by the runtime
   example. `CExpr` supports the `vLogSum` and `cConst` leaves, recursive
   binary `cAdd`, and mixed scalar/recursive `cScale` nodes. Other constructor
   shapes remain unsupported. The checked `evalResidual` and
   `checkedLogisticLoss` definitions compile over this AST and provide the
   objective path used by the runtime example (see
   [`logistic_lbfgs.nim`](../examples/embedded/logistic_lbfgs.nim) and
   [`embedded_err_574_logistic_checked_ast.nim`](../tests/fixtures/embedded_err_574_logistic_checked_ast.nim)).
   `test_logistic_lbfgs.nim` compares the checked AST objective with the host
   objective on the example's 500×50 data. Variable lookup, matrix-vector
   multiplication, same-index vector subtraction, scalar softplus/addition,
   loss, and gradient remain explicit trusted Nim bindings; the AST traversal
   and softplus accumulation are checked. The vector subtraction uses one
   length-checked host loop because the generic `vzipWith` implementation
   performs nested eliminations and repeats work on this same-index application
   path. L-BFGS and line search also remain Nim implementations. This
   demonstrates an application-sized checked-expression path while making its
   host trust points explicit. Further CExpr extensions should be driven by a
   concrete checked program shape; broader runtime-family parity remains open.
3. **Boundary parity:** enumerate supported type and term shapes in the
   codegen report and fixtures. For every runtime-reachable checked
   definition, strict compilation must either emit the direct backend or
   fail with a named, intentional unsupported case; it must not silently
   drop the definition or route through the interpreter.
4. **Avoid redundant conversions:** use the same representation mapping for
   generated proc signatures and typed wrappers. Preserve checks only for
   invariants not carried by the host type or already proven statically.

Standalone Nim generic procs are emitted when the direct representation
backend can lower the checked body under its declared type parameters. This
includes pure Vec length binders when the direct proc and typed wrapper both
preserve the `array[n, T]` boundary; the static length is inferred from the
array type, with no sequence/array conversion. Identity projections and
generic callback application such as `f x` are also supported; callbacks
cross as Nim closures when their argument and result types have direct
representations. A dependent callback of shape
`Pi(n: Nat, Pi(xs: Vec[A,n], Vec[B,n]))` crosses as a flattened
`proc(n: int, xs: seq[T]): seq[U] {.closure.}` when `A` and `B` each have a
direct scalar representation (`Int` or an explicit opaque mapping such as
`Float`). The input and output element representations may differ. Each
generated direct-repr procedure checks the callback's Nat and both Vec
lengths on every invocation. The same invocation-adapter mechanism now
covers Vec mentions in general callback domain/result positions (literal
lengths, preceding runtime length binders, earlier callback domains),
composing through containers of callbacks and Bool-as-int element
adaptation; callbacks stay `seq`-based, so a first-order array Vec value
flowing into a callback position remains fail-closed rather than coerced
(an adapter copy would be an O(n) conversion, forbidden at every
boundary; the diagnostic names the rule and the runtime-length
alternative). `tests/test_vec_callback_signature.nim` and
`tests/test_array_seq_callback_mismatch.sh` are the evidence. Whether a
position needs that invocation adapter is one shared predicate over
the representation plan's recorded validation capability, consulted
by the direct entry and recorded by the typed adapter plan. The
typed adapter plan's recursive decisions (identity collapse, Bool
conversion, container rebuild, callback wrapping) derive from the
plan nodes; the surface spelling contributes only carrier-shape
validation (a symbolic array's surface length must agree with the
recorded binder name) and output element spellings; the
Vec length denotation is the plan's recorded `indexPlan` against the
recorded binder environment -- conditional indices record their Bool
condition template and defined-function indices their callee
definition -- with surface classification only as the
out-of-template fallback
(`tests/test_adapter_plan_from_plan.nim`).
These checks enforce only the runtime shape;
Nim callback semantics and purity remain trusted. Definitions explicitly
requested with `runtimeValue(name)` keep their typed wrapper on the existing
Value-backed, sequence-based path.
In a signature, a runtime function binder with a fully applied, explicit
Nat-only telescope may compute the length of a later `Vec`, such as
`xs: Vec[Bool, sizeOf n]` for `sizeOf: Nat -> Nat`, or
`xs: Vec[Bool, combine n m]` for `combine: Nat -> Nat -> Nat`. The recorded
index plan retains the callable binder and resolves it through the same
shadow-aware binder overrides as other index leaves; typed and direct
boundaries validate the resulting Vec length, and reject callback results
that are not Nats. Callable results other than Nat and unsupported argument
shapes remain unsupported. `tests/test_vec_callback_index_plan.nim` covers
direct and typed calls, curried callbacks, nested `suc` arguments, wrong
lengths, and negative callback results.
Other generic definitions keep call-site specialization when their body
cannot be lowered parametrically. The declaration-derived
`runtimeIndexedFamily` path supports a bounded fragment that includes
index-changing constructors, cross-family indexed payloads, and supported
descriptor-driven folds. Suc/add/mul/natMin and `boolElim` conditional
indices over constructor Nat/Bool arguments and
non-negative literals are supported in result, recursive-child, Vec, and Mat
indices, as are `not b` Bool indices (#867;
`tests/test_indexed_family_computed_indices.nim`). Defined
function indices (`DFam (dbl n)`) admit in the same positions,
evaluated through the callee's compiled representation proc seeded
from the descriptor (#867;
`tests/test_indexed_family_defined_indices.nim`), including
Bool-argument/result callees (`BFlag (negB b)`, `NFam (toNat b)`)
with canonical enforcement over the 0/1 carrier under either Bool
mapping (`tests/test_indexed_family_bool_defined_indices.nim`,
`tests/test_indexed_family_bool_defined_int_indices.nim`). General dependent
motives admit for a single family: Sigma, container, family-valued,
callback, and computed-index motive results fold with per-node
validation against the expected index (#867;
`tests/test_indexed_family_dependent_motives.nim`). Direct mutually recursive group nodes and boundary codecs use
`runtimeIndexedFamilyGroup(F, G, ...)`. Generated mutual folds support
groups (mixed index kinds, mixed indexed/unindexed members, and
parameterized groups included) whose motives share one mapped result
representation; each member's motive may mention its own index,
validated per node against the expected index (#867;
`tests/test_indexed_family_mutual_dependent_motives.nim`).
Constructor methods must match the checked eliminator rules.
Scrutinee-value motives and differing result representations fail
closed. Broader checker/backend parity and final #581 acceptance remain open.

The embedded regression `tests/test_codegen_generic_apply.nim` checks this
capability separately from the public wrapper: it asserts the generated
`eponymCompiledRepr_genericApply[A]` exists and calls that generic proc
directly.

Returned Pi-valued functions are another supported slice: when the function
domains and final result agree with the flattened representation signature,
the direct proc eta-applies the returned function to the remaining arguments
and the typed wrapper returns a closure over the arguments supplied at the
outer Nim call. This closes #603's ordinary runtime-domain case; erased
quantity-0 domains, dependent live-index domains, and representation mismatches
remain compile-time errors.
