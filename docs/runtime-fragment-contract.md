# Runtime fragment contract

This contract defines the current target and evidence boundary for checked
Eponym definitions that run as generated Nim. The executable status inventory
is [`runtime-capabilities.json`](runtime-capabilities.json); its fixtures are
also run by `tools/ci-local.sh`. It is a bounded runtime fragment, not a claim
that every well-typed term or ordinary Nim expression has direct codegen.

## Four separate questions

For any checked type and operation, report these independently:

1. **Representation:** what Nim/internal layout carries the value? A layout
   does not establish what an `int`, tuple, or sequence means in Eponym.
2. **Boundary:** how do typed wrappers and exported direct-representation
   entries convert and validate host values? Public Nim values are untrusted
   at each call. Mutable values can change after a prior successful check.
3. **Operation:** which constructors, eliminators, motives, callbacks, and
   result shapes have generated code? Having a layout alone does not make an
   operation compilable.
4. **Generic/import and trust:** does a checked helper preserve the same
   descriptor across type substitution and imports, and which host mappings,
   codecs, or callback bodies remain trusted?

Strict compilation (the default for every `eponymBlock`; `requireCompiled()`
is a redundant compatibility marker) requires a generated
direct-representation path for the checked runtime closure. A type may still be checkable without that path.
Interpreter/Value fallback is an explicitly different non-strict backend;
`compileTimeOnly` is for checked definitions with no runtime role, not a way to
classify ordinary executable functions as proof-only.

## Runtime closure rules

`Runtime(T)` means that an explicit Eponym-to-Nim mapping and the obligations
needed by a specific generated path are available. It never means “infer the
Eponym meaning from the Nim carrier.” For example, Nim `int` could represent
Eponym `Int`, `Nat`, or `Bool` under an explicit integer mapping; `seq[T]`
could represent `List[T]` or a runtime-indexed `Vec[T,n]`.

The intended recursive laws are:

- `Runtime(A) => Layout(List[A]) = seq[Layout(A)]` and
  `Runtime(A) => Layout(Option[A]) = Option[Layout(A)]`, provided the
  requested operation has a generated implementation for that child plan.
- `Runtime(A) => Layout(Vec[A,n])` only when the index has a supported static
  or runtime representation and its length obligation can be checked.
- `Runtime(A) and Runtime(B) => Layout(Sigma(A,B))` for a nondependent
  product. A dependent field adds an index/validation obligation: it is
  supported when the dependence is only in `Vec` length indices the
  boundary plan can evaluate from the first component's host value: Nat
  arithmetic over a runtime `Nat` first component, or over `Nat` leaves
  projected (`fst`/`snd`) from a Sigma first component.
- `Runtime(R) => Layout(R)` for a derived finite named product, when each
  declared field has a supported child plan. That same plan composes through
  `List`, `Option`, and `Vec`; generated boundaries recursively validate
  scalar fields. This does not infer arbitrary Nim object layouts or enable
  recursive named records.
- `Runtime(A) and Runtime(B) => Layout(Pi(A,B))` only for a supported
  invocation adapter. Current closure support is bounded; it does not make
  arbitrary dependent callbacks representable.

These are contracts to make compositional, not a statement that every current
backend path already satisfies the laws. `runtime-capabilities.json` records
the implemented fragment and its evidence separately from gaps.

### Generated closure evidence (Gate 2 / R6)

`tools/test_runtime_closure_generator.py` uses a frozen independent grammar of
Nat and Bool leaves, List, Option, and nondependent Sigma. With seed
`58120261214`, it selects a deterministic set of expressions up to depth
three, generates one strict identity procedure per expression, and calls both
the typed wrapper and public direct entry. It also instantiates a generic
`List[A]` identity at five representative nested and product shapes. Generated
operations include typed and direct library `length`, `append`, and
identity-callback `map` across all eight selected List child shapes. The
generated length fixtures also reject invalid nested Nat and direct Bool
payloads. Map rejects invalid nested Nat and Bool callback results. Generic
`List[A]` append is checked at five representative
nested and product instantiations. The fixed `List[Option[Nat]]`
callback-driven map, captured callbacks, and callback-result validation remain
covered. Separate generated fixtures map every selected depth-0–3 `List[A]`
input shape (eight shapes) to `List[Option[Nat]]` through typed and direct
callbacks, rejecting an invalid nested Nat callback result for each shape.
Strict compilation rejects evaluator fallback for the generated roots. The checks include negative Nat,
noncanonical direct Bool, and mutation of List inputs after an earlier
successful call. A shape-by-operation/context cross-product then crosses
eight specimen shapes (Nat, Bool, `List[Nat]`, `Option[Bool]`,
`Sig(Nat, Bool)`, `List[Option[Nat]]`, `Option[List[Bool]]`,
`Sig(List[Nat], Option[Bool])`) with six operation classes (identity,
construction, projection, fold, callback, helper chain) in four contexts
(plain, nested container `List[Option[S]]`, Sigma, record field), at both
boundaries, with invalid-leaf rejection in every context. Imported helper
chains compose the library helpers across producer/consumer modules:
List `length`/`append`/`map`, Option elimination inside List map, a generic
append-after-map chain, and Vec `vappend`/`vmap`/fold/Option chains.
The imported generic `List.map` producer is also instantiated through typed
and direct consumer boundaries for the eight selected depth-0–3 element
shapes, including valid and invalid `Option[Nat]` callback results. The
producer declares an explicit `runtimeTypeWitness(Option[Nat], Option[int])`,
which lets both imported typed and direct boundaries reject `some(-1)`.
Imported generic map composition is exercised at two, three, four, and eight
callback stages. The eight-stage path composes two imported four-stage helpers,
covering transitive helper calls and a longer generic callback telescope; the
four-stage path is also checked as a heterogeneous `int -> string -> int ->
string -> int` chain, and homogeneous callbacks run over 4,096 Nat values.
These finite depths are regression evidence, not a proof for unbounded imported
chain depth.

Gate 2 coverage matrix (seed `58120261214`, deterministic, bounded):

| Grammar / shapes | Operations | Boundaries | Negative evidence |
|---|---|---|---|
| Nat/Bool leaves, List/Option/nondependent Sigma, depth 0-3 sampled | identity transport; List length/append/map (identity and `Option[Nat]` result) across eight selected List child shapes | typed + direct | negative Nat, noncanonical direct Bool, invalid callback results, mutation after success |
| Generic `List[A]` at five nested/product instantiations; imported generic map producer/consumer modules | identity, append, callback map | typed + direct, separate modules | invalid nested payload, mutation revalidation |
| Cross-product: eight specimen shapes (leaves, List, Option, Sigma, nested/product) | identity, construction, projection, fold, callback, helper chain × plain / nested-container / Sigma / record-field contexts | typed + direct | invalid Nat/Bool leaf rejected in every context and as callback result |
| Imported helper chains (List/Option and Vec producer/consumer module pairs) | `length (append (map f xs) xs)`, Option-elim in List map, generic append-after-map, `vappend (vmap f xs) xs`, Bool vmap∘vmap, vec fold after vmap, Vec[Option] projection | typed + direct, separate modules, producer exports chained in consumer | invalid payload, wrong Vec length, noncanonical Bool |
| Imported generic callback chain | heterogeneous `Nat -> string -> Nat -> Nat` and `int -> string -> int -> string -> int`; two-, three-, four-, and eight-stage chains through exported generic helpers; homogeneous chains over 4,096 Nat values; generic List map returning `Option[Nat]` over eight selected input shapes | typed + direct consumer calls into producer module | valid outputs; invalid `Option[Nat]` callback result rejected with an explicit producer-side runtime witness |
| Runtime-length Vec, static Vec, dependent Sigma, dependent record, dependent callable result | construction/projection, Sigma swap, Option elimination, accumulator-changing vecElim fold, helper-calling-helper, checked closure return | typed + direct | wrong Vec/record/Sigma length, noncanonical static Bool, wrong-length callback result, invalid closure argument, mutation revalidation |
| Indexed family with container (`Option[Fam[n]]`) and higher-order (`Nat -> Fam[n]`) occurrences, eliminator-computed index | construction, transport | typed (wrong index) + direct (node validation; static index binder dropped) | wrong index, wrong container-element index, wrong eliminator-index |
| Strict artifact | generated main-module C inspected | -- | no evaluator/Value-backend symbols (`evalWithBindings`, `evalWhnf`, Value type, `runtimeValue`); macro-time checker units excluded |
| Known rejected form | array Vec into seq callback | compile-fail fixture | diagnostic names the no-O(n)-conversion rule and the `[runtime path: ...]` plan path |

Expected support comes from this published grammar, not the production
admission function; failures print seed/type/operation/boundary. With the
cross-product and imported helper chains in place, the Gate 2 exit
criterion is met for the declared grammar: the frozen suite passes without
per-generated-type production exceptions, and the known rejected form has
a specific diagnostic outside the promised subfragment. Remaining outside
Gate 2: List-of-dependent-callback in one block (qualified imports, #898,
a separate usability issue), and dependent/indexed families beyond the
generated specimen, which keep their explicitly specified suites.

The generated record plan is shared with the runtime representation backend:
field order and checked child types come from `runtimeDerive`, and collection
admission reuses the recursive child rules. See
[`test_runtime_record_collections.nim`](../tests/test_runtime_record_collections.nim)
for direct `List`, nested `List[Option]`, and `Vec` boundaries, including
rejection of negative Nat fields.

## Representation identity (R1, in progress)

The initial R1 implementation keeps the checked Eponym `Term` on each
`ReprType`, including recursively constructed child representations. This
preserves distinctions such as `Int`, `Nat`, and `Bool` even when a selected
Nim mapping gives them the same `int` layout. `sameReprType` continues to mean
host-layout compatibility; it must not be used as a claim that the checked
types are identical. Each descriptor also records its nominal identity
(head name and refId, `Sig`/`Pi` structural) and, when rooted in a
signature plan, its source path (`arg0`, `result.sigma1.elem`,
`arg0.cod`); refinement copies descriptors, so both survive
cons/some/Sigma/callback descent, and diagnostics can name the plan
position (the array/seq crossing error does).

Each descriptor also records queryable trust, capability, and conversion
facts: a trust class (`checked`, `opaque-host`, `postulate-bound`, or
`codec`), the admitted operations (`transport`, `inspect`, `validate`,
`validate-shape`, `invoke`), and the boundary conversion (`identity`,
`validating`, or `adapting`). Composite positions aggregate their children:
trust and conversion take the strongest contained value, and capabilities
union. Thus `List[Bool]` under a Bool-as-int mapping is
`checked`/`validating` and a callback over validating scalars is
`adapting`/`invoke`. The boundary
preview prints these plan facts per signature position. Codec-mapped
positions enter the direct plan as their declared host carrier
(transport only; checked code does not inspect the carrier, and family
constructors/eliminators stay outside the fragment), so the `codec`
class is reachable through admission: a codec leaf is
`codec`/`adapting` with no validation capability, a callback over
codec leaves alone crosses unadapted, and one also mentioning a
validating scalar wraps for that scalar. The encoder/decoder pair
remains the trusted correspondence at the Value boundary.
`test_codec_plan_position.nim` pins data, callback, container, Vec,
and Sigma positions.

Shape validation is recorded separately from scalar/index validation. A
runtime-length `Vec` contributes `validate-shape`; containers, Sigma values,
records, and ordinary callbacks propagate that capability from their
children. The recognized dependent-Vec callback instead owns its invocation
adapter, so its child Vecs do not become direct-entry shape checks. Compiled
boundary consumers query this recorded capability rather than repeatedly
walking the recursive descriptor. Hand-built internal descriptors without a
classified plan retain a bounded compatibility walk.
`test_runtime_plan_identity.nim` pins propagation through a runtime Vec and
dependent Sigma result.

Generic binder classification is likewise recorded once per block: a
`BinderClassification` per (definition, mapping/record environment,
flags) is computed on first use and read by the typed, dynamic,
runtimeValue, and direct-boundary sites, with the flags that produced
it recorded as fields of the record. Flag variants remain distinct
classifications where admission genuinely differs per surface (the
dynamic wrapper admits value binders the typed wrapper rejects).

Type mapping is unifying onto the same plan: when the direct plan
aligns with the source telescope, the typed, dynamic, and
runtimeValue wrappers' surface
spellings for data and arrow/Pi callback positions are derived from
the plan nodes
(`nimSurfaceType` -- Bool `bool` vs direct `int`, literal-length
`Vec` as `array[n, T]` at the first-order boundary and `seq[T]`
inside containers, callback signatures, and the Value-facing
spelling, Sigma as the
host tuple, codec/opaque/indexed carriers as their declared host
type, callbacks as `{.closure.}` proc types over the flattened
telescope with the Pi binder names the plan records and
`runtimeCallbackArg<i>` for anonymous binders) instead of
re-deciding layout by walking the surface AST.
For aligned compiled typed, dynamic, and typed `RuntimeValue` wrappers, this
plan spelling is also the admission decision: if the plan cannot spell the
position, the wrapper is rejected even if the legacy surface walk could
produce a carrier. The surface walk remains for Value-only wrappers with no
aligned plan and Nim-written proc types
whose pragmas and parameter grouping are surface facts -- spelling
`{.cdecl.}` from the plan would silently change the calling convention.
Their generated Value conversions still require the existing
codec/conversion support; this slice does not unify conversion emission or
Value-only admission. Other runtime-type consumers retain bounded surface-walk compatibility paths, so
this does not yet make every wrapper consumer plan-authoritative.
Typed first-order wrapper arrays use the source binder
name recorded on the plan node when the wrapper declares it static,
and the adapter rebuild's output array length is that same recorded
name; the surface length is carrier validation only. An ordinary
runtime binder that only appears in Vec length positions compiled as
a static parameter, so the plan cannot spell it in the wrapper and
the boundary rejects by name. Dynamic and runtimeValue
wrappers take the seq discipline throughout (the Value-facing
carrier, never the first-order array); their generic-binder
formals keep the recorded binder classification's spellings, since
the plan has no position for a generic binder.
A quantity-0 binder has no runtime plan position, but its
witness-formal decision is recorded in the slot classification
(`Q0SlotPlan`, classified from the checked domain at signature-plan
construction and threaded through the boundary plan): the typed,
dynamic, and runtimeValue wrappers spell the witness formal from
that record, and a recorded absence (a proof or other domain
outside the fragment) declares no formal, crossing erased with a
unit witness. `test_q0_slot_spelling.nim` pins those signatures. A mapped
record field's host carrier likewise derives from its field
plan node, recorded once at block expansion
(`recordFieldHostTypes`): Bool-as-int fields carry `int`,
dependent Vec fields their seq carrier, and indexed-family
fields the node layout the `<Family>RuntimeNode` alias names.
Admission, diagnostics, and the Value codec read that record;
only a record with no structural plan walks field surface
types. `test_record_field_host_types.nim` pins the host
object/tuple signatures and codec rejection.
`test_surface_type_from_plan.nim` pins the typed wrapper's
generated signatures across the data and callback shapes, and
`test_wrapper_spelling_from_plan.nim` the dynamic/runtimeValue
ones. The typed wrapper's recursive adapter decisions derive from
the same plan nodes: identity collapse, Bool-as-int conversion,
container rebuild, and callback wrapping are read off the
descriptor's kind, nominal identity, children, and recorded binder
names instead of re-decided by walking the checked type's surface
AST and the generated spelling in parallel. The surface spelling is
consulted only for carrier-shape validation where the walk spelled
the position (a symbolic array's surface length must agree with the
plan's recorded binder name) and output element spelling. The Vec length denotation is the plan's recorded
`indexPlan`, classified from the checked index term against the
recorded binder environment (Sigma/Pi binder names and markers
recorded on the plan; conditional indices record their Bool
condition template and defined-function indices their callee
definition); only indices outside the template language fall back
to classifying the surface Vec syntax. A callable with no component conversion
crosses the typed wrapper unwrapped even when it carries a
validation obligation: the direct entry's invocation adapter is the
one authority for that obligation, delegated to exactly as an
identity-layout data position delegates its checks.
`test_adapter_plan_from_plan.nim` pins the behavior.

This is still not the completed authoritative runtime plan. The shared
object does not yet combine public and internal carriers, evaluated
index environments, and boundary obligations, and all runtime-type
consumers do not yet consume one plan for carrier selection and
diagnostics. Remaining R1 work includes migrating the other bounded
compatibility paths and consolidating path-specific diagnostics. Direct
typed-wrapper admission, array/sequence mismatch, and
signature-classification errors include a
`[runtime path: ...]` suffix derived from the representation plan (or the
compiler operation context for internal mismatches), carried as structured
fields on the diagnostic rather than re-derived from prose. Operation-lowering
failures inside bodies carry `[runtime path: body]` (or the signature
position the raising site knew), boundary-check planning failures blame
their plan position, and Value-tier and postulate-forwarder fallback
reasons travel through the same structured report fields. The
scalar and recursive List identity regression is recorded in the
manifest.
The Gate 1 migration table (decision, source of truth, consumers,
remaining duplicate paths) is [runtime-plan-migration.md](runtime-plan-migration.md).

The generic direct-entry guard pass runs after staged/codegen declarations
are registered and before typed/runtime wrappers are emitted. It gets the
direct symbol from the code generator's export-name registry, rather than
reconstructing it from the checked source name. It aligns checked source
binders to emitted host arguments using checked Pi quantities, so erased q0
formals do not shift or suppress checks for later runtime values. A generated
direct entry with missing or misaligned analysis now fails compilation rather
than silently skipping its boundary checks. `test_codegen_generic_list.nim`
covers a leading erased generic binder and malformed nested List input.

Univ-binder generic emission is probe-decided (#866): a standalone generic
definition emits one Nim generic proc with type parameters whenever the
direct backend lowers the body with those parameters abstract, not only
for List folds. Pair swap/construction, `Option` map, and composition
over abstract types instantiate from ordinary Nim at two types
(`test_univ_generic_procs.nim`, `examples/embedded/generic_procs.nim`).
A type parameter absent from the compiled signature and the body is
dropped from the direct proc (the wrapper keeps the checked
interface); one mentioned only in the body stays a generic parameter
of the direct proc and admits standalone with explicit instantiation
(`ghide[int, string](x)`), the typed wrapper passing its own
parameters explicitly (`tests/test_generic_body_only_type_param.nim`). Equality elimination over a generic
type parameter admits for a block-local or imported definition:
the erased proof passes the base value through
at the abstract carrier, dependent motive results included
(`tests/test_generic_eqelim.nim`). A generic joint/mutual
definition over a parameterized mutual group admits the same way
(clause or eliminator form, motive results mentioning the
parameter, container-of-higher-order fields; wrong-index
produced nodes reject at typed and direct boundaries;
`tests/test_generic_group_fold.nim`). Checked call sites still specialize, so
concrete scalar validation is preserved where the generic body is
representation-abstract.

The pass now first builds a source-to-host plan for every generated direct
export, retaining each recursive `ReprType` descriptor and checking it
against the emitted argument/result types. Only after all exports have an
analysis result does it attach the current witness-backed scalar guards.
Same-module cross-block exports reuse the already-analyzed declaration from
the block that emitted it. The compile-time export registry carries that
boundary plan across blocks, and cross-block reuse compares checked Eponym
type identities and recursive representation shape as well as the rendered
host signature. Typed wrapper ABI checks now consume the analyzed direct
signature when one exists, so wrapper matching uses the same recursive
descriptor that was checked against the generated entry. Runtime-only wrappers
without a direct entry retain their existing descriptor lookup. This remains
an entry-plan slice; recursive conversions, operation, trust, and indexed-
family analyses have not yet been migrated to this plan.

This removes dependence on the later wrapper-emission pass and on a naming
convention, but remains an R1 slice: the shared runtime plan is not yet the
single source for carrier selection, recursive adapters, operations, trust,
and diagnostics.

Constructor values now eta-expand at positions with a known expected
function representation (generic-helper and compiled-definition arguments,
List/Option callable elements, closure and definition results): `suc`
passed to `map` and partially-applied `cons Nat x` compile to typed closures
over the saturated constructor, preserving its validation. This is the
operation-side counterpart of recursive admission for the constructor
fragment; constructor values without an expected function type, and bare
constructors missing erased type arguments, remain rejected.
`test_ctor_function_value.nim` is the evidence. Bare and
partially-applied definitions eta-expand through the same mechanism when
the remaining telescope is exactly the expected runtime domains — an
inline generic helper with only type arguments supplied (`map[Nat, Nat]`
as a body) or partially applied (`map[Nat, Nat](suc)`) no longer
beta-reduces to an unapplied lambda outside the fragment; a remaining
erased binder the expected type cannot fill remains rejected.
`test_generic_helper_eta.nim` is the evidence.

Callback adaptation now recurses through the same boundary adapter plan as
data payloads: where the typed and direct carriers differ (Bool exposed as
Nim `bool` over an `int` direct encoding), a callable crossing the boundary
is wrapped so its arguments convert against the callable's direction and
its result converts with it, recursively through Sigma/List/Option
components. This covers callbacks as arguments, product/list elements, and
definition results, including partially-applied definitions returning a
callback. `test_callback_bool_int_adaptation.nim` is the evidence. The dependent
Vec callback (`Pi(k: Nat, Pi(xs: Vec[A, k], Vec[B, k]))`) is claimed by
the same plan: binder placeholders record each Vec position's length
obligation against the callback's own argument, emission is shared
with every other callback, and length validation remains the direct
entry invocation adapter's alone. Container adapters bind their input
once, so a nested adapter result is never re-evaluated or copied.
`test_vec_callback_signature.nim` is the evidence. Curried telescopes and
parenthesized higher-order arguments use the same plan: the wrapper surface
parser reads an unparenthesized arrow chain as Eponym's right-associative
telescope (Nim parses it left-associatively), so `Bool -> Bool -> Bool`
matches the flattened closure ABI and every Bool position adapts, while
`(Bool -> Bool) -> Bool` remains one callable argument.
`test_curried_callback_adaptation.nim` is the evidence. Every surface
arrow-type walker uses the same flattening, including reified runtime
witness types and curried pair-postulate result extraction;
`test_runtime_value_bridge.nim` checks that a checked curried value
validates against a `Nat -> Nat -> Nat` witness and is rejected by a
`(Nat -> Nat) -> Nat` witness, and vice versa. A lambda passed to a
higher-order callback binder compiles at the binder domain's closure
representation (binder representation types are tracked alongside the
codegen environment), including curried binders, partial application,
let/eliminator-case binders, and pair projections. Doubly and triply
higher-order parameters (`((Nat -> Nat) -> Nat) -> Nat`, arrow- or
Pi-spelled) are covered the same way, and the bridge witness check
rejects a singly higher-order value against a doubly higher-order
witness and vice versa; `test_lambda_callback_arg.nim` and
`test_runtime_value_bridge.nim` are the evidence. A callback whose
signature mentions a `Vec` in a domain or result position now crosses
`seq`-based behind a generated invocation adapter in the direct procedure:
every Vec argument and result length is validated against the checked
length (literal, preceding runtime binder, static length binder,
earlier callback domain, or a computed index: `suc`/`add`/`mul`
arithmetic and `fst`/`snd` projections over denoted binders, a
`boolElim` conditional over a denoted Bool binder, or a defined
function applied to denoted binders — classified by each analysis
into one shared `NatIndexPlan` and evaluated by its single lowering
at both boundaries, independent of whether the body calls
`add`/`mul`; parenthesized and command spellings such as
`Vec[Nat, (add n m)]` classify through their contents, matching the
checked term) on each call, together with scalar element
domains, composing through containers of callbacks and Bool-as-int
element adaptation at the typed wrapper. No array/sequence coercion is
inserted: a first-order literal/static-length Vec array value flowing
into a `seq`-based callback position, a callback length index mentioning a
binder quantity inference erased (used only in types), and a returned
callback with a
literal/static Vec domain remain fail-closed with named reasons. An
adapter copy would be an O(n) conversion, and there are no O(n)
sequence/array conversions at any boundary; the Bool-as-int adapter
does not legitimize it, because that canonicalizes a scalar under an
explicitly selected carrier mapping. The diagnostic names the rule and
the alternative (a runtime-denoted length crosses as `seq` on both
sides; a `cons`-built Vec selects `seq` at construction).
`test_vec_callback_signature.nim` and
`test_array_seq_callback_mismatch.sh` are the evidence. Registration
follows the signature closure: a representable helper mentioned only
in a definition's type is compiled and registered like a body callee
(transitively, and across blocks through the export registry), so a
helper-defined length index validates at both boundaries even when
no body calls the helper, including a generic helper whose bracket
type arguments are not runtime arguments of its compiled proc;
`test_signature_closure_registration.nim`
is the evidence. The same
invocation adapter now also wraps any callback whose signature mentions
a plain-int scalar domain (Nat nonnegativity, Bool-as-int canonicality —
the only restricted carriers; Int is unrestricted and Float/String/Char
and user opaque mappings are identity representations), wherever the
callable sits, validating arguments and result on each call. Previously
a noncanonical Bool returned by a host callback was caught only if it
flowed to the definition's exit; consumed internally it was silently
accepted, and a checked lambda handed to host code could be called with
a negative Nat. `test_callback_scalar_validation.nim` is the evidence.
Whether a position contains such a callback is now one shared plan
decision (`reprPlanNeedsInvocationAdapter`), derived from the
descriptor's recorded validation capability rather than re-walked from
the checked type at the direct boundary and re-decided from carrier
equality at the typed boundary: the typed adapter plan records the
same predicate, so an identity typed plan over an obligated position
delegates the wrapping to the direct entry instead of deciding the
obligation away, and a callable with no component conversion and no
obligation crosses without a needless identity closure. An
adapting-but-not-validating child (a codec) does not acquire the
validation capability. `test_runtime_plan_identity.nim` pins the
predicate; the callback suites above pin both boundaries. Vec length
validation likewise has one authority: the direct entry (shape checks
for data positions, the invocation adapter for callback positions).
The typed wrapper's elementwise Vec conversion rebuilds into a seq of
the input's length and does not re-check the length the direct entry
checks, so a Vec pays one length comparison per crossing whether its
layout is identity or element-converted; wrong lengths still reject at
the typed wrapper with the direct entry's message.
`test_vec_length_authority.nim` is the evidence. Direct-entry
validation of a data position is one recursion over the
representation plan emitting two phases: every Vec length (shape)
check for the position runs before any scalar domain check scans its
elements, so a doubly-invalid value reports the length mismatch even
when an earlier element or Sigma component also violates its scalar
domain; scalar-only parameters validate before Vec parameters.
`test_boundary_validation_precedence.nim` pins the order. Scalar
validation has the dual authority rule: a check already discharged
does not run again. A definition whose signature carries a
validation obligation also emits a private body entry omitting
every boundary check (argument, result, callback invocation),
where a caller can select it: referenced from a checked body or
signature in the block, wrapper-selectable, or import-origin.
Emission is demand-driven because it recompiles the body;
obligation-heavy blocks otherwise exceed the Nim VM iteration
limit. A definition with no such caller keeps only the checked
entry, and internal callers in later blocks fall back to it.
Checked-body call sites select it -- values inside checked code
are canonical, as entries, forwarders, and invocation adapters
validate on entry and constructors produce canonical values -- so
internal calls never re-scan; a record projection call previously
re-validated the whole record (Gate 4 measured 2x the Sigma scan).
The typed wrapper selects the body entry only when the wrapper
itself discharged every obligation: its Bool conversion
(`bool -> 0/1`, canonical by construction), or its indexed-family
guard walk on every indexed argument and result position -- the
same descriptor walk the direct entry runs, with the binder index
the direct entry cannot see, so the direct walks would duplicate
it (Gate 4 measured four walks per typed call). Otherwise it
keeps the checked entry. The body entry is a private genSym
proc whose symbol threads through the cross-block export registry
(withheld with a withheld repr tier). Importing Nim code can call
only the checked entry, which keeps every check.
See `test_checked_entry_body_split.nim`,
`test_record_validation_authority.nim`,
`test_indexed_family_validation_authority.nim`,
`test_crossblock_body_entry.nim`, and `test_checked_body_visibility.sh`. Data-position
container rebuild has one identity decision in the typed adapter
plan: a container (`seq`, `Option`, `Sig`, literal/static-length
array) rebuilds elementwise only when some contained plan converts;
identity-layout subtrees pass through unchanged and the direct entry
validates them. The array was the one container kind the plan did
not recurse into, so a converting element inside a literal/static-
length Vec (e.g. `array[3, bool]` against `array[3, int]`) rejected
the definition while the same element inside a `seq` adapted; the
plan now rebuilds elementwise into an array of the same static
length, with no sequence coercion and no length obligation,
composing through nested Vecs and Sigma components.
`test_identity_container_rebuild.nim` pins the generated code
(identity containers emit no rebuild loop) and both boundaries'
rejection.

A dependent Sigma `Sig(n: Nat, Vec[T, n])` now crosses typed and direct
boundaries as `(int, seq[T])` with the Vec length validated against the
first component, composing through containers, nested dependent Sigma,
callbacks stored in or taking the pair, and Bool-as-int adaptation. The
first component may itself be a Sigma whose `Nat` leaves the length index
projects: `Sig(q: Sig(Nat, Bool), Vec[T, fst q])` crosses as
`((int, bool), seq[T])`, the first component is validated recursively
(canonical scalar leaves, a nested dependent Sigma's own length), and the
length is checked against the projected leaf under Nat arithmetic over
projection chains.
Construction is descriptor-directed: a literal-length `cons` chain under a
dependent Sigma builds the descriptor's `seq`, while an existing array/seq
Vec value in a component expecting the other shape fails closed by name.
The descriptor propagates into canonical eliminator branch results, so
branches constructing the component select its shape at the construction
site; indexed-family folds that cannot select a Vec-shaped descriptor
fail closed by name. `test_dependent_sigma_boundary.nim` and
`test_elim_branch_array_seq_mismatch.sh` are the evidence. Dependent Sigma
whose length index is an eliminator fold over the bound value
(`Sig(n: Nat, Vec[T, natElim[lam(k: Nat) => Nat](zero,
lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)])`, or
`optionElim`/`listElim`/`vecElim` over a denoted container first
component, or an `eqElim` whose value is its base branch) admits:
the shared index plan records the fold and boundary validation
evaluates it over the first component, the same treatment dependent
callable codomains, dependent record fields, and signature-side
indexed-family indices (`Fam (natElim ... n)`, Bool-result folds for
Bool-indexed families) receive; wrong-length/wrong-index values reject
at typed and direct boundaries (`test_eliminator_computed_indices.nim`,
`test_eliminator_index_heads.nim`). The motive is never evaluated, so
a dependent or defined motive admits exactly as a constant one; a
generic element mentioned by the step, or a stored callback
computing the index remains fail-closed with a diagnostic naming the admitted
shapes; a seq step mentioning the tail value in payload
position and a compound container scrutinee built from denoted
values admit through the same plan
(`test_indexed_family_payload_ctor_indices.nim`); a Bool-first conditional
length and the bound value in an
indexed-family index (bare Bool, `not`, Nat arithmetic including
`natMin`, conditionals, or fst/snd leaves)
admit and validate against the first component (#867) as host
arithmetic, as does the
same dependence of a record field on an earlier field. Declaration-derived indexed-family descriptors
(`runtimeIndexedFamily`) admit suc/add/mul/natMin and `boolElim`
conditional indices over constructor Nat/Bool arguments
and literals in result, recursive-child, Vec, and Mat indices (#867),
evaluated with checked host arithmetic -- the Vec length-index language.
A defined function index (`DFam (dbl n)`) admits in the same
positions: the descriptor records the call, the callee (and its
transitive definition closure) is seeded into the block's compiled
set from the descriptor, and construction, typed and direct
validation, eliminator child matching, and the Value codec evaluate
it through the callee's compiled representation proc -- the same
host computation a signature-side `Vec[Nat, dbl(n)]` index uses, so
recursive and nested defined functions compose and no second
arithmetic language is interpreted at the boundary. Binders and
result may each be Nat or Bool (`negB b`, `isZero n`, `toNat b`);
the descriptor records each kind, Bool arguments convert between
the canonical int carrier and the block's Bool representation at
the call, and a Bool result is enforced canonical.
Bool-indexed families admit the literal constructors, a direct Bool
constructor argument, `not b`, and conditional result and
recursive-child indices, stored as
the canonical 0/1 carrier; literal-index constructors may carry
payloads, and wrong or noncanonical indices reject at typed and direct
boundaries. Uniform Univ parameters before the index admit
(#867): the layout is a template with one placeholder per
parameter, substituted with each instantiation argument's carrier
at use sites, and payload validation runs against each payload's
own parameter instantiation. Generic defined-function indices
admit behind Univ binders instantiated at Nat/Bool (a binder
typed by the parameter takes its kind from the instantiation;
erased binders drop out), evaluated through the callee's
compiled proc with value arguments only
(`test_indexed_family_generic_defined_indices.nim`).
Payload-typed index arguments admit when the argument is a
direct constructor payload field (`PFam (length Nat xs)`, #581)
or a compound defined-function application built from payload
fields (`CFam (length Nat (append Nat xs ys))`): the descriptor
records a payload leaf or a nested payload-result call, and
construction, typed and direct validation, eliminator matching,
and the Value codec (decode converts the spine payload through
the field's own conversion, bound once per field) evaluate the
callee over the stored carriers; nested compounds and scalar
arguments inside the compound classify recursively, and
wrong-length and wrong-emptiness indices reject at every
boundary (`test_indexed_family_payload_indices.nim`,
`test_indexed_family_compound_payload_indices.nim`). A
built-in container constructor application as the payload
argument (`length Nat (cons Nat 1 xs)`, `some`/`none`/`nil`
included) admits the same way: the descriptor records the
constructor and evaluation builds its host carrier over the
stored fields at every site
(`test_indexed_family_payload_ctor_indices.nim`). A
user-datatype constructor payload fails closed by name.
Descriptor constructor indices computed by an eliminator fold
admit (#581): `EFam (natElim ... n)`, `EFam (listElim ... xs)`,
`optionElim`/`vecElim` over a direct constructor payload field,
and `eqElim` (value is its base branch), Nat- or Bool-result,
nested folds referencing an outer induction hypothesis, and
defined calls inside a step. The descriptor records the fold
with uniquely named step placeholders; construction, typed and
direct validation, eliminator child matching, and the Value
codec evaluate it through the shared index plan over the stored
argument, so a wrong index rejects at every boundary. The motive
is never evaluated. A seq step mentioning the tail value or a
non-Nat/Bool element in payload position admits: the fold
lowering materializes the tail/element carrier for the step.
A compound (non-field) container scrutinee built from payload
fields -- a defined-function application or a built-in
container constructor -- admits through the same payload
classification; a lambda scrutinee fails closed by name at
the declaration (`test_indexed_family_elim_indices.nim`,
`test_indexed_family_payload_ctor_indices.nim`).
A recursive-child or erased
higher-order/container field as the payload argument (or inside
a compound payload argument),
non-uniform parameters, and duplicate parameter names fail
closed by name at the declaration. A parameterized unindexed family (`PTree : Univ -> Univ`)
admits the same way, storing the fixed index 0 with payload
validation against the instantiation, and a mutual group may
share one uniform Univ parameter telescope across its members,
cross-family fields carrying the parameter variables unchanged;
mismatched telescopes and non-uniform cross-family parameter
arguments fail closed by name. Group members may mix indexed and
unindexed shapes: an unindexed member stores the fixed index 0,
its eliminator and motive bind no index, and wrong-tag or
nonzero-index nodes reject at typed, direct, and codec
boundaries. A constructor payload of another declared family --
indexed, unindexed, or parameterized either way, concretely
instantiated included -- validates recursively at the same
boundaries, its index evaluated from the outer constructor's
stored scalar binders; a codec/opaque-mapped payload family
keeps its own trust boundary.
Containers of an indexed family admit in element positions (#867):
Option/List/Vec elements, Sigma components, record fields, nested
containers, and callback argument/result positions validate every
element's stored index at typed and direct boundaries (and through
the Value codec), including dependent Sigma/record indices taken
from the earlier component/field; the direct entry also validates a
bare indexed-family value's index, which it previously did not.
Host-bound postulate forwarders validate the same positions on
arguments and result (#867), so a host implementation returning a
wrong-index node rejects at the forwarder instead of forging a value
checked code then consumes; indices mentioning a dropped index
binder defer as erased binders do at the direct entry.
`test_indexed_family_arithmetic_indices.nim`,
`test_indexed_family_bool_indices.nim`,
`test_indexed_family_containers.nim`,
`test_indexed_family_parameterized.nim`,
`test_indexed_family_multi_parameterized.nim`,
`test_indexed_family_computed_indices.nim`,
`test_indexed_family_mutual_bool_groups.nim`,
`test_indexed_family_postulate_forwarder.nim`,
`test_indexed_family_defined_indices.nim`,
`test_indexed_family_parameterized_unindexed.nim`, and
`test_indexed_family_unindexed_group_payload.nim`, and
`test_indexed_family_conditional_group_carrier.nim` are the evidence.
The declaration also emits a `<Family>RuntimeNode` alias for the
node carrier (generic over the parameters for a parameterized
family), so host code can spell the carrier in record fields
without `typeof` on a constructor result.

Collection element admission now recurses through already representable
List, Option, Vec, Sigma (including the dependent form above), and callable
descriptors instead of requiring a specific outer nesting pattern. `test_nested_list_option_composition.nim`
checks nested List/Option and product payloads through typed and direct
boundaries, including malformed negative Nat values. This is finite-composition
evidence; it does not close the general operation, callback-result, imported
generic, or dependent-index obligations below.

The callback-result slice now has a concrete nested case:
`List[Pi(Nat, Option[List[Nat]])]` returns through both typed and direct
boundaries, with nested negative-Nat values rejected. See
`test_list_callback_nested_result.nim`. This does not establish uniform
callback-result validation for all dependent or imported generic signatures.

The exact dependent Vec callback `Pi(n: Nat, Pi(xs: Vec[Nat, n], Vec[Nat, n]))`
also composes through an `Option` payload. Its typed and direct invocation
adapters reject a malformed result length even when checked code consumes the
callback result as an input to another operation; see
`test_dependent_callable_composition.nim`. General dependent callable
signatures (#868) admit under the same per-invocation validation: any
codomain mentioning the bound value only in Vec length / indexed-family
indices in the dependent-Sigma index language (Nat arithmetic, `not`,
boolElim conditional over a runtime Nat/Bool binder, fst/snd Sigma
leaves) crosses as an index-independent closure carrier, and the
invocation adapter evaluates each dependent index against the actual
argument on every call. Dependent later domains, dependent results,
Pi payloads in Vec/Option/Sigma, and definitions returning a
dependent Pi in lambda or bare eta form (`= f`) compose;
List-of-dependent-callback
in one block is blocked by qualified imports (#898). See
`test_dependent_callable_signatures.nim`.

A signature-side runtime function binder with a fully applied,
explicit Nat-only telescope may also determine a later Vec length, as in
`proc countAtCallbackLength(n: Nat, f: Pi(k: Nat, Nat),
xs: Vec[Bool, f n]): Nat`, or a curried `f: Nat -> Nat -> Nat` used as
`Vec[Bool, f n m]`. The recorded index plan keeps `f` as a callable leaf
and resolves it through the same binder overrides as the length arguments.
The typed Bool-as-int adapter and direct entry both validate the computed
length; the callback adapter also rejects negative Nat results. Other
callback result and argument shapes remain outside this bounded case. See
`tests/test_vec_callback_index_plan.nim`.

## Finite admitted contract and remaining-item classification (Gate 3)

The admitted fragment above is an **invariant-carrier** fragment: the Nim
layout of a value never depends on a runtime value. Dependence becomes a
boundary obligation evaluated from values already present. The finite
contract, stated once:

- **Parameter telescope:** uniform `Univ` parameters before an optional
  Nat/Bool index, for a single family or a mutual group sharing one
  telescope; unindexed and parameterized-unindexed families; mixed
  indexed/unindexed group members. The layout is a template substituted
  with each instantiation argument's carrier at use sites.
- **Index expression language:** literals, denoted binders,
  `suc`/`add`/`mul`/`natMin`, `not`, `boolElim`/`ifThenElse` conditionals,
  eliminator folds (`natElim`/`boolElim`/`optionElim`/`listElim`/
  `vecElim`/`eqElim`, Nat/Bool result, motive not evaluated,
  evaluated in the shared index plan, in descriptor constructor
  indices as in signature positions),
  `fst`/`snd` Sigma-leaf projections, and defined checked functions
  (Nat/Bool binders and result, recursive and nested) evaluated through
  their compiled representation proc. One language serves Vec lengths,
  Sigma/record dependence, dependent callable codomains, and family
  descriptor indices; new operator names are not added without deciding
  why the general expression/binder mechanism cannot apply.
- **Dependency forms:** dependence only in Vec-length and indexed-family
  index positions, validated per crossing, per invocation, or per fold
  node against the actual argument, earlier component/field, or node
  index. General dependent motives whose result mentions the index admit
  for single families and common-carrier mutual groups.
- **Representation policy:** one carrier per type, chosen from the plan;
  no O(n) sequence/array conversion at any boundary; identity layouts
  pass through unrebuilt; one validation authority per obligation;
  unchecked body entries are private and unnameable from Nim source.

Remaining items classify as follows. A named rejection is predictability,
not support for a promised runtime form, and no item below silently
reclassifies a runtime definition as `compileTimeOnly`.

| Remaining item | Classification |
|---|---|
| Scrutinee-value-dependent motives | Representation kind changes with a runtime value; separate design decision (tagged packaging or explicit runtime type representation) |
| Non-uniform family parameters | Representation-changing; separate design decision |
| Recursive records, dependent field layouts | Representation-changing; separate design decision |
| Arbitrary type-level inspection, staged dynamic eliminators | Representation-changing; separate design decision |
| Dependent index needing eliminator application over the bound value | Eliminator folds admitted through the shared index plan (dependent Sigma/record/callable and signature-side family indices; motive not evaluated, so dependent/defined motives admit; container scrutinee denoted, a direct constructor payload field, or a compound payload over denoted values, seq step may mention the tail value in payload position, generic element must not be mentioned by the step), including descriptor constructor indices; no remaining plumbing in this row |
| Dependent index needing stored-callback application | Invariant carrier, but the boundary would run host code; rejected by name pending an explicit trust/cost policy |
| Payload-typed defined-function index arguments (`length Nat xs`) | Admitted for direct constructor payload fields and compound defined-function applications over payload fields (`length Nat (append Nat xs ys)`, nested compounds and scalar arguments inside included) at construction, typed/direct validation, eliminator, and Value codec; built-in container constructor applications (`cons`/`nil`/`some`/`none` over payload fields) admit the same way, erased-field arguments remain named rejections (`test_indexed_family_payload_ctor_indices.nim`) |
| Indirect occurrences | Defined type-alias occurrences admitted: a constructor field headed by a universe-returning definition (`OptOf (Tree n)`, `FromNat (Tree n)`, identity/chained/imported aliases, alias nested in a container) unfolds at data-declaration time to the direct/container/higher-order occurrence it denotes, for single families and mutual groups, with wrong-index rejection at typed and direct boundaries (`test_indexed_family_indirect_occurrences.nim`); a negative alias unfolds to a Pi domain mentioning the family and rejects as not strictly positive, and nested-inductive occurrences through a user datatype (`Wrap (Tree n)`, wrapper a previously declared unindexed Univ-parameter datatype with member/uniform-recursive/payload constructor fields, declared `runtimeIndexedFamily` before the wrapped family; several parameters admit when exactly one is instantiated by the member occurrence and the others by structural payload types -- Nat/Bool/unit through Option/List/Vec/Sigma, mentioning no binder -- the chain encoding recording the member position and the payload instantiations, so payload-parameter fields validate against their instantiation and forged values reject; two member parameters and non-structural payload instantiations fail closed by name, `test_indexed_family_nested_inductive_wrapper_multi_param.nim`) admitted at any chain position for single families and mutual groups: the wrapper node stores type-erased, validation walks member fields at the descriptor expected index and the wrapper's own payload fields (scalar/container/Sigma scalar domains, Vec/Mat dimensions, external family payloads at their descriptor index), the IH maps the wrapper over existential packages, wrong-index leaves and forged payload fields reject at typed and direct boundaries, the Value codec fails closed like a higher-order field; the parameter and a uniform recursive occurrence under Option/List/Vec/Sigma layers inside the wrapper (`Option A`, `Vec A m` with the length mentioning an earlier field, `Sig(m: Nat, A)`, deep layers, `Option (Wrap A)`) admitted likewise -- member-container leaves validate at the descriptor expected index with Vec lengths checked against the wrapper node's stored scalar arguments, recursive-container nodes validate recursively in erased container storage, and the IH maps member elements to packages and recursive containers through the wrapper map -- including the dependent-Sigma member Vec forms (`Sig(m: Nat, Vec A m)`, recursive `Sig(m: Nat, Vec (Wrap A) m)`, deep `Option (Sig(m: Nat, Vec A m))`, multi-Sigma `Sig(m: Nat, Sig(k: Nat, Vec A (add m k)))`) whose Vec lengths check against their own Sigma binders -- never an enclosing Sigma binder -- at typed and direct boundaries, the standalone wrapper boundary, and in folds/clauses, with forged lengths and wrong-index leaves rejecting and a plain dependent-Sigma payload with no member leaf (`Sig(m: Nat, Vec Nat m)`, arbitrary family or beside a member field) failing closed by name, and a container of another indexed family (`Option (Fam (suc zero))`, List/Vec/Sigma and deep forms, Vec element index or length mentioning an earlier field) admitted as a payload field in a wrapper and in a plain family when the target is declared `runtimeIndexedFamily` before the containing family -- elements validate through the target family's own walk at the descriptor element index at typed/direct/standalone boundaries and in folds (checked container presented with no induction hypothesis) and clause definitions, forged wrong-index elements, Option counts above one, and wrong Vec lengths reject, the Value codec fails closed as for a higher-order field, and a parameterized target, a container of a higher-order leaf returning another family, a wrapper layer over another family, a mutual-group target, or a late-declared target fail closed by name (`test_indexed_family_nested_inductive_wrapper_external_containers.nim`, `test_indexed_family_nested_inductive_wrapper_external_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_external_containers_clause.nim`, `test_indexed_family_nested_inductive_wrapper_external_vec.nim`, `test_indexed_family_plain_external_containers.nim`), and a higher-order payload field with a scalar (Nat/Bool/unit) telescope whose target is the member parameter (`Nat -> A`, only directly over the leaf), a scalar (`Nat -> Nat`, `Nat -> Bool`), or another declared unparameterized family (`Nat -> Fam (suc zero)`) admitted inside the wrapper (including under recursive and recursive-container wrapper fields) and in a plain family: the fold presents each stored closure as a validating closure (member produced node family/index per invocation through the IH package and direct application, scalar argument/result canonical domains per invocation including escaping closures, external produced node through the target family's own walk at the descriptor index), a nil stored closure rejects at typed and direct boundaries, forged wrong-index/negative-result closures reject at typed and direct fold entries, a standalone `wrapElim` presents the member closure without produced-node validation (no expected leaf index there; scalar/external still validate), the Value codec fails closed as for a higher-order field, and a container-of-higher-order field inside the wrapper (`Option (Nat -> A)`), a recursive higher-order field (`Nat -> Wrap A`), a member parameter in a Pi domain, an other-parameter target, a member-HO wrapper above a container layer, a parameterized external target, a compound telescope for a non-recursive target, an erased higher-order field, and a parameter/scalar/external higher-order field in a mutual group fail closed by name (`test_indexed_family_ho_scalar_external_payloads.nim`, `test_indexed_family_nested_inductive_wrapper_ho_payloads.nim`, `test_clause_wrapper_ho_payloads.nim`, error fixtures in `test_embedded_error_path.nim`) (`test_indexed_family_nested_inductive_wrapper_dep_sigma_vec.nim`, `test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold.nim`, `test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold_deep.nim`, `test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_clause.nim`, `test_indexed_family_nested_inductive_occurrences.nim`, `test_indexed_family_nested_inductive_fold.nim`, `test_indexed_family_nested_inductive_wrapper_payloads.nim`, `test_indexed_family_nested_inductive_wrapper_mat_payload.nim`, `test_indexed_family_nested_inductive_wrapper_containers.nim`, `test_indexed_family_nested_inductive_wrapper_vec_containers.nim`, `test_indexed_family_nested_inductive_wrapper_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_vec_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_containers_mutual.nim`); container-of-higher-order occurrences admitted (`Option (Nat -> Tree n)`, `List`/`Vec`/`Sigma` of a higher-order leaf at arbitrary depth, dependent telescope and Sigma indices, single/mutual/parameterized): the stored closure boxes type-erased inside the erased element sequence, read sites reconstruct a validating wrapper, and the produced node is checked for family and index on every invocation through the method field or the IH (packages `Sig(k: Pi tele. Target idx, Pi tele. C idx (k tele...))`); the Value codec fails closed, like a direct higher-order field (`test_indexed_family_container_ho_occurrences.nim`); literal child-index IH (zero/Bool child) admitted, the fold validating the child against the literal descriptor index; positive higher-order occurrences (`Pi tele. Member index`, telescope domains Nat/Bool/unit/List/Vec/Option/Sigma/function/record/mapped-datatype/family-parameter, invocation-validated, dependent child indices reading compound binders through defined functions; `test_indexed_family_ho_tele_domains.nim`) and nested container occurrences at arbitrary depth (`Option`/`List`/`Vec`/`Sigma` layers of a member, dependent Sigma included; a Sigma other component below the outermost layer must be Nat or Bool) admitted for mutual groups and single families -- produced node validated per invocation (higher-order; Value codec fails closed), container leaves stored type-erased (deeper layers boxed) and walked at every boundary including the Value codec; erased/implicit constructor fields admitted: an erased payload field (proof, scalar, external -- mentioning neither the family nor, for a wrapper, the member parameter) is dropped from the carrier, binds a dummy in the fold under a quantity-0 method binder, and is never validated (nothing stored to forge), while an implicit field of any admitted kind (scalar tag, member, recursive, container, Vec length) is stored and validated exactly like an explicit one, on wrappers, plain families, and mutual groups, with wrong-index implicit member/container leaves rejecting at typed and direct boundaries and folds/clause definitions computing through both; erased member/recursive/container/higher-order fields and any index or dimension mentioning an erased field fail closed by name (`test_indexed_family_nested_inductive_wrapper_erased_implicit.nim`, `test_indexed_family_nested_inductive_wrapper_erased_implicit_fold.nim`, `test_indexed_family_nested_inductive_wrapper_erased_implicit_clause.nim`, `test_indexed_family_erased_implicit_fields.nim`, error fixtures in `test_embedded_error_path.nim`) |
| Automatic structural witness derivation | Admitted for bounded compositions (shape size at most 4, at most 96 derived shapes, validation-bearing first) of unambiguous registered leaves through Option/List/Sig -- including record, codec, and unindexed-family leaves; ambiguous carriers, Vec/indexed/parameterized-family/Pi/dependent-Sigma shapes, and shapes past the bound keep opaque pass-through or the explicit `runtimeTypeWitness` choice. Imported generic descriptor propagation admitted: a `runtimeIndexedFamily`/`runtimeIndexedFamilyGroup` declaration for an import-origin family propagates to later blocks in the same module importing the same source, re-derived from that block's checked globals and payload mappings (construction, eliminator, generic instantiation, typed/direct wrong-index rejection); an explicit mapping in the later block wins. Evidence: `test_imported_generic_descriptor_propagation.nim` |
| Index mentioning an erased (quantity-0) binder | Absent index evidence; intentional rejection, diagnostic names the fix |
| Array Vec into a seq callback position | Decided exclusion: no O(n) conversion at any boundary |
| Equality elimination over a generic parameter, body-only type parameter standalone | Equality elimination admitted standalone for a block-local or imported generic definition: the erased proof passes the base value through at the abstract carrier, dependent motive results included, checked call sites still specialize, and a wrong-length Vec rejects at the imported helper's direct entry (`tests/test_generic_eqelim.nim`). An imported eqElim helper whose erased body calls a generic helper with no standalone lowering keeps call-site specialization without a doomed probe (the logistic_lbfgs macro-budget guard). A type parameter mentioned only in the body admitted standalone: it stays a generic parameter of the direct proc, instantiation is explicit at the typed wrapper and direct entry, phantom parameters still drop, a static bracket length composes, checked callers specialize, and an index descriptor that cannot instantiate it fails closed by name (`tests/test_generic_body_only_type_param.nim`) |
| List-of-dependent-callback in one block | Usability, blocked by qualified imports (#898); not a representation question |
| Vec tail view for tail-inspecting folds | Admitted for scrutinee-only tail uses: `vecElim`/`listElim` cons bodies inspecting the tail only as an eliminator scrutinee bind a zero-copy borrowed suffix window (`EponymSeqView`); pure head-only cons bodies compile to the outermost step. Tail uses needing the `seq` carrier (escape, defined-function/callback argument, lambda capture, function-valued folds) still materialize per step. Evidence: `tests/test_vec_tail_view.nim` |

Choosing and naming a compositional runtime-v1 milestone, and whether
representation-changing dependencies enter it or a later design, is the
maintainer decision Gate 3 of #581 records. Until then this section is
the finite contract the closure evidence (Gate 2) is measured against,
and #581's broader checker/runtime parity target remains open.

## Current boundary and exclusions

- `runtimeType`, `runtimeTypeWitness`, `runtimeCodec`, and postulate bindings
  explicitly select a host relationship. A witness can resolve ambiguity;
  it cannot infer arbitrary structure or dependent meaning from Nim types.
- Typed wrappers and public `eponymCompiledRepr_*` entries are both host
  boundaries. Their carriers can differ, so conversion and validation are
  reported separately. Strict wrapper failures identify the source argument
  or result when a specific boundary adapter is unsupported. Identity layout
  does not imply zero validation cost.
- Supported collection operations must state their child, callback, motive,
  accumulator, and result requirements. A direct representation of a
  container is insufficient evidence for its eliminator.
- Type parameters can be transported parametrically when the checked body
  does not inspect their runtime structure. At host instantiation, structured
  carriers need an explicit Eponym type witness; an opaque generic carrier
  must remain opaque.
- Indexed families use declaration-derived metadata only for their tested
  constructor, index, and eliminator fragment. A dependent motive
  result -- single-family, or per member of a mutual group sharing
  one host carrier -- is validated per fold node against the
  expected index (shape and indexed-family obligations; callable
  results through the invocation adapter); motives depending on
  the scrutinee value remain rejected by name -- the result type
  is then a function of the node value, so no carrier or
  validation obligation derives from the index alone.
- `unitTy`/`unitv` is a runtime value capability distinct from q0 erasure and
  compile-time-only proofs. Its carrier is Nim `tuple[]` (issue #864): a
  storable zero-information type that composes in containers, Sigma
  components, and callback signatures. Exactly one host value exists, so
  neither boundary validates it; the Value-level decoder rejects
  non-`unitv` values rather than discarding them.
- Arbitrary Nim statements are not checked as Eponym terms. Host behavior
  enters through explicit mappings, codecs, or postulates and remains trusted
  unless separately specified and verified.

## Evidence rule

Every manifest entry states its current status, representation, typed and
direct boundary behavior, operation requirements, generic/import behavior,
trust dependencies, selected backend, executable evidence, and known gaps.
`supported` means the stated rule has positive evidence without a known gap in
its stated scope; `partial` means tested instances exist but the rule is not
closed; `unsupported` means there is no accepted runtime path and the gap is
named. Status never widens the rule beyond its listed premises and evidence.
“Supported” applies only to that rule and evidence. A concrete composition is
a regression fixture; it does not add a new production whitelist case or
complete the recursive closure contract. The inventory test rejects missing
fields, stale/missing fixture paths, and evidence that is not scheduled in the
local CI matrix.
