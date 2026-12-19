# Known limitations

## Staged runtime type injection (#499)

The `{.stagedType.}` annotation is recognized on embedded checked
definitions and retained in compile-time metadata. The staged-inject route wires marked local
definitions through the strict evaluator-free `stageFamily` emitter and emits
an exported `<name>StagedType` residual proc alongside the ordinary block
output. The landed E2E covers the closed `Nat`/`String`/`Arrow` descriptor
slice, including beta/let reduction and static fragments of complete Nat
eliminators. Host parameter types come from the block's existing runtime
representation mappings; an unknown host type is a compile error.

Dynamic-eliminator E2E through the Eponym surface is intentionally not landed:
a family such as `PrintfType` needs large elimination (`Univ` as its motive),
which is a known limitation (the univ-stratified-flag experiment, #500,
closed keep-waiting; large elimination is not filed as scheduled work).
Dynamic eliminators remain covered at the `stageFamily` level. Codec-factory consumers,
residual caching, and a generated family-specific descriptor algebra remain
future work.

<!-- Maintainer note (#372, 2026-10-21): a codegen or interop merge must update
this page in the same PR when it changes runtime behavior, backend selection, or
wrapper/codec coverage. Re-sync passes are not deferred "for later". -->

## Conservative QTT usage diagnostics (#521)

The quantity checker is path-sensitive for ordinary applications and the
generated first-order eliminators it can summarize. Some shapes remain
conservative: indexed recursive families with non-ground motives,
recursive fields it cannot summarize, higher-order recursive fields,
closure-valued motives, incomplete or unknown eliminators, self-recursive
heads, and user-written case templates. Erased-argument expansion can also
admit uncertainty when an erased use is structurally mixed with a runtime
use.

When one of these shapes prevents the checker from proving exactly-once use,
the diagnostic says that it “cannot establish” linearity, names the shape,
and points here. This means the rejection may be a checker limitation rather
than a semantic linearity violation. A diagnostic that reports a definite
zero, multiple uses, or incompatible runtime paths remains a program error.

Eponym checks a small dependent language embedded in Nim. It is useful when
you want a compile-time guarantee about a protocol, shape, or resource use;
it does not turn an `eponymBlock` into an ordinary Nim procedure body. This
page summarizes the practical boundary. The
[surface syntax reference](surface-syntax-reference.md) lists accepted forms,
and the [trust model](trust-model.md) covers guarantees and soundness
assumptions.

## Nim-shaped syntax is still Eponym

The `eponymBlock` macro translates supported Nim syntax to Eponym and checks
it during Nim compilation. It does not run Nim code inside the block:

```nim
proc addOne(x: Int): Int = x + 1       # Eponym expression; supported
proc read(s: Socket): string = s.recv  # Nim library call; not supported here
```

Put IO, loops, mutation, and calls to Nim libraries in ordinary Nim code
outside the block. Pure `if`/`elif`/`else` expressions are supported when
`lib/bool.ep` is imported; only the selected branch runs. Supported operators
and expression forms are listed in the syntax reference. Embedded `==` and
`!=` currently work only for checked `Bool`; numeric and generic equality are
not part of the accepted subset.

The Nim AST translator supports selected expression shapes rather than all
Nim expressions. A direct `nil` result or a typed local such as
`let xs: List[Int] = nil` maps to the Eponym empty `List` or `Vec` constructor;
other nested `nil` expressions are not translated yet. Other unsupported
shapes now report their Nim AST kind and suggest expressing the operation in
Eponym syntax or moving host code outside the block and binding it as a
postulate. String literals, for example, are not Eponym string values.

## Static binders are compile-time parameters (#515)

`[n: Nat]` in a proc signature declares a *compile-time* parameter: the
generated wrapper takes it as Nim `static[int]` (likewise `[b: Bool]` as
`static[bool]`, `[i: Int]` as `static[int]`). An ordinary `(n: Nat)` value
parameter is a runtime value. The two look close but have different
consequences for the generated signature: a static parameter must be known at
compile time at every call site, and it must stay computationally irrelevant
inside the definition (a binder used only in types is quantity-0 and erases
from the compiled body). Using a static binder as a runtime value in the body
is rejected with a diagnostic naming the confusion and suggesting `(n: Nat)`
instead.

## `Nat` and `Int` conversions are explicit

`Nat` and primitive `Int` are distinct Eponym types. A `Nat` is not silently
accepted where `Int` is expected. Import `lib/nat_to_int.ep` and call
`natToInt(n)` to convert it. The direction is total for values represented by
the runtime's Nim `int`; larger Nat values cannot fit in primitive `Int`.
`high(int)` is the runtime boundary and depends on the host architecture.
The interpreter and Value backend use unary `Value` constructors and can form a
larger Nat while memory permits, but `valueToNat` raises
`ValueError("runtime Nat does not fit Nim int")` when decoding it. The representation backend
stores Nat directly as `int`; its generated successor raises the same
`ValueError` at the boundary, even with Nim overflow checks disabled. No backend
silently wraps. The representation backend `natElim` fold is iterative but remains O(n), so
values close to `high(int)` are representable but impractical to fold. The
interpreter's constructor-based folds can also run slowly or exhaust the
stack on large inputs.
The partial direction is available through `lib/int_to_nat.ep`. Bind its
postulate to the provided `intToNatHost` Nim adapter:

```nim
eponymBlock:
  import "lib/int_to_nat.ep"
  bindPostulate(intToNat, intToNatHost, Int, Nat)
  proc checkedCount(count: Int): Nat = intToNat(count)
```

The adapter raises `ValueError("cannot convert negative Int to Nat")` for a
negative input. Conversion stays explicit because postulates can hide host
effects that their Eponym type does not prove absent. Legacy Value-bridge
tests build the imported `zero`/`suc` constructor chain; strict representation
code uses the existing host `int` after the negativity check. In a
runtime-compiled block, declare `runtimeType(Int, int)` and
`runtimeType(Nat, int)` to select those representations. Large conversions
through the legacy Value path therefore take linear time and space.

Bare integer literals are inferred as `Nat` when no expected type is available.
When a later expected type is `Int`, the elaborator reports that defaulting and
suggests `natToInt(n)`; provide an `Int` context instead when the literal should
be an `Int` directly.

For typed runtime wrappers, `runtimeType(Int, int)`,
`runtimeType(Nat, int)`, and `runtimeType(Bool, bool)` select the Nim boundary
types while preserving each built-in Eponym value encoding. For example,
`Nat` arguments are converted to Eponym Nat values before checked code runs,
and returned Nat values are decoded back to Nim `int`:

```nim
eponymBlock:
  import "lib/nat.ep"
  runtimeType(Nat, int)
  proc doubleNat(n: Nat): Nat = add(n, n)

doAssert doubleNat(21) == 42
```

This differs from mapping a user-defined Eponym type to a Nim type, which
passes an opaque host value through the checked program. Use `runtimeCodec`
when checked code needs to inspect the structure of a user-defined mapped
value.

## Scalar host values are opaque

Import `lib/float.ep` for the checked type `Float`, and `lib/text.ep` for
`String` and `Char`. Map them with `runtimeType(Float, float64)`,
`runtimeType(String, string)`, and `runtimeType(Char, char)`. Eponym checks
that values flow through definitions and postulate signatures with those
types. Values are constructed in Nim and cross through the runtime mapping;
Eponym has no Float/String/Char literals, arithmetic, or built-in equality.
Declare operations as postulates and bind them to Nim procedures. Eponym
checks the declared signatures, while the host operations' behavior remains
trusted. This matters especially for Float equality, whose behavior around
NaN and signed zero must be chosen by the host API.

```nim
eponymBlock:
  import "lib/float.ep"
  runtimeType(Float, float64)
  postulate(scaleFloat, Float -> Float)
  bindPostulate(scaleFloat, scaleFloatNim, Float, Float)
  proc checkedScale(value: Float): Float = scaleFloat(value)
```

This is the intended v1 boundary, not a missing set of built-in operators.
Eponym's core computes over portable language values; Nim `string` and `char`
are host values (byte sequences and bytes), while floating-point results and
comparisons depend on the host's representation and runtime behavior. Adding
literals would also require choosing a portable encoding and runtime
representation. Keep these operations in Nim and expose each one through a
typed postulate. The Eponym signature is checked, and the Nim adapter
signature is checked against its codec, but the adapter's behavior is
trusted. Checked code can call a string comparison or Float operation without
losing type checking, but cannot normalize or prove facts about its result.

## Bayesian-quadrature proof boundary (#567)

The demonstrated Bayesian-quadrature identity and Cauchy–Schwarz bound live
at the same Float trust boundary: dimensions and equality composition are
checked by Eponym, while Float arithmetic, RKHS operations, Cauchy–Schwarz,
the residual-representer analytic bridge, and Float inequalities are
postulated or host-bound. The abstract `Le` family and its generic order
rules are shared by `lib/order.ep`; moving the inequality postulates there
does not change the trust boundary.
The embedded example is [tests/test_bq_bound.nim](../tests/test_bq_bound.nim).

## CG Bayesian-inference proof boundary (#569)

The CG proof checks dimensions and equality composition, while Gaussian
conditioning, matrix arithmetic, and symmetric-Kronecker projection rules
remain postulated/model facts or host-bound Float operations. The sequential
versus batch result is deliberately only the M = 2 instance of Lemma 3.2;
this is not a general-M induction. The (B) proof takes two named
hypotheses: the conjugacy Gram off-diagonal (c₁ᵀy₂ = 0) and the
cross-symmetry d₁ᵀy₂ = d₂ᵀy₁ (the sequential side's outer(c₂,c₁) cross
term carries the first scalar, the batch double sum's (2,1) term the
second). The `halfF` postulate (the value ½) is unbound and part of the
trust boundary: it is used only in compileTimeOnly proof types. Equation (4.14) is checked as a posterior
variance identity, not as a deterministic error bound: the calibration ratios
printed by the host cross-check are empirical and carry no assertion that the
one-standard-deviation bars contain the true error. The host arbitration also
records whether the direct Kronecker covariance agrees with the paper's
printed x-form or with the algebraically derived b-form; the checked closed
form follows that result rather than assuming the printed form. The embedded
example is [tests/test_cg_bound.nim](../tests/test_cg_bound.nim).
The direct computation confirms the b-form (direct-vs-b-form is about 1e-16,
while direct-vs-x-form is about 2.7), so the checked (4.14) Eq uses the b-form;
the paper's printed x-form is not reproduced as stated.
The (B) proof is large enough that elaboration needs raised VM fuel:
`--maxCallDepthVM:30000 --maxLoopIterationsVM:1000000000` on the
`test_cg_bound` invocation in `tools/ci-local.sh`. These are compiler fuel
knobs, not a proof shortcut: elaboration and the QTT usage check still run
to completion.

In VS Code, hover `lemmaB` and `varianceIdentity` in the embedded test to see
their checked types, `compileTimeOnly` status, and the transitive postulates
reachable from each checked term. The inventory follows imported checked
definitions and excludes postulates that the theorem does not use. It names
assumptions; it does not prove the postulates or the host Float operations.

## Checked definitions need a runtime path

Issue [#581](https://github.com/raven6941/eponym/issues/581) tracks the gap
between the language accepted by the checker and the definitions strict
codegen can execute. The current direct representation backend is a subset.
`runtimeIndexedNat(F)` supports a transparent family `F : Nat -> Univ` with
`at(n: Nat): F[n]`, `atVec(n: Nat, xs: Vec Float n): F[n]`, or
`atData(n: Nat, xs: VectorData[n]): F[n]`, and `base(): F[zero]`. The Vec
payload form requires `runtimeVector(Vec)` and `runtimeType(Float, float64)`;
the VectorData form requires `runtimeType(VectorData, FVec)` with
`FVec = seq[float64]` (including `seq[float]`). Both check payload length
against the index on construction, wrappers, eliminators, and codec paths;
the Vec codec also checks decoded tail indices. The VectorData mapping remains
a trusted opaque representation assertion, while the outer family boundary
checks its length. The generated host value retains its constructor tag
and index; constructor lowering, typed wrapper boundaries, codecs, and
saturated eliminators check them. Eliminators require a syntactic method lambda
for the dynamic case and a supported atomic, index-independent result. Other
constructors, parameters, payload types, multiple or recursive fields,
computed indices, and indexed results remain unsupported.
`runtimeIndexedNatRecursive(F)` supports three constructors: a nullary `F[n]`,
`F[n]` with one `Vec Float n` or `VectorData[n]` payload, and `F[n]` with two
recursive `F[n]` children. The Vec payload requires `runtimeVector(Vec)` and
`runtimeType(Float, float64)`; the opaque VectorData form requires its own
`runtimeType(VectorData, FVec)` mapping. Its typed node, wrappers, and Value
codec retain and validate the Nat index and payload length. The optional
`vMatVec(m,n,Mat[m,n],VExpr[n]):VExpr[m]` requires `runtimeType(Mat,FMat)`
with FMat compatible with nested `seq[seq[float64]]`; construction and Value
conversion verify rows=m and row lengths=n. The opaque mapping alone does not
prove shape. Direct representation-backend eliminator lowering supports the
three-constructor same-index family, optionally followed by `vMatVec`, for an
index-independent mapped atomic result, `VectorData[index]`, or `Vec A index`,
with matching syntactic methods. Dependent vector results are checked at each
fold node. Other indexed results remain unsupported. The
`vMatVec` child is folded at its stored input index; node validation checks
the output/input indices and matrix dimensions first. The boundary fully
validates the host tree, then the generated fold uses local node checks while
visiting it so it does not recursively recheck every descendant at each fold
step. Other constructors remain unsupported.
`runtimeIndexedFamily(F)` adds a declaration-derived typed constructor
representation for a parameter-free `F : Nat -> Univ` family. For an
import-origin family the declaration propagates to later blocks in the
same module importing the same source (likewise
`runtimeIndexedFamilyGroup`): the later block re-derives the descriptor
from its own checked globals and payload mappings, so construction,
eliminators, and typed/direct wrong-index rejection compose without
redeclaring; an explicit mapping in the later block wins. It supports
nullary literal-index constructors and constructors with Nat arguments,
scalar or opaque mapped payloads, `Vec A n` payloads, and same-family
recursive fields. Result, child, Vec, and Mat indices may refer directly to a
constructor Nat argument or a non-negative literal, including cases where the
result index differs from a child or payload index. Constructor tags follow
declaration order. Payloads use a
structural nested `RuntimeEither` sum-of-products; recursive children use a
fixed-size array on the common node. Generated constructors and typed wrappers
validate indices, fixed constructor indices, tag/layout agreement, exact
child arity, child family/index, Vec lengths, and Mat dimensions recursively.
Explicit Value encode/decode boundaries use that same validator while keeping typed node
storage internally. The initializer remains exported, so arbitrary host
construction is possible, but wrappers and codecs validate before checked
consumption. The generic descriptor supports suc/add/mul/natMin and
`boolElim` conditional indices over constructor Nat/Bool arguments and
non-negative literals in result, recursive-child, Vec, and Mat
indices (#867) -- the same index language as Vec lengths, evaluated with
checked host arithmetic -- so the Vec-cons shape `F (suc n)`,
representation-changing indices such as `F (mul(n, m))`, a constructor
at `F (natMin m n)`, and a conditional result index over a Bool
constructor argument admit, with wrong indices rejected at typed and
direct boundaries and eliminators (including dependent Vec-valued
motives) folding over them. Bool-indexed families
(`Flag : Bool -> Univ`, #867) admit the literal constructors, a direct
Bool constructor argument, `not b`, and conditional result and
recursive-child indices, stored
as the canonical 0/1 carrier in the node's index field; literal-index
constructors may carry payloads, wrong indices reject at typed and
direct boundaries, a noncanonical Bool-as-int value cannot become a node
index, and the eliminator folds over them
(`test_indexed_family_bool_indices.nim`,
`test_indexed_family_computed_indices.nim`). Containers of an indexed
family admit in element positions (#867): `Option`/`List`/`Vec`
(array and static-length) elements, Sigma components, record fields,
nested containers, callback arguments/results, and returned callbacks
carrying a Nat- or Bool-indexed family cross typed and direct
boundaries, with every element's stored index validated against the
element type's index (literal, binder, or dependent
Sigma/record earlier component/field) and wrong-index elements
rejected at both boundaries and through the Value codec
(`test_indexed_family_containers.nim`). A bare wrong-index value is
likewise rejected at the direct entry, which previously did not
validate the index at all. A parameterized indexed family with uniform
Univ parameters before the index (`PFam : Univ -> Nat -> Univ`,
`MFam : Univ -> Univ -> Nat -> Univ`, #867) admits through the
same plan: the declared layout is a template with one placeholder
per parameter, each substituted with its instantiation argument's
host carrier at every use site, each payload's scalar domain
validates against its own parameter's instantiation, and
construction, the eliminator, containers, dependent Sigma,
callbacks, generic definitions, and the Value codec compose, with
wrong-index values rejected at typed and direct boundaries
(`test_indexed_family_parameterized.nim`,
`test_indexed_family_multi_parameterized.nim`). A defined function
index (`DFam (dbl n)`, #867) admits in result, recursive-child, Vec,
and Mat positions: the descriptor records the call and every
evaluation site -- construction, typed guard, direct validator,
eliminator child matching, and the Value codec -- calls the callee's
compiled representation proc, seeded into the block closure from the
descriptor itself, so recursive and nested defined functions work
and wrong indices reject at both boundaries
(`test_indexed_family_defined_indices.nim`). The callee's binders
and result may each be Nat or Bool (`BFlag (negB b)`,
`BFlag (isZero n)`, `NFam (toNat b)`): the descriptor records each
kind, arguments classify in their own index language, and a Bool
result is enforced canonical over the 0/1 carrier under either Bool
mapping, with signature indices (`BFlag[negB(b)]`, `NFam[toNat(b)]`)
lowering through the same compiled proc
(`test_indexed_family_bool_defined_indices.nim`,
`test_indexed_family_bool_defined_int_indices.nim`). General dependent motives admit for a single
family (#867): a motive result mentioning the index -- Sigma,
Option/List/Vec containers, the family itself, a callback returning
an index-dependent Vec, or a computed Vec index (`Vec A (suc i)`) --
folds with each node's result validated against the expected index
(shape and indexed-family obligations through the shared boundary
walk; a callable result gets the invocation adapter, so a forged
wrong-length return rejects per call), where previously only
`Vec A index` and `VectorData[index]` admitted and every other
dependent motive rejected at codegen. Dependent motives for
mutual groups admit the same way (#867): each member's motive
result may mention its own index -- Vec, Sigma, callback, or
rebuilding the member family -- provided the members share one
host carrier, and each node's result validates against that
node's expected index, for Nat, Bool, and mixed Nat/Bool groups
(`test_indexed_family_mutual_dependent_motives.nim`). A motive
depending on the scrutinee value itself still fails closed by
name, for single families and mutual groups alike
(`test_indexed_family_dependent_motives.nim`,
`test_runtime_mutual_family_group_rejects_value_motive.sh`): the
result type is then a function of the node value, so no host
carrier or per-node validation obligation can be derived from
the index alone -- admitting it would require evaluating the
motive type against each node and validating the result against
that computed type, which is large elimination into the runtime
representation, not a boundary check. This is a named exclusion,
not an untested gap. A mutual group's cross-family child index
may be conditional on a Bool constructor argument
(`GCount (ifThenElse b (suc n) n)`), constructing, folding, and
validating at typed, direct, and Value-codec boundaries
(`test_indexed_family_conditional_group_carrier.nim`). The node
carrier itself is spellable: declaring a family emits
`<Family>RuntimeNode` (generic over the parameters for a
parameterized family, so `PFamRuntimeNode[int]` is the
`PFam[Nat, n]` node), so a host record field carrying a family
node needs no `typeof` on a constructor result; redeclaring the
family in a later block does not collide. Generic
defined-function indices admit behind Univ binders instantiated
at Nat/Bool, and payload-typed index arguments admit when the
argument is a direct constructor payload field
(`PFam (length Nat xs)`) or a compound defined-function
application over payload fields
(`CFam (length Nat (append Nat xs ys))`), or a built-in
container constructor application over payload fields
(`length Nat (cons Nat 1 xs)`, `some`/`none`/`nil` included),
and descriptor constructor indices computed by an eliminator
fold over a constructor argument admit (`EFam (natElim ... n)`,
`listElim`/`optionElim`/`vecElim` over a direct payload field
or a compound scrutinee built from payload fields
(`listElim ... (cons Nat 1 xs)`, `... (append Nat xs ys)`),
`eqElim` base; nested folds and defined calls in a step
compose, and a seq step may mention the tail value or a
non-Nat/Bool element in payload position
(`add (length Nat tl) ih`)), evaluated through the shared
index plan at construction, typed/direct validation,
eliminator matching, and the Value codec with wrong-index
rejection (`test_indexed_family_elim_indices.nim`,
`test_indexed_family_payload_ctor_indices.nim`); a lambda
scrutinee and a user-datatype constructor payload fail closed
by name; non-uniform
parameters (a constructor changing or swapping a parameter
mid-tree), duplicate parameter names, and
mutual-family recursive edges are not part of this single-family
mapping and fail closed by name. A parameterized unindexed family
(`PTree : Univ -> Univ`, #867) admits through the same mapping:
the layout template substitutes per instantiation, the node stores
the fixed index 0, and payload scalar domains validate against the
instantiation at typed, direct, container, dependent-Sigma,
callback, and Value-codec boundaries, with construction and the
eliminator composing (`test_indexed_family_parameterized_unindexed.nim`).
`runtimeIndexedFamilyGroup(F, G, ...)` provides shared typed nodes and
descriptor-checked codecs for bounded mutual groups of families
(#867; members may mix Nat-indexed, Bool-indexed, and unindexed
shapes, each index crossing as its canonical int carrier and an
unindexed member storing the fixed index 0 with no index binder in
its eliminator or motive), optionally sharing
one uniform Univ parameter telescope across members, with
cross-family fields carrying the parameter variables unchanged.
Members must come from one
checked source, and recursive
fields must be direct group-family applications, optionally under a
leading Pi telescope whose domains are Nat, Bool, unit, List,
Vec (literal, constructor-argument, Sigma-dependent, or
multi-binder dependent lengths), Option, Sigma, function,
record, mapped datatype, or family-parameter types (positive
higher-order occurrence, #581 -- parity with the single-family
form, whose higher-order fields likewise admit at runtime; the
same domains admit inside a container-of-higher-order leaf).
Invocation validates the telescope argument's scalar leaves
and Vec lengths, and a dependent child index may read a
compound binder through a defined function (`length xs`). The node layout
stores a type-erased closure; the method field and induction
hypothesis wrap it and validate the produced node's family and
index per invocation, so a wrong-index or wrong-family produced
node rejects when checked code consumes it through the typed or
direct entry. The Value codec fails closed for such families --
there is no Value encoding of a function. Wrappers check family
tags, constructor layout, and child family/index after host
mutation. Direct generated mutual folds support bounded
groups (parameterized and mixed indexed/unindexed groups included) with common-carrier motive results -- index-dependent
per member, validated per node -- and matching
constructor methods. Nested container occurrences --
`Option`/`List`/`Vec`/`Sigma` layers over a member at
arbitrary depth (`Option (List (Pattern n))`,
`Sig(m: Nat, Vec (Pattern m) m)`, dependent
`Sig(m: Nat, Pattern m)`, member-first Sigma with a
non-dependent other component) -- admit for mutual groups and
single families (#581): the layout stores the outermost
layer's elements type-erased as a `seq[RootRef]` (a Sigma
field stores the other component beside it) and deeper
layers boxed inside that sequence, construction extracts and
read sites reconstruct, and the typed boundary, direct
entry, eliminator fold, and Value codec walk every leaf at
the descriptor expected index, so a wrong-index or
wrong-family leaf rejects. A Sigma other component below
the outermost layer must be Nat or Bool (it stores as a
canonical integer in the box); the outermost other
component may be any mapped carrier. The induction
hypothesis packages each layer's element with its
hypothesis recursively (`Sig(p: Target idx, C idx p)` per
Option/List/Vec layer; a Sigma layer's hypothesis is the
inner hypothesis at the member projection). A field headed by a defined type alias
(`OptOf (Pattern n)`, `FromNat (Tree n)`, identity, chained,
or imported aliases, an alias nested in a container) unfolds
at data-declaration time to the occurrence it denotes and
admits the same way (#581); a negative alias rejects as not
strictly positive. A container of a higher-order occurrence
(`Option (Nat -> Tree n)`, `List`/`Vec`/`Sigma` of a
higher-order leaf at arbitrary depth) admits the same way:
the stored closure boxes type-erased inside the erased
element sequence, the induction hypothesis packages each
function with its telescope-indexed hypothesis
(`Sig(k: Pi tele. Target idx, Pi tele. C idx (k tele...))`),
and the produced node is validated for family and index on
every invocation; the Value codec fails closed for such a
field, as for a direct higher-order field.
Nested-inductive occurrences through a
user datatype (`Wrap (Tree n)`) admit where the wrapper is a
previously declared unindexed datatype with Univ parameters,
exactly one of which is instantiated by the member occurrence
(the others by structural payload types -- Nat/Bool/unit
leaves through Option/List/Vec/Sigma layers, mentioning no
binder), whose constructor fields are the member parameter, a
uniform recursive `Wrap A B`, either of those under
Option/List/Vec/Sigma container layers (`Option A`,
`Vec A m`, `Sig(m: Nat, A)`, `Option (Wrap A B)`, and the
dependent-Sigma forms `Sig(m: Nat, Vec A m)`,
`Sig(m: Nat, Vec (Wrap A) m)`,
`Option (Sig(m: Nat, Vec A m))`, and
`Sig(m: Nat, Sig(k: Nat, Vec A (add m k)))`, whose Vec
lengths check against their own Sigma binders at typed and
direct boundaries, the standalone wrapper boundary, and in
folds/clauses, while a plain dependent-Sigma payload with
no member leaf, `Sig(m: Nat, Vec Nat m)`, fails closed by
name), or a
payload mentioning neither the member parameter nor the
wrapper (other parameters may occur, and payload-parameter
fields validate against their instantiation), declared
`runtimeIndexedFamily` before the wrapped family; the wrapper
node stores type-erased, boundary validation walks its member
fields at the descriptor expected index, and the induction
hypothesis maps the wrapper over existential packages, at any
chain position (`Option (Wrap (Tree n))`, `Wrap (Option (Tree
n))`), for single families and mutual groups, with wrong-index
rejection at typed and direct boundaries; the Value codec
fails closed for such a field, as for a higher-order field,
The wrapper's own payload fields -- scalar, container,
non-dependent Sigma, Vec/Mat, and external family payloads --
validate in the same walk (scalar domains, Vec/Mat
dimensions, external node at its descriptor index), so forged
payload fields reject at typed and direct boundaries, as do
wrong-index leaves inside member/recursive container fields
(Vec lengths check against the wrapper node's stored scalar
arguments). A container of another indexed family
(`Option (Fam (suc zero))`, List/Vec/Sigma and deep
`Option (List (Fam k))` forms, Vec element index or length
mentioning an earlier field) admits as a payload field in a
wrapper and in a plain family when the target family is
declared `runtimeIndexedFamily` before the containing
family: elements validate through the target family's own
walk at the descriptor element index at typed and direct
boundaries, the standalone wrapper boundary, and in folds
(the method receives the checked container with no
induction hypothesis for it) and clause definitions, and
forged wrong-index elements, Option counts above one, and
wrong Vec lengths reject; the Value codec fails closed for
such a field, as for a higher-order field. A parameterized
container target, a container of a higher-order leaf
returning another family, a wrapper layer over another
family, a mutual-group container target, two member
parameters, and a payload parameter instantiated by a
non-structural type fail closed by name. A higher-order
payload field with a scalar (Nat/Bool/unit) telescope
admits when its target is the wrapper's member parameter
(`wFun (k : Nat -> A) : Wrap A`, only directly over the
leaf), a scalar (`h : Nat -> Nat`, `h : Nat -> Bool` on the
native bool carrier), or
another declared unparameterized family
(`g : Nat -> Fam (suc zero)`, declared
`runtimeIndexedFamily` before the containing family) --
inside the wrapper (including under recursive and
recursive-container wrapper fields) and in a plain family.
The fold presents each stored closure as a validating
closure: the member closure's produced node checks its
family and index per invocation, through both the
induction-hypothesis package (`Pi tele. Sig(q: Tree n, C q)`)
and direct application in the method; the scalar closure's
telescope arguments and produced scalar check their
canonical domains per invocation, including when the
closure escapes the method; the external closure's
produced node validates through the target family's own
walk at the descriptor index per invocation. A nil stored
closure rejects at the typed and direct boundaries (it has
no invocation to validate), and a forged wrong-index or
negative-result closure rejects at the typed and direct
fold entries; identity pass-through does not invoke the
closure. One caveat: a standalone `wrapElim` over
`Wrap (Tree n)` presents the member closure without
produced-node validation (the standalone fold has no
expected leaf index; the scalar and external closures
still validate) -- produced-node validation happens in
the wrapped family's fold and clause definitions, where
the leaf index is known. The Value codec fails closed for
such a field, as for a higher-order field. A
container-of-higher-order field inside the wrapper
(`Option (Nat -> A)`), a recursive higher-order field
(`Nat -> Wrap A`), a member parameter in a Pi domain
(`A -> Nat`, `A -> A`), an other-parameter target
(`Nat -> B`), a member-HO wrapper above a container or
higher-order leaf layer (`Wrap (Option (Tree n))`), a
parameterized external target (`Nat -> Option Nat`), a
compound telescope domain for a non-recursive target
(`List Nat -> Nat`), an erased higher-order field, and a
parameter/scalar/external higher-order field in a mutual
group fail closed by name
(`test_indexed_family_nested_inductive_occurrences.nim`,
`test_indexed_family_nested_inductive_fold.nim`,
`test_indexed_family_nested_inductive_wrapper_payloads.nim`,
`test_indexed_family_nested_inductive_wrapper_mat_payload.nim`,
`test_indexed_family_nested_inductive_wrapper_containers.nim`,
`test_indexed_family_nested_inductive_wrapper_vec_containers.nim`, `test_indexed_family_nested_inductive_wrapper_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_vec_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_containers_mutual.nim`, `test_indexed_family_nested_inductive_wrapper_multi_param.nim`,
`test_indexed_family_nested_inductive_wrapper_external_containers.nim`,
`test_indexed_family_nested_inductive_wrapper_external_containers_fold.nim`,
`test_indexed_family_nested_inductive_wrapper_external_containers_clause.nim`,
`test_indexed_family_nested_inductive_wrapper_external_vec.nim`,
`test_indexed_family_plain_external_containers.nim`,
`test_indexed_family_ho_scalar_external_payloads.nim`,
`test_indexed_family_nested_inductive_wrapper_ho_payloads.nim`,
`test_clause_wrapper_ho_payloads.nim`, error fixtures in
`test_embedded_error_path.nim`).
Erased and implicit constructor fields admit on wrappers,
plain families, and mutual groups: an erased payload field
(proof, scalar, external -- mentioning neither the family
nor, for a wrapper, the member parameter) is dropped from
the carrier and binds a dummy in the fold under a
quantity-0 method binder, so a method cannot compute from
it; an implicit field of any admitted kind (scalar tag,
member, recursive, container, Vec length) is stored and
validated exactly like an explicit one, and wrong-index
implicit member/container leaves reject at typed and direct
boundaries. Erased member/recursive/container/higher-order
fields and any index or dimension mentioning an erased
field fail closed by name
(`test_indexed_family_nested_inductive_wrapper_erased_implicit.nim`,
`test_indexed_family_nested_inductive_wrapper_erased_implicit_fold.nim`,
`test_indexed_family_nested_inductive_wrapper_erased_implicit_clause.nim`,
`test_indexed_family_erased_implicit_fields.nim`).
Clause-style definitions over a single family with
higher-order, container, or wrapper recursive fields compile
through the eliminator (#581): the method induction hypotheses
take the eliminator's IH types at the clause motive, recursive
calls on a higher-order application (`f (k a...)`) or a Sigma
projection (`f (snd s)`) rewrite to IH applications, and a
wrong-index produced node rejects at the typed and direct
boundaries. Recursion through a nested container element
pattern (`tOpt(m, some(t))`, `tList(m, cons(t, ts))`, deeper
tail patterns included) rewrites through the container field's
package induction hypothesis: the nested split scrutinizes the
package IH (`Option`/`List` of `Sig(q: Tree m, C m q)`), the
element variable denotes the package's first projection, and
the recursive call becomes its second projection; rest
arguments, joint mutual defs, and standalone `.ep` defs
compose, and a wrong-index node produced inside the element
rejects at the typed and direct boundaries. A constructor
pattern on the element itself (`some(tLeaf)`) matches, but
recursion on that element's subterms has no package hypothesis
and rejects by name, as do other nested-pattern recursive
calls (`clause([suc(suc(n))], f(n))` previously miscompiled
through the nested match's IH)
(`test_clause_container_element_patterns.nim`). Clause definitions over a mutual-group family
compile jointly from a `mutual` block with exactly one clause
def per member: each member's motive is its def's clause
motive (index-dependent motives and rest arguments included),
cross-family recursive calls -- direct, higher-order
application (`g (k a...)`), Sigma projection (`g (snd s)`) --
rewrite to the target member's induction hypothesis, and a
wrong-index produced node rejects at the typed and direct
boundaries. Every joint def must instantiate the shared group
parameters identically. A lone clause def over one member, an
incomplete or duplicated member coverage in the block, and
nested pattern splits over a mutual-group family reject by
name (`test_clause_ho_container_occurrences.nim`,
`test_clause_mutual_joint.nim`). The explicit-index spelling
`Pi(n: Nat, Tree[n] -> Nat)` -- explicit index or parameter
binders before the scrutinee, patterned with a wildcard or
variable in every clause -- lowers exactly like the
implicit-index form `Pi({n: Nat}, Tree[n] -> Nat)`, for single
and joint mutual clause defs and standalone `.ep` defs;
recursive calls carry the prefix arguments
(`test_clause_explicit_index.nim`). A generic clause definition
over a parameterized indexed family with a rest-argument callback
and an index-dependent result (`Tree[A, n] -> (A -> B) ->
Vec[B, n]`) compiles standalone as one Nim generic proc; the
leaf-count-indexed tree demo (`examples/indexed_tree/`,
`test_indexed_tree_demo.nim`) is the regression evidence. A fixed
literal index on a non-nullary constructor (`leaf : Tree A 1`)
still rejects at the `runtimeIndexedFamily` declaration; spell it
`suc zero`. Negative
higher-order and constructor-index group
occurrences fail closed by name,
as do mismatched parameter telescopes and non-uniform cross-family
parameter arguments
(`test_indexed_family_mutual_ho_occurrences.nim`,
`test_indexed_family_nested_containers.nim`,
`test_indexed_family_deep_containers.nim`,
`test_indexed_family_indirect_occurrences.nim`,
`test_indexed_family_container_ho_occurrences.nim`). A constructor payload whose type is another
declared family -- indexed, unindexed, or parameterized either
way, concretely instantiated (`PTree Nat`) included -- is an
ordinary payload field whose node both boundary validators and
the Value codec recurse into, evaluating its index from the outer
constructor's stored scalar binders, so a forged payload node
rejects instead of crossing trusted
(`test_indexed_family_unindexed_group_payload.nim`). A payload
family mapped by codec or opaque carrier keeps its own trust
boundary, and a standalone parameter-free unindexed family keeps
its opaque direct-entry transport (its typed and codec boundaries
validate).
Direct typed wrappers validate plain-`int` `Nat` arguments and results;
exported direct-representation procedures validate plain-`int` `Nat` and
Bool values before and after checked computation. `Nat` must be non-negative
and Bool must be encoded as `0` or `1`. Ordinary typed Bool wrappers use Nim
`bool`, which is canonical by construction. The indexed-family generated walk also descends through
supported `Vec`, `List`, and `Option` payloads (#734), composing scalar checks
with existing index, length, and constructor checks. Structurally mapped
record and Sigma fields also compose with those checks (#735); recursive mapped
records fail closed. Native Nim `bool` is constrained by its host type; direct
`Int` has no additional value-domain restriction. Opaque/custom codec
semantics and any unsupported nested host shape remain trusted.
Cross-family indexed payloads are supported, including unindexed CExpr fields
that contain `VExpr[n]`. Descriptor-driven folds support the accepted
constructor/method shapes; recursive IH child indices refer to a
constructor Nat binder or a literal zero/Bool child index, which the
fold validates against the literal descriptor index.
Unsupported payload or index forms fail with the constructor named in the
diagnostic. The logistic expression mapping uses `runtimeIndexedFamily`; the
legacy `runtimeCExpr(CExpr,VExpr)` form supports a `vLogSum(n:Nat,VExpr[n]):CExpr` leaf,
an optional recursive `cAdd(CExpr,CExpr):CExpr` node, an optional scalar
`cConst(Float):CExpr` leaf, and an optional mixed
`cScale(Float,CExpr):CExpr` node, using the recursive VExpr host type. Direct
construction, checked Value conversion, and its saturated index-independent
atomic-result fold validate tags, recursive children, and VExpr indices.
The logistic residual fold returns `Vec Float n`,
with each result checked against its index. Variable lookup, scalar Float
subtraction and multiplication, matrix-vector multiplication, softplus, and
optimizer behavior remain explicitly trusted Nim operations. Checked
same-index `vzipWith` now handles the paired vector traversal in generated
code, checking both sequence lengths before applying its element callback.
The logistic AST stores data as `Vec Float n`, using the same checked indexed
sequence representation directly without a host identity conversion.
Its length-dependent callback lowering is an internal codegen path; it does
not broaden the public runtime representation mapping for dependent callback
types. Softplus traversal and accumulation are checked, with stable scalar
softplus and floating addition as trusted Nim primitives and a trusted zero
seed. Additional CExpr constructors, proof families, and the complete logistic
optimizer/demo still lack a general typed representation. The runtime example
does not verify the remaining Nim operations' implementations. The target
contract and implementation sequence are in
[codegen coverage](codegen-coverage.md).

When strict codegen rejects a checked definition, the diagnostic now explains
that checking succeeded but no supported Nim runtime representation exists for
a callable proc, and points to `runtimeType`/`runtimeCodec`, `{.stagedType.}`,
or `compileTimeOnly(name)` as the relevant next step. Boundary failures that
know their signature position carry a stable `[runtime path: argN]` (or
`result`) suffix from the representation plan, the same at the typed and
direct boundaries; operation-lowering failures inside a body carry
`[runtime path: body]`, and Value-backend fallback reasons use the same
structured path/self-explaining fields in the codegen report. A reason
that already names the governing rule and the
working alternative (for example the array/seq conversion rule) is marked
self-explaining and does not gain the generic advice.

Eponym checks definitions at compile time. A checked definition is callable
from Nim only when its generated wrapper can convert arguments and results to
runtime values. Common runtime representations include:

- `Int`, `Nat`, and `Bool` (`Bool` requires `lib/bool.ep`);
- opaque Nim types registered with `runtimeType` or `runtimeCodec`;
- non-dependent `Sig` pairs, named records, and the standard `Vec`, `List`,
  and `Option` types.

Derived finite records with supported fields also compose as collection
elements in direct code generation. `runtimeDerive` supplies the ordered
checked field plan, so direct and typed boundaries recursively validate Nat
fields in `List[Record]`, `List[Option[Record]]`, and `Vec[Record, n]`. This
does not admit recursive records, dependent field layouts, or arbitrary Nim
objects; those remain fail-closed or require an explicit trusted codec. See
[`test_runtime_record_collections.nim`](../tests/test_runtime_record_collections.nim).

For `runtimeVector(Vec)`, the Nim representation follows the checked
definition's boundary shape and use of its length:

- At a first-order parameter, result, or `Sig` field, a literal length such
  as `Vec[Float, 3]` crosses as `array[3, float]`. A length binder used only
  in `Vec` indices and erased from the runtime body becomes a Nim
  `static[int]` parameter, so `Vec[Float, n]` crosses as
  `array[n, float]`.
- If the length binder is used as a runtime value, it remains an `int`
  parameter and the vector crosses as `seq[float]`. The generated entry
  check verifies that the sequence length matches the binder.
- Finite nested `Vec` types over scalar `Int`, `Bool`, or opaque host elements
  are supported as nested `seq`s when their dimensions are runtime values.
  Entry checks validate every vector length before the compiled body runs.
  A `Vec` may also use a non-dependent two-field `Sig` with scalar or opaque
  fields as its element type; the host shape is `seq[(repr[A], repr[B])]`.
  Its generated boundary validates the outer length and rechecks `Nat` fields
  in each tuple. Native `Bool` fields use Nim `bool`, which is canonical by
  construction. With `runtimeType(Bool, int)`, public wrappers expose `bool`
  and adapt fields to the direct representation's integer encoding; the
  exported direct-representation boundary rejects noncanonical values.
  The same non-dependent pair can be an `Option` element: its host shape is
  `Option[(repr[A], repr[B])]`, and boundary checks inspect the payload only
  when the option is `Some`. `runtimeType(Bool, int)` uses the typed wrapper's
  Bool conversion and validates canonical integer values at direct-repr
  boundaries.
  A non-dependent Sigma may also contain nested `Vec`s over scalar or opaque
  leaves; nested lengths and scalar guards are checked recursively. A
  dependent Sigma whose second component mentions the first only in `Vec`
  length indices the boundary can evaluate from it — Nat arithmetic
  (`suc`/`add`/`mul`) over a runtime `Nat` first component
  (`Sig(n: Nat, Vec[T, n])` crosses as `(int, seq[T])`), or over `Nat`
  leaves projected (`fst`/`snd`) from a Sigma first component
  (`Sig(q: Sig(Nat, Bool), Vec[T, fst q])` crosses as `((int, bool), seq[T])`)
  — and the boundary validates the first component itself recursively, then
  the Vec length against the projected leaf, at typed and direct entries.
  This composes through `Vec`/`Option` elements, nested dependent Sigma
  (`Sig(n, Sig(m, Vec[T, add(n, m)]))`), callbacks stored in or taking the
  pair, and Bool-as-int element adaptation. Construction follows the Sigma
  descriptor: with a literal first component, a literal-length `cons` chain
  in the second component builds the descriptor's `seq` (composing through
  `Option` and nested Sigma), while a non-dependent literal-length component
  keeps its `array`; an existing array/seq Vec value placed where the
  descriptor expects the other shape remains fail-closed by name, with no
  coercion inserted. The descriptor also reaches eliminator branch results:
  a dependent-Sigma component produced by `vecElim`/`listElim`/`optionElim`/
  `natElim`/`boolElim`/`eqElim` branches constructing literal-length `cons`
  chains builds the `seq`, a non-dependent component keeps the `array`, and
  a branch returning an existing value of the other shape (or an
  indexed-family fold whose methods cannot select the descriptor) fails
  closed by name. An eliminator fold length index over the bound
  value (`natElim`/`optionElim`/`listElim`/`vecElim` over a denoted
  container, `eqElim` base branch; motive not evaluated, so
  dependent/defined motives admit) admits and validates at both
  boundaries (see `test_eliminator_computed_indices.nim`,
  `test_eliminator_index_heads.nim`). Dependent Sigma whose length
  index would require a stored callback over the bound value,
  or with the bound value in another live position, remains
  fail-closed with a diagnostic naming the admitted shapes; a
  seq step mentioning the tail value in payload position and a
  compound scrutinee over denoted values admit
  (`test_indexed_family_payload_ctor_indices.nim`). The bound value may appear in an
  indexed-family index in the second component (#867) -- bare Bool,
  Nat arithmetic over a Nat first component, or fst/snd leaves of a
  Sigma first component -- validated against the first component at
  the boundary, mirroring the Vec length rule; dependent record
  fields admit the same indexed-family dependence on an earlier
  field. See
  `test_dependent_sigma_boundary.nim`, `test_option_sigma_composition.nim`,
  and `test_option_sigma_bool_int.nim` for Sigma coverage.
  See `tests/test_checked_vec_sigma.nim`,
  `tests/test_checked_vec_sigma_bool_int.nim`, and
  `tests/test_checked_nested_vec_sigma.nim` for checked computations and
  boundary validation.
- Nested function and callback positions do not use fixed arrays. The exact
  runtime callback shape `Pi(n: Nat, Pi(xs: Vec[Int,n], Vec[Int,n]))` is
  supported as a flattened Nim closure over `int` and `seq[int]`; each call
  checks nonnegative `n`, input length, and output length in the generated
  representation backend procedure. More generally, a callback whose signature mentions a
  `Vec` in a domain or result position (literal length, a preceding runtime
  length binder, an earlier callback domain, or a computed index —
  `suc`/`add`/`mul` arithmetic and `fst`/`snd` projections over denoted
  binders, a `boolElim` conditional over a denoted Bool binder, or a
  defined function applied to denoted binders, such as
  `Vec[Nat, double(n)]`; parenthesized and command spellings such as
  `Vec[Nat, (add n m)]` denote the same index) crosses
  `seq`-based behind
  a generated invocation adapter that validates every Vec argument and
  result length, and scalar element domains such as Bool-as-int, on each
  call; this composes through containers of callbacks and Bool element
  adaptation at the typed wrapper. Those checks establish shape only; the
  Nim callback's semantics and purity remain trusted. A first-order
  literal/static-length Vec value (an `array`) still cannot flow into a
  `seq`-based callback position without a coercion, and a callback length
  index mentioning a binder quantity inference erased (used only in
  types, so no host value denotes it) remains fail-closed with a
  diagnostic naming the fix — compute with the binder in the body, or
  use a literal or static length — as does a returned callback whose
  literal/static
  Vec domain would need the array formal. Adapting these crossings in the
  invocation adapter would copy the Vec (an O(n) conversion), which the
  boundary rules forbid — the Bool-as-int adapter is not a precedent,
  since it canonicalizes a scalar under an explicitly selected
  `runtimeType(Bool, int)` carrier mapping. The diagnostic names the
  rule and the alternative: denote the length at runtime (a length
  binder the body computes with) so the Vec crosses as `seq` on both
  sides, or build it with `cons` at the call site, which already
  selects the `seq` shape. See `test_vec_callback_signature.nim` and
  `test_array_seq_callback_mismatch.sh`. Registration follows the
  signature closure: a representable helper mentioned only in a
  definition's type (imported, never called in the body) is compiled
  and registered like a body callee, so boundary validation can
  compute a helper-defined length at the direct entry -- including a
  generic helper (`Vec[Bool, twice[Nat](n)]`), whose bracket type
  arguments are not runtime arguments of its compiled proc -- the one
  Vec-length validation authority; the typed wrapper's elementwise
  conversion does not re-check the length, and wrong lengths reject
  there via the direct entry's raise. A converting element inside a
  literal/static-length Vec array (e.g. `Vec[Bool, 3]` as
  `array[3, bool]` against the direct `array[3, int]`) adapts
  elementwise into an array of the same static length, like the
  `seq` case; identity-layout containers pass through without a
  rebuild and are validated by the direct entry. See
  `test_identity_container_rebuild.nim`. Direct-entry validation runs
  a position's Vec length checks before its scalar domain checks, so
  a value violating both reports the length mismatch; see
  `test_boundary_validation_precedence.nim`. Where the typed
  wrapper itself discharges the checks -- a Bool argument leaf
  converted `bool -> 0/1` under `runtimeType(Bool, int)` is
  canonical by construction, and the indexed-family guard walk
  validates every indexed argument and result position -- the
  typed wrapper may call the definition's private body entry,
  which omits every boundary check, when that discharged every
  obligation in the signature. Checked-body call sites always select the body entry:
  values inside checked code are canonical, so internal calls do
  not re-validate (a record projection call previously re-scanned
  the whole record). The body entry is a private genSym proc
  threaded through the cross-block registry; importing Nim code
  can call only the checked representation entry, which retains
  every check. See `test_checked_entry_body_split.nim`,
  `test_record_validation_authority.nim`,
  `test_indexed_family_validation_authority.nim`,
  `test_crossblock_body_entry.nim`, and
  `test_checked_body_visibility.sh`.
  Registration likewise
  applies when an earlier block exported the helper and a later
  block mentions it only in a signature. See
  `test_signature_closure_registration.nim`.
  `vecElim` results are also sequence-based, including when the surrounding
  type has a literal length. These paths do not get implicit array/sequence
  coercions.

The representation is therefore predictable from the boundary position,
whether the length is available statically, and whether the body computes
with that length. `{.boundaryPreview.}` prints the actual generated Nim
signature, runtime length checks, and per-position plan facts (trust
class, boundary conversion, admitted capabilities) for a definition, so
the selected `array` or `seq` can be inspected at each representable
first-order boundary position. Unsupported positions report their fallback reason instead of
claiming a Nim representation.
Values crossing a fixed-array postulate boundary must use the declared array
type; the host procedure is called directly. There are no O(n)
sequence/array conversions at any boundary.

`vecElim` remains variable-length code: its literal-Vec results stay `seq`
and cannot cross as arrays. A standalone `vecnil` in a position whose
descriptor is `array[0, T]` (a literal-length result or Sigma component)
builds that array; elsewhere it builds a `seq`. Nested
function types/callbacks remain seq-based. Collection elements beyond finite
nested `Vec` types over supported scalar or opaque leaves and the two-field
Sigma slices described above remain outside this representation
fragment. A scalar/opaque two-field Sigma is supported as an element of either a
dynamic `Vec` or `List`; nested `Vec` fields inside the `Vec` case are also
supported. `Bool -> int` fields are adapted through both aggregate boundaries,
with an O(n) conversion when crossing a dynamic `List` wrapper.

The `vecElim`/`listElim` repr lowering skips construction of each `seq`
suffix when the cons-case body does not use its tail binder; this keeps
ordinary sum, length, and similar folds linear. A body that inspects the
tail only as an eliminator scrutinee binds a zero-copy suffix window
(`EponymSeqView`, a borrowed pointer window that never crosses a host
boundary or escapes the fold step) instead of copying the suffix per
step, and a pure cons body using neither accumulator nor tail compiles
to the outermost step alone, so adjacent-head inspection is linear.
Tail uses that need the `seq` carrier -- escaping in a result, passing
to a defined function or callback, capture by a lambda, function-valued
folds -- still materialize the suffix per step and can make such folds
quadratic. Evidence: `tests/test_vec_tail_view.nim`; costs in
`docs/boundary-costs.md`.

Variable-length `Vec` construction inside a compiled body (cons chains,
`vecElim` cons branches, and folds that produce a variable-length result) is
still sequence-based in this step. No sequence/array coercion is inserted at
the boundary; use a host array-producing postulate or a fixed literal length
until the construction backend is implemented. Pure length binders on
first-order definitions are supported as Nim `static[int]` generic
parameters; host-bound postulate forwarders still follow the host procedure's
declared sequence/array type. A generic definition may call another generic
definition with the same length; a length binder used as a runtime value
stays a runtime parameter with the sequence representation and its entry
length check.
Standalone generic definitions whose bodies the direct representation backend
can lower with the type parameters abstract are emitted as one Nim generic
proc with type parameters, and Nim call sites instantiate it (#866). This
includes pure Vec length binders when the direct proc and typed wrapper share
an `array[n, T]` signature, a higher-order helper that applies its callback
(`f x`) when the callback's argument and result types have direct
representations, and transport/projection, pair construction, and
container eliminators over abstract types (pair swap, `Option` map,
composition). The static length is inferred from the array type; no
sequence/array conversion is inserted. A type parameter that appears in no
compiled signature position and not in the body (phantom, or its only
argument erased) is dropped from the direct proc -- Nim cannot
instantiate a parameter no call mentions -- while the typed wrapper
keeps the checked interface; a parameter mentioned only in the body
stays a generic parameter of the direct proc and admits standalone
with explicit instantiation (`ghide[int, string](x)`), the typed
wrapper passing its own parameters explicitly, checked callers still
specializing (`tests/test_generic_body_only_type_param.nim`). Equality
elimination over a generic type parameter admits standalone for a
block-local or imported definition: the proof
is erased and the base value passes through at the abstract carrier,
including dependent motive results such as `Vec[A, i]`
(`tests/test_generic_eqelim.nim`). A generic joint/mutual
definition over a parameterized mutual group likewise admits
standalone, clause or eliminator form, including motive results
mentioning the parameter (rest argument `A -> A`, dependent
`Vec[A, n]`) and container-of-higher-order fields, with
wrong-index produced nodes rejected at typed and direct
boundaries (`tests/test_generic_group_fold.nim`). Checked call sites inside
Eponym still specialize the generic body, preserving concrete scalar
validation at the caller's boundary. A definition explicitly requested
through `runtimeValue(name)` keeps its typed wrapper on the existing
Value-backed, sequence-based path. For generic bodies outside that
lowerable fragment, call-site specialization remains the fallback; never
silent boxing. Indexed families remain unsupported by this
representation backend.
Vectors and lists of mapped opaque scalar values work when their element type
has a codec. Lists, options, and other composite collection elements remain
outside the direct representation backend when their elements are not otherwise
supported. Dynamic generic value
binders also support `Vec`, non-dependent `Sig`, `List`, and `Option` when the
corresponding codecs are registered.
For a Nat index known at runtime, pass it as an ordinary function argument
(`proc get(n: Nat, values: Vec[Int, n]): ...`). The representation backend
checks the sequence length against that argument. An erased generic index
requires runtime-computed type structure, which strict codegen does not
support. `runtimeValue`-generated dynamic siblings and raw `RuntimeValue`
wrappers are rejected inside `eponymBlock`.

Bound host postulates may now have leading dependent `Nat`, `Int`, or `Bool`
index binders when those binders are used by later indexed arguments. The
bindPostulate adapter drops those index values at the host-procedure boundary,
while retaining them for dependent codec checks; for example,
`Pi(n: Nat, Vec[Float, n] -> Float)` binds to a host procedure taking only
`seq[float]`. The index binder must be dependency-visible in the checked type;
an independent primitive argument remains an ordinary host argument. Raw
`bindPostulateValue` adapters remain the escape hatch for contracts whose host
implementation needs to inspect every runtime Value, and arbitrary computed
type-level Nim structure remains unsupported.

Dependent Sigma binders and results are supported only when their components
have representations the backend can select while erasing the dependent
index; when no direct representation exists, the containing runtime
definition is a compile-time error. A checked but intentionally non-runtime
proof can use `compileTimeOnly(name)`. That marker does not make a runtime
codec or Value wrapper available.

A runtime definition may still accept an unmapped proof type through a
quantity-zero binder: the generated Nim wrapper omits that parameter before
host type mapping, and compiled calls use an inert unit witness for erasure.
A live proof binder still needs a runtime representation and is rejected when
none is declared.

Other types can still be checked by Eponym but may have no representation-backend
runtime form. A runtime definition using one is rejected; use a supported
`runtimeType` mapping or mark a proof-only definition with
`compileTimeOnly(name)`. Some dependent records and pairs need explicit
opt-ins such as `runtimeRecordTrusted` or `runtimePairTrusted`; these check
field representations but trust relationships the selected field codecs
cannot check. Generic binders over dependent records need no opt-in when earlier
fields are `Nat` and every use in later fields is checked by a structural codec,
such as a Vec length check. Other dependent record shapes can use
`runtimeRecordTrusted(Record)` to enable typed dynamic wrappers; registered
field codecs still enforce the constraints they represent. `RuntimeVariant`
preserves constructor identity and raw payload `Value`s,
while checking family membership, constructor arity, and spine shape. Encoding
validates each payload against the constructor's checked Pi domain, including
dependent domains that use earlier fields. Decoded payloads remain raw values
for callers to decode.
Imported `.ep` definitions can get typed wrappers when their Pi signature is
within the reconstruction subset, including `Univ` type parameters and
callback arrows with closure types and codec-supported leaves. Callback
arguments and results may depend on earlier outer parameters or earlier
callback arguments when their types have supported codecs. For example,
`(length: Nat, values: Vec[Int, length]) -> Vec[Int, length]` checks vector
lengths on callback input and output. Other dependent callback shapes without
supported Nim codecs and other unsupported imported signatures use the raw
`Value` interface, which checks argument count while callers supply well-typed
values. Imported checked bodies can call postulates bound in the same block.

In a strict `eponymBlock`, a definition whose checked body returns a Pi-valued
function can expose it as a Nim `{.closure.}` when its flattened argument and
result types match the representation backend. The generated wrapper captures
the arguments supplied at the outer boundary and applies them when the Nim
closure is called. Quantity-0 closure domains, dependent live-index shapes, and
other Pi domains outside the representation fragment remain unsupported.

Generic type parameters can pass values through as opaque host values when
their wrapper shape is supported; Eponym does not inspect the host
representation. Structural and indexed values need codecs to inspect their
shape. Runtime evaluation of type and index expressions supports a subset;
arbitrary type-level Nim computation and every possible Eponym index
expression are not supported by generated codecs.

### Interpreter-free generated wrappers

Every `eponymBlock` requires the representation backend for its runtime
closure: macro expansion fails unless each runtime definition and call is
compiled to direct Nim representation code and its typed wrapper is direct
too. Unsupported definitions never fall back to the interpreter or `Value`
runtime. `requireCompiled()` remains accepted as a redundant compatibility
marker. When no typed wrapper can be emitted for a definition, the
diagnostic names the rejected position and shape (parameter or result,
the offending type, and why it has no runtime representation) rather
than reporting a bare wrapper failure. The backend supports
`int`, `seq[element]` (`Vec`/`List`), and `Option[element]` representations
for scalar int and opaque host elements, plus —
since #401 — opaque identity representations and dependent `Sig` tuples:

```nim
eponymBlock:
  import "lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeVector(Vec)
  proc doubleVector(n: Nat, values: Vec[Int, n]): Vec[Int, n] = ...
```

`List[Option[Nat]]` is also supported as `seq[Option[int]]`; generated
boundaries recursively reject negative Nat payloads inside `some`. The strict
fixture covers both `listElim` and malformed host values:
[`test_list_option_composition.nim`](../tests/test_list_option_composition.nim).
Further finite List/Option nests, including `List[List[Nat]]`,
`Option[List[Nat]]`, and nondependent products containing those structures,
are covered by
[`test_nested_list_option_composition.nim`](../tests/test_nested_list_option_composition.nim).
The List representation also accepts already-supported nondependent Pi
closures, such as `List[Pi(Nat, Nat)]`. Nim closure values cross the typed
wrapper and a checked Eponym `lam` can be built into the List and called by
`listElim`; see
[`test_list_callable_composition.nim`](../tests/test_list_callable_composition.nim).
The same nondependent callable shape is supported as a `Vec` element, such as
`Vec[Pi(Nat, Nat), n]`; a checked `lam` can be stored and invoked by `vecElim`,
and Nim closures that capture host values cross the typed boundary. See
[`test_vec_callable_composition.nim`](../tests/test_vec_callable_composition.nim).
It is also supported as an `Option` payload, `Option[Pi(Nat, Nat)]`; typed and
direct wrappers preserve `none`/`some`, checked lambdas can be stored and
invoked by `optionElim`, and host closures can cross the boundary. See
[`test_option_callable_composition.nim`](../tests/test_option_callable_composition.nim).
These callable Option payloads also compose as List elements: typed and direct
wrappers preserve lists of absent or present callbacks, and a checked lambda
can be called through `listElim` and `optionElim`. See
[`test_list_option_callable_composition.nim`](../tests/test_list_option_callable_composition.nim).
Callbacks in a List may also return `Option[List[Nat]]`; both typed and direct
wrappers validate the nested result, including rejecting a negative Nat. This
tested signature is covered by
[`test_list_callback_nested_result.nim`](../tests/test_list_callback_nested_result.nim).
The callback's Nim body and effects remain trusted. One dependent-Vec callback
shape, `Pi(n: Nat, Pi(xs: Vec[Nat, n], Vec[Nat, n]))`, is also supported as an
`Option` payload: the invocation adapter checks the input and result lengths
against `n` on every call. See
[`test_dependent_callable_composition.nim`](../tests/test_dependent_callable_composition.nim).
General dependent callable signatures admit (#868): the codomain may
mention the bound value in Vec length / indexed-family indices computed
by Nat arithmetic, `not`, a boolElim conditional, or an eliminator
fold (`natElim`/`optionElim`/`listElim`/`vecElim`/`eqElim`, motive
not evaluated) over a denoted binder (or fst/snd leaves of a Sigma
binder) -- dependent
later domains with scalar results (`Pi(n, Pi(xs: Vec[Nat, n], Nat))`),
dependent results (`Pi(n, Vec[Nat, n])`, Sigma results), and Pi
payloads in Vec/Option/Sigma, dependent Sigma/record-field callables,
and definitions returning a dependent Pi, in lambda form
(`lam(n: Nat) => f n`) and bare eta form (`= f`, or a definition
returned itself): binders the body does not consume with a spelled
lambda cross at runtime rather than as `static[int]` length
parameters, so the eta-expanded closure validates like the lambda
form. The invocation
adapter validates every dependent index per call against the actual
argument. List-of-dependent-callback in one block remains blocked by
qualified imports (#898, the List/Vec `nil`/`cons` collision); plain
Pi payloads in List admit. A signature-side runtime function binder with a
fully applied, explicit Nat-only telescope can determine a later Vec length
(`Vec[Bool, f n]`, or curried `Vec[Bool, f n m]` for
`f: Nat -> Nat -> Nat`); the typed index plan resolves that callable through
the binder map, and the callback adapter validates its Nat inputs and result.
Callable domains/results outside that bounded form remain unsupported. The same
eliminator-fold index language serves dependent Sigma lengths,
dependent record fields, and signature-side indexed-family indices
(Nat- and Bool-result folds), validated at typed and direct
boundaries; see
[`test_eliminator_computed_indices.nim`](../tests/test_eliminator_computed_indices.nim)
and [`test_eliminator_index_heads.nim`](../tests/test_eliminator_index_heads.nim). See
[`test_dependent_callable_signatures.nim`](../tests/test_dependent_callable_signatures.nim).
A bare or partially-applied constructor at a position with a known expected
function representation eta-expands into a typed closure over the saturated
constructor: `suc` can be passed to `map`, `cons Nat x` can await its tail,
constructors can be stored as List/Option callable elements, and a definition
can return `suc`. The saturated constructor keeps its validation (the
eta-expanded `suc` is the checked successor, rejecting negative and
overflowing host values). A constructor value in a position without an
expected function type (an unannotated `let` or beta-reduced body) remains
outside the fragment. A bare constructor missing its erased type argument
(`some`/`cons` with no bracket argument) instantiates that argument from
the expected type in checking position, as does a bare generic definition
(`map`); a genuinely polymorphic expectation keeps the uninstantiated term,
and a shape whose expected type does not determine the argument rejects
naming the missing argument. A bracket application at a function-typed
argument position (`applyM(map[Nat, Nat], xs)`) is consumed there like any
other grouped argument. See
[`test_ctor_function_value.nim`](../tests/test_ctor_function_value.nim) and
[`test_bare_ctor_bracket_arg.nim`](../tests/test_bare_ctor_bracket_arg.nim).
The same eta-expansion covers bare and partially-applied definitions at
expected function positions, in particular an inline generic helper with
only its type arguments supplied (`map[Nat, Nat]` as a definition body)
and a partially-applied generic (`map[Nat, Nat](suc)` awaiting its list)
returned from a closure, stored as a List/Option callable element, or
passed at a function-typed argument, provided the remaining telescope is
exactly the expected runtime domains; a remaining erased binder that the
expected type cannot fill keeps the existing diagnostic. Validation of
the saturated application is preserved at both boundaries. See
[`test_generic_helper_eta.nim`](../tests/test_generic_helper_eta.nim).
With `runtimeType(Bool, int)`, a callback whose argument or result mentions
Bool adapts across the typed (`bool`) and direct (`int`) boundary the same
way data payloads do: the typed wrapper wraps the host closure, converting
arguments against the callable's direction and the result with it,
recursively through Sigma/List/Option components. This applies to callbacks
passed as arguments, stored in products or lists, and returned by a
definition (including a partially-applied definition returning a callback).
The direct boundary still rejects a host callback returning a noncanonical
Bool encoding. The dependent Vec callback
(`Pi(k: Nat, Pi(xs: Vec[A, k], Vec[B, k]))`) is claimed by this same
plan: its Vec positions record their length obligation against the
callback's own binder, and length validation stays with the direct
entry's invocation adapter, so a converting element inside the
dependent telescope adapts in argument, Sigma/container, and returned
positions instead of rejecting the definition at the typed boundary.
See
[`test_callback_bool_int_adaptation.nim`](../tests/test_callback_bool_int_adaptation.nim).
The typed, dynamic, and runtimeValue wrappers' surface spellings
for data positions (the `bool`
above, `array[n, T]` vs `seq[T]` for literal-length `Vec`, Sigma host
tuples, container and codec/opaque carriers) and for arrow/Pi
 callback positions (the plan records Pi binder names; anonymous
 binders spell `runtimeCallbackArg<i>`, so `Pi(_: A, B)` -- the same
checked term as `A -> B` -- spells its binder that way rather than
`_`) are derived from the
direct representation plan when it aligns with the source telescope,
not re-decided from the surface syntax; a position written as a Nim
proc type (its pragmas and parameter grouping are surface facts) still
spells from the surface. Typed first-order symbolic arrays use the
source binder name recorded on the plan node when the wrapper declares
it as static, and the adapter rebuild's output array length is that
same recorded name (the surface length is carrier validation only: it
must agree with the recorded name). An ordinary runtime binder that
only appears in Vec length positions compiled as a static parameter,
so the plan cannot spell it in the wrapper and the boundary rejects
by name -- declare it with square brackets or use it computationally
so it stays a runtime `seq` length.
The dynamic and
runtimeValue wrappers take the seq discipline throughout, and
their generic-binder formals keep the recorded binder
classification's spellings (the plan has no generic-binder
position). See
[`test_surface_type_from_plan.nim`](../tests/test_surface_type_from_plan.nim)
and
[`test_wrapper_spelling_from_plan.nim`](../tests/test_wrapper_spelling_from_plan.nim).
The typed wrapper's adapter decisions (identity collapse, Bool
conversion, container rebuild, callback wrapping) likewise derive
from the plan nodes rather than re-walking the surface shapes; a
callable with no component conversion crosses unwrapped even when
it carries a validation obligation, which the direct entry's
invocation adapter discharges. See
[`test_adapter_plan_from_plan.nim`](../tests/test_adapter_plan_from_plan.nim).
More generally, plain-int scalar domains — `Nat` nonnegativity and
Bool-as-int canonicality, the only carriers with a domain restriction
(`Int` is unrestricted; `Float`/`String`/`Char` and user opaque mappings
are identity representations with no canonical form to check) — validate
through Pi as they do through Sigma/List/Option/Vec payloads and postulate
forwarders: any callback whose signature mentions such a domain, wherever
the callable sits (argument, product/list/option element, definition
result, nested callback), crosses behind an invocation adapter that
validates its arguments and result on each call. A noncanonical Bool
consumed internally (by `boolElim`, another callback, or a container
projection) and a checked lambda called by host code with a negative `Nat`
are rejected, not only values that flow to the definition's exit. See
[`test_callback_scalar_validation.nim`](../tests/test_callback_scalar_validation.nim).
Both boundaries consult one shared plan predicate for whether a
position contains such a callback, derived from the descriptor's
recorded validation capability.
Curried callback telescopes (`Bool -> Bool -> Bool`) and parenthesized
higher-order arguments (`(Bool -> Bool) -> Bool`) adapt the same way: the
wrapper reads an unparenthesized arrow chain as Eponym's right-associative
telescope, matching the flattened closure ABI, while a parenthesized operand
stays a single callable argument. The same reading applies wherever a
surface arrow type is walked: reified runtime witness types (a generic
value binder annotated `Nat -> Nat -> Nat` validates a checked curried
value, and `(Nat -> Nat) -> Nat` stays higher-order) and curried
`bindPostulatePair` postulates. See
[`test_curried_callback_adaptation.nim`](../tests/test_curried_callback_adaptation.nim)
and `test_runtime_value_bridge.nim`.
One allocation exception to the conversion-closure shape: a scalar
Bool-as-int callback argument (Bool/Nat/Int/unit leaves) that the
checked body only invokes crosses the typed wrapper unwrapped,
through a private surface-callback entry that takes the callback at
its surface spelling and inlines the leaf conversions (and the
Nat-result validation) at each invoke site. An escaping callback, a
callback passed on to another definition, or a container/nested
callback leaf keeps the conversion closure and its per-crossing
environment allocation. See
[`test_bool_callback_surface_entry.nim`](../tests/test_bool_callback_surface_entry.nim).
A checked lambda passed to a higher-order callback binder compiles at the
binder domain's closure representation: `g(lam(x: Nat) => suc(x))` where
`g: (Nat -> Nat) -> Nat` is a definition parameter, and likewise for
closure/beta/let binders, eliminator case elements, and callbacks projected
from a pair. Curried callback binders take the lambda at the matching
domain, and a partially-applied callback binder eta-expands over the
remaining domains. Doubly and triply higher-order parameters
(`((Nat -> Nat) -> Nat) -> Nat`, arrow- or Pi-spelled, including
Bool-as-int positions) elaborate and compile the same way, and a doubly
higher-order generic witness type validates a checked value of exactly
that shape. See
[`test_lambda_callback_arg.nim`](../tests/test_lambda_callback_arg.nim)
and `test_runtime_value_bridge.nim`.
The same Option representation can be used as a Vec element, including
`Vec[Option[Sig(Nat, Bool)], n]`; generated boundaries validate nested scalar
payloads. See
[`test_vec_option_composition.nim`](../tests/test_vec_option_composition.nim).
This does not imply that arbitrary nested collection or dependent payload
compositions are representable.

A concrete `runtimeType` mapping whose Nim type is not `int` becomes an
identity representation: the compiled proc takes and returns the declared
host type directly, with no conversion. A type with a `runtimeCodec` enters the representation plan the same way,
as its declared host carrier: checked code transports the carrier (in
data, container, Sigma, and callback positions) but cannot inspect it --
constructors and eliminators of the family stay outside the fragment and
reject by name -- and the encoder/decoder pair remains the trusted
correspondence at the Value boundary, including dependent-index checks
there. The boundary preview records such a position as
`trust=codec conversion=adapting`. A callback over codec leaves alone
crosses unadapted (checked code cannot observe the carrier, so there is
no validation obligation to wrap); a callback also mentioning a
validating scalar wraps for that scalar. See
[`test_codec_plan_position.nim`](../tests/test_codec_plan_position.nim).
A mapped record -- plain `runtimeType` or `runtimeRecordTrusted` --
enters the plan structurally: fields are planned in declared order and
the boundary validates each field against the earlier ones, so a
dependent field (`values: Vec[Nat, length]` after `length: Nat`)
crosses typed and direct wrappers as its declared host object/tuple
with the Vec length checked against the earlier field's value,
composing through containers and callbacks. Admission mirrors
dependent Sigma: every live mention of an earlier field must be a Vec
length index computable by Nat arithmetic over that field (bare Nat,
or `fst`/`snd` projections of a Sigma field); dependence in any other
position fails closed by name, naming the codec/trust route. For a
`runtimeRecordTrusted` mapping the plan discharges the field
obligations it can check and the trust opt-in covers the remaining
relationships. See
[`test_dependent_record_fields.nim`](../tests/test_dependent_record_fields.nim).
Each field's host carrier is recorded from its field plan node
(Bool-as-int fields carry `int`, dependent `Vec[Bool, length]`
fields `seq[int]`, indexed-family fields the node layout), and
admission, diagnostics, and the Value codec read that record
rather than re-spelling the field from its surface type; the
codec converts the canonical int carrier with validation, so a
noncanonical Bool field rejects there as at the typed and direct
boundaries. See
[`test_record_field_host_types.nim`](../tests/test_record_field_host_types.nim).
An applied family with such a mapping
(`Chan s`, `AcceptMsg n`) denotes the one declared host type for every index
tuple — the indices are dropped from the host signature, exactly as
`Vec A n` maps to one `seq[element]`. Declaring one host type for a whole family
asserts the host layout is index-independent; the checker cannot verify host
layout, so this is trusted (see the trust model). A dependent
`Sig(x: A, B)` over representable components maps to the host tuple of the
components; the second component's representation is selected with its
index-dependence erased, which is sound precisely for index-independent
mappings. A `Vec` length index mentioning the bound Sigma value is rejected
rather than silently erased.

An index may be erased beneath a plain opaque family mapping when its host
representation is index-independent. For example, a nominal family
`Qty : Vec Int 3 -> Univ` can keep dimensions in checked types while
`runtimeType(Qty, float64)` gives every quantity the same host representation.
A dependent `Sig(d: Vec Int 3, Qty d)` can then cross the boundary as a pair
of a dimension sequence and a `float64`. The checker preserves and compares
the Eponym indices; it cannot prove that the host magnitude corresponds to
the dimension returned beside it. `bindPostulatePair` makes that adapter
contract trusted, as it is for other opaque indexed families.

In the units example, parsing and scalar quantity arithmetic are host
bindings. Their Eponym signatures are checked, but the parser and numeric
callbacks must honor those signatures. Pointwise dimension
addition/subtraction and `scaleDim` are checked Eponym Vec code; representation
codegen compiles Sigma pairs used to unpack the fixed three-coordinate vectors.
The runtime power result shares the input quantity's opaque `float64`
representation.

Postulates bound with `bindPostulate` / `bindPostulatePair[Trusted]` whose
types are fully representable get direct-call forwarders, so compiled bodies
never route postulate calls through the interpreter. The forwarder validates
its arguments and result like a definition boundary: scalar domains and
indexed-family stored indices (bare, in containers, dependent on earlier
value binders) reject before the host runs and before a forged host result
reaches checked code (#867). Vec lengths and indices mentioning a dropped
index binder have no denotation in the host ABI, so those defer as an erased
binder defers at the direct entry; the descriptor walk still checks tag and
payloads. See
[`test_indexed_family_postulate_forwarder.nim`](../tests/test_indexed_family_postulate_forwarder.nim). Definitions referenced
only from type positions — for example `Session`-valued protocol constructors
consumed solely as `Chan` indices — are classified compile-time-only and
excluded from the runtime closure; they get no Nim wrapper, since no Nim proc
could take or return their unrepresentable types. `compileTimeOnly(name)`
explicitly marks a checked definition intended only for elaboration or proof
normalization. Such definitions get an error wrapper at the Nim boundary, and
the macro rejects any runtime definition that calls one. An unrepresentable
definition that is neither type-level nor explicitly marked compile-time-only
(for example a higher-order runtime argument or a definition referenced from
nowhere) is rejected with its representation reason instead of being silently
dropped. The codegen
report (`-d:eponymCodegenReport`) names each definition's backend and
why the representation backend did or did not apply.

The strict wrapper uses no `Value` runtime and rejects dynamic `runtimeValue`
entrypoints. A regression inspects the compiled artifact and confirms it has
no interpreter symbols. This guarantee applies to every `eponymBlock`.
Runtime startup can still elaborate globals; generated `Value`s retain
approximate syntax trees. Imported `.ep`
definitions are included through their transitive call closure when the
representation backend can compile them; unsupported imported code is rejected.
For an indexed `Vec`, an index that exists only in an erased binder cannot be
checked by the representation backend and causes a compile-time error.

When several `eponymBlock`s in one Nim module import the same `.ep` file,
the first block to expand publishes its compiled import-origin definitions
into a compile-time registry, and later blocks call those already-emitted
procs directly instead of re-emitting them (emitted proc names are
deterministic, so re-emission would be a redefinition error). Exports flow
in source order, so the exporting block must come first in the file. The
Value backend reuses unconditionally; the representation backend reuses only when
the importing block computes the same representation signature, and only
when the definition's transitive closure references no postulate bound in
the exporting block — otherwise the later block would silently inherit the
earlier block's host implementation. The codegen report
(`-d:eponymCodegenReport`) names reused definitions and their origin.

### Derived representation mappings (#402)

Representation mappings can be *derived* from the checked type structure
instead of declared by hand (`src/eponym/derive_repr.nim`). Derivation walks
the elaborated `Term` and synthesizes the host layout: products (records /
`Sig`) become host tuples, `data` families become tagged variants with
per-constructor payloads, quantity-0 binders are erased, and hand-written
`runtimeType`/`runtimeVector`/`runtimeOption` mappings are the base cases
(the analogue of hand-written `given`s in Scala 3 derivation). The derived
registration is structurally identical to the hand-written declaration it
replaces, and boundary codecs are generated componentwise, with vector
lengths over bound indices becoming codec *factories*
(`Π (idx : I) -> Codec (T idx)`; the O(1) length check is the boundary
obligation). Derivation fails loudly, naming the field and the reason, for:
leaves with no mapping, type- or function-typed fields (no honest runtime
representation exists), genuinely indexed families, and components whose
representation *kind* depends on a bound value.

Manual-only (not derivable): `runtimeOption` (traversal not landed yet), and
opaque host codecs for non-structural representations. Postulate/opaque
families are derivable with the host type declared: the block form is
`runtimeDerive(EponymType)` (issue #402, slice 3) or
`runtimeDerive(EponymType, HostType)` (slice 4) for opaque families whose
host type derivation cannot invent — derivation verifies the family is
genuinely opaque (no data constructors, not a record, type `Univ` or a
Pi-chain over `Univ`; a derivable structure is a compile error directing
at the one-arg form) and registers exactly what the hand-written
`runtimeType(EponymType, HostType)` produces. The Paxos block's
`Chan`/`Promise`/`AcceptMsg` mappings are derived this way. The
block form runs the same
derivation inside `eponymBlock`, registers the mapping alongside the manual
declarations, and emits the generated encoder/decoder procs with the block's
wrappers. Derived products register as `isRuntimeCodec` mappings (the
generated procs are the codec); derived variants register as
`isRuntimeVariant` (the existing structural conversion applies, no emission);
atoms and vectors register exactly as their manual counterparts. Products
with index-dependent vector components get the codec factory plus thin
`Encode`/`Decode` adapters that read each length index from the host tuple
field (encode) or the value's corresponding component (decode). Vector
lengths must be a single bound field or a literal — computed indices are a
compile-time error, as are duplicate declarations and derivations naming a
type with a manual mapping. `Int`/`Nat`/`Bool` are primitive base cases (no
manual declaration needed); canonical `Nat`/`Bool` use the `natToValue` /
`boolToValue` converters, matching the wrapper layer.

### Compile-time performance

Eponym checks embedded definitions during Nim compilation, so elaborator and
kernel changes affect build time. The CI benchmark compares `dependent_indices`,
the checked Paxos example, and `lib/nat_lemmas.ep` against the pull request's
target commit on the same Nim 2.2.12 runner. It reports median wall time per
corpus and flags growth above both 30% and 0.5 seconds. Smaller changes remain
visible in the report without failing CI. The lemma corpus uses a larger Nim
VM loop limit because it exceeds Nim's default; the benchmark includes that
limit in its recorded corpus definition. A first macOS 14.5 arm64 reference is
checked in at `bench/compile_time_reference.json`; CI comparisons use the PR
target on the same runner instead of comparing its absolute times with this
machine-specific snapshot.

These are regression guardrails, not promises of a fixed compile time across
machines. Existing profiles show evaluation dominates numeral-heavy checking,
while evidence-heavy arithmetic spends most of its time in the bare-core
evidence check. Preserve the kernel re-check: investigate phase costs and
optimize them without weakening the trusted boundary. If a feature warrants a
material compile-time increase, include the measured tradeoff and rationale in
its PR; change the budget only with that evidence.

The core QTT erasure pass (`eraseQ0Arguments`) replaces a checked quantity-0
application's argument with an inert unit witness, so the argument computation
is not evaluated. Public generated and interpreted runtime entrypoints both
apply erasure; the lower-level `evalWithBindings` evaluator can still evaluate
the unerased source. The type system does not track Nim effects or enforce
purity, so an operation that must run cannot be placed in a q0 argument.
Generated typed wrappers and compiled-proc computational
argument vectors omit quantity-0 values. A separate witness vector may carry a
q0 value only to instantiate a dependent runtime type, such as a Vec length;
the compiled body never receives it as a computational argument. The scalar
representation backend also omits q0 formals and local-call arguments.
Generated higher-order `Value` code represents q0 lambdas as nullary
closures; the interpreter keeps its unary representation. Differential tests
check that generated and interpreted runtime entrypoints erase q0 arguments
and run only the retained closure body. Erasure requires a closed, zonked term
whose function types can be recovered by the core inferencer.

For `eponymBlock`s without Eponym module imports, elaboration and parse errors
include the source filename, line, and column of the nearest Nim definition
body expression. Errors in imported `.ep` files report that file's path, line,
and column. The `eponym"..."` form reports positions within its Eponym string,
not Nim source expressions.

## Sheds expose semantic state in-process

The LSP can inspect a hole as a typed metavariable with a zonked goal,
structured binder context, and Pi binders. Hover uses this state. The
`.sheds.json` sidecar still stores rendered goal and context strings for the
cross-process presentation path; those strings are not parsed back into
terms. Refinement edits generated source and re-elaborates it. Draft text
in an `eponymBlock` shed is checked at macro time (issue #478): a draft
that checks fills the shed and the definition becomes ordinary; a
missing or failing draft leaves the definition use-gated — it elaborates,
but calling it (directly or through another compiled definition) is a
compile error naming the shed. A persisted semantic editing session
would need a versioned structural term codec and is not implemented.
Goal-directed Intro is available for leading Pi binders; it introduces one
binder per action.

VS Code uses client-selected, immutable Merkle proof states for all seven shed
actions: Intro, Construct, Apply, Rewrite, Refine, Give, and Case-split. Each
state-dependent query names a state ID and goal ID. The server evaluates the
action hypothetically, checks the generated proof state, and returns a
successor state and changed nodes. The client adopts the source text
explicitly, then `eponym/commit` records a fully checked root as the current
accepted state for that document. Commit status is in-memory for the LSP
process; it does not write the file. The client can switch roots and undo
locally without an LSP request before committing. Every open goal is
addressable by its stable goal ID, and
untouched sibling goals remain in successor states.

The LSP verifies node hashes and rechecks goal metadata against the checked
generated source. Its node cache is bounded by an LRU limit of 4096 nodes.
Eviction or server restart loses cache acceleration only; the client resends
missing nodes on demand. The cache is bounded by node count rather than bytes,
and nodes are not pinned during a request, so very large states may require
extra transfers. This changes transfer cost, not proof-state validity.

The editor keeps local parent/successor roots and action metadata. Undo and
Redo select roots locally; Redo can choose among branches. Writing a selected
state into the shared document is guarded by a compare against the editor text
and revision captured for that state. If intervening edits conflict, the
selected proof state remains available locally and the editor is left intact.
The extension does not save or compile after each transition; save the Nim
file to persist the source and regenerate its sidecar. A newly opened document
bootstraps from its saved source and sidecar. Session history is local to the
extension host and is cleared when the document closes or the host restarts.

Goal-directed Apply searches local hypotheses and checks their applications
against the goal. The VS Code picker is filterable; named global definitions
are not searched. Arguments fixed by the expected result are filled in, while
remaining arguments become typed sheds. Candidate discovery is bounded to
the hypotheses currently in scope and the unification the elaborator can
establish.

Goal-directed equality Rewrite uses in-scope proofs of the `Eq` family and
checks the generated eliminator transport before editing. It offers direction
and exact structural occurrence choices; definitional-but-not-structural
matches are not discovered. The `Eq`, `eqElim`, and `sym` definitions must be
in scope (for example, from `lib/eq.ep`). Goals whose motive cannot be rendered
in the current shed syntax are reported as unsupported.

Goal-directed Construct is available for datatype goals in a Nim shed. It
tries each constructor by elaborating an application with typed field holes
against the goal, then offers the constructors that check. Any unresolved
index constraints remain as ordinary field goals; feasibility is limited to
what the current elaborator can establish.

Case-splitting in a Nim shed supports parameterized and indexed datatype
families. It constructs a motive generalized over every index and carries
exact occurrences of actual index expressions from the goal into that motive.
For example, splitting `xs: Vec[Nat, suc(n)]` can generalize a target of type
`Vec[Nat, suc(n)]` to `Vec[Nat, i]` while preserving separate uses of `n` in
the outer context. The completed eliminator is re-elaborated before the splice
is returned. Parameters, index types, and targets must be renderable in the
supported Nim shed syntax.

Checked definitions can emit a runtime debug trace by importing
`lib/debug.ep` and binding its generic `debugEcho` postulate to
`debugEchoRuntimeValue` (or a custom `bindPostulateValue` adapter).
This route is currently exercised through the non-strict runtime
bridge; in a strict `eponymBlock` the representation adapter for such
an instantiation is not yet emitted correctly (#962), so the shape
below is not strict-usable until that is fixed. It returns
the value unchanged and prints its Eponym representation when the checked
wrapper runs. This is an explicit, trusted Nim effect; checking or compiling
the definition does not print. Opaque host payloads are shown only by Nim type
name. Every application of a `bindPostulateValue`-bound postulate inside a
compiled definition must instantiate the postulate's type arguments at
statically known types; the macro then emits one typed adapter per distinct
instantiation and routes each matching call site to a direct call of the host
procedure (no per-call bindings-table lookup, no per-argument application
fold — values in the Value backend need no codecs). A call site whose type
arguments are not statically known is a compile-time error rather than a
silent slow path. When every value argument and the result of an
instantiation denote the `int` representation (e.g. `debugEcho[Int]` with
`runtimeType(Int, int)` declared), the macro additionally emits a
representation-backend adapter with the representation signature
(`int -> int`): it encodes each argument, calls the Value-backend adapter,
and decodes the result, so representation-compiled callers never allocate
a `Value` and the adapter's signature contains no `RuntimeValue`.
Instantiations outside the int fragment keep the Value-backend adapter; their
representation-backend callers fall back to the Value backend as before.
Both adapters are emitted in strict `eponymBlock`s too (#962): they are
part of the representation-compiled body's direct call chain to the
explicitly bound host procedure, whose own signature is the raw
`(args, globals)` form. Without a representation mapping for the
instantiated type (e.g. no `runtimeType(Int, int)`), a strict block
still rejects the definition for having no representation.

A `runtimeCodec` mapping for an unindexed Eponym type can also supply the
runtime type witness and encoder/decoder for a generic type parameter. This
lets generic wrappers and callbacks process mapped values inside containers,
such as `Vec[Tree, n]` represented as `seq[seq[int]]`. Automatic structural witness derivation composes witnesses recursively
from registered leaves whose Nim carrier is unambiguous: Option, List,
and Sigma (named-tuple carrier) compositions of such leaves -- including
record, codec, and unindexed-family leaves -- validate and convert at
generic boundaries exactly as a manual `runtimeTypeWitness` declaration
would, with no declaration needed. Derivation is bounded (shape size at
most 4, at most 96 derived shapes, validation-bearing shapes first) and
never guesses: a carrier shared by two mappings (such as `int` for both
Nat and Bool-as-int) derives nothing, a derived carrier colliding with
an explicit witness or leaf carrier is dropped so explicit declarations
win, and Vec, indexed/parameterized families, Pi carriers, dependent
Sigma tails, and shapes past the bound keep opaque pass-through or the
explicit witness choice. A raw host value without a generated
codec still has no Eponym type witness.

For a closed structural type with an ambiguous Nim carrier, declare
`runtimeTypeWitness(EponymType, NimType)` to choose the correspondence
explicitly. For example, `Option[tuple[int, int]]` can be declared as
`Option[Sig(Nat, Bool)]`; the recursive codec and the direct compiled entry
point then validate nested Nat and Bool values after host mutation. The
declaration is a trusted correspondence, and is accepted only when the named
Eponym type has a supported recursive runtime codec. Duplicate mappings for
the same Nim carrier are rejected when a generic call tries to use them.
Generic values without a matching witness still pass as opaque host values;
they cannot be inspected as structured Eponym values.

Custom codecs for indexed families can also validate a dynamic generic value
against its full Eponym type, including its index. For example, a
`SizedTree[length]` codec rejects a value whose encoded tree length differs
from `length`.

Host code can build Pi and Sigma runtime type witnesses with
`runtimeArrowType`, `runtimeDependentArrowType`, `runtimeSigmaType`, and
`runtimeDependentSigmaType`; `validateRuntimeValueAgainstType` checks values
against them. `runtimeValueTypeOf(value, globals)` can infer types from runtime
syntax or checked globals, but not from opaque host values without a stored
witness. Generated wrappers can check named Pi domains and nested Sigma
fields indexed by earlier binders, such as `Sig(length: Nat, Vec[Int,
length])`. Broader dependent type expressions and arbitrary dependent generic
wrappers remain unsupported.

## Postulates connect checked code to host code

A `postulate` gives Eponym a typed operation to reason about. `bindPostulate`
connects it to a Nim procedure:

```nim
postulate(Channel, Univ)
runtimeType(Channel, ChannelHandle)
postulate(rotate, Channel -> Channel)
bindPostulate(rotate, rotateNim, Channel, Channel)
```

The binding applies to calls throughout this `eponymBlock`, including calls
from imported `.ep` definitions. Checked definitions use the postulate name;
they do not repeat the Nim implementation at each call site, and the generated
wrapper signature does not reveal which Nim procedure fulfills an internal
postulate. Keep the binding next to its postulate and review it as part of the
block's trusted code.

The Eponym checker verifies calls against `rotate`'s Eponym type. Nim checks
that `rotateNim` has the mapped Nim signature. Neither checker proves that
the Nim implementation behaves as promised, or that an opaque host value
satisfies a dependent index. Codecs, mappings, adapters, and their behavior
are trusted at that boundary.

Since issue #511, using a bare host identifier inside `eponymBlock` produces a
diagnostic naming this phase boundary instead of only a bare "unbound variable"
error. Declare a postulate and use `bindPostulate` to make the host procedure
available to checked Eponym code.

Since issue #513, a `var` declaration or assignment inside `eponymBlock`
likewise produces a diagnostic naming the phase boundary: the block body is
translated to an Eponym term, and Eponym terms have no mutable variables —
every binding is single-assignment. Use `let x = ... in ...` instead (an
update step becomes a new let-rebinding of `x`), express an updating loop as
an explicit recursive helper, or move the stateful code outside the block and
expose its result through a bound postulate.

Ordinary `bindPostulate` bindings expect Nim value parameters. When an
existing Nim adapter accepts a `var` parameter, use the explicit
`bindPostulateMutable` form. It decodes each argument into a mutable local,
calls the Nim procedure, and encodes its return value as the postulate result:

```nim
proc updateBufferNim(buffer: var seq[byte], amount: int): seq[byte] =
  buffer.add(byte(amount))
  buffer

eponymBlock:
  postulate(Buffer, Univ)
  runtimeType(Buffer, seq[byte])
  postulate(updateBuffer, Buffer -> Int -> Buffer)
  bindPostulateMutable(updateBuffer, updateBufferNim, Buffer, Int, Buffer)
  proc checkedUpdate(buffer: Buffer, amount: Int): Buffer =
    updateBuffer(buffer, amount)
```

The host procedure may take its buffer as `var seq[byte]` and return the
updated sequence. The adapter passes a decoded local as `var` and converts the
returned value back to Eponym; it does not pass the wrapper caller's Nim
variable itself by reference or transfer ownership. However, an opaque
mapping can be shallow or contain references, so mutation through shared
storage may still be visible to other Nim aliases. Eponym promises neither
isolation nor caller-variable mutation here. If you need caller-visible
mutation, keep that operation in ordinary Nim code and model the checked
result explicitly. Nim's
[`lent T`](https://nim-lang.org/docs/destructors.html#lent-type) is a borrowed
return type, not a parameter type; use an ordinary value parameter for a
read-only adapter. The adapter is trusted to preserve
the declared type and any indexed relationships, just like other bound
postulates.

Compile with `-d:eponymTrustReport` to print a per-`eponymBlock` inventory of
postulate adapters, opaque/custom runtime mappings, and dependent-pair or
record opt-ins, with the guarantee each leaves to the host. The report is
diagnostic text for code review, not a machine-readable API. The checked
`{.linear.}` annotation still applies only inside Eponym: the checker cannot
see two Nim references aliasing the same resource.

Nim proc values with supported codecs can cross as callback arguments;
noncapturing callbacks with the default `nimcall` convention are supported.
Callbacks returned to Nim must use `{.closure.}`, since checked functions can
capture runtime state. Definitions returning Pi-valued functions use a direct
representation wrapper when the flattened function shape is supported.
Eponym checks callback types, not Nim bodies or effects; after a closure crosses
to Nim, subsequent calls and their frequency are outside the checker.
Async values such as `Future[T]` may pass through as opaque mapped values;
Eponym does not await, observe failure, cancel, or track async effects. Nim
exceptions from adapters propagate unchanged to the caller.

Dynamic generic binders whose Eponym type is a Pi function also get a typed
Nim `{.closure.}` overload when all callback argument and result types have
codecs. Nim checks the proc signature, and the bridge checks the value against
the checked Pi type; the raw `RuntimeValue` overload remains available.
Supported Pi types can nest, so a callback may itself receive a callback or
return one. Dynamic Pi wrappers can also accept noncapturing `nimcall` or
`cdecl` procedures; Nim checks their concrete signatures at the call site.
Dependent callback indices also flow through argument and result codecs: a
callback taking `Nat` and `Vec[Int, length]` and returning
`Vec[Int, length]` checks both vector lengths. Explicitly mapped opaque types
can also serve as callback arguments or results. Computed indices such as
`add(left, right)` are checked too when the expression has a runtime codec.
Custom codecs for indexed families are checked against dependent callback
indices on both input and output.

## Static checks do not manage Nim resources

Linear and erased quantities apply to variables inside checked Eponym terms.
They do not inspect aliases or ownership in surrounding Nim code. For
example, Eponym can check that a modeled channel is consumed once, but it
cannot tell whether two Nim references alias the same socket.

Conditional usage is path-sensitive for Nim `if` expressions and generated
data eliminators. For unindexed, first-order recursive data with a ground
result motive, usage profiles cover all finite recursive shapes. Each
generated case rule is checked against its constructor fields and recursive
calls before the analysis treats its cases as alternatives. Unannotated
binders infer quantity `1` only when the analysis proves exactly one runtime
use on every path. A `let`-bound intermediate is checked under both counts
(#484): its value evaluates once, so the value's uses count unconditionally,
and the value's context is also scaled by the bound variable's use count in
the body — so dropping or double-using a let-bound linear-derived value is
an error, as is passing it to a `q0` parameter. Pair components projected
through a let are tracked by projection path: using `fst p` and `snd p` is
one substitution use of the pair, while using `fst p` twice counts as two
uses of that component. Known global and primitive call signatures distinguish
type arguments and erased (`q0`) arguments from runtime values. If a value is
also used at runtime and passed to a `q0` argument, inference stays
unrestricted so it cannot be silently discarded as linear.

Indexed recursive families, higher-order recursive fields, closure-valued
result motives, and user-written eliminators still use conservative counting
for branch-dependent usage and can reject valid programs. For a complete
generated eliminator, a value used only as its scrutinee is known to be
consumed once; if that value also appears in another eliminator argument, the
profile stays conservative. Applications whose callable signature is not
available to the usage analyzer are counted syntactically, so erased
arguments there can prevent q1 inference. A body with unresolved holes or an
unsupported branch shape also stays conservative.

An implementation with quantity `0` or `1` may satisfy a function contract
with quantity `ω` when the quantity occurs in a covariant Pi codomain.
Function domains and nominal type arguments are compared exactly. Postulates
have no bodies to analyze, so write their required quantity explicitly.

Quantitative checking already drives code generation where the
representation choice follows the quantity: erasure (#328) and the
representation backend (#330) omit quantity-0 formals and use plain host
representations wherever the block's `runtimeType` mapping permits them.
What quantitative checking does *not* yet do is turn linear (quantity-1)
values into in-place mutation — that half of the destination-passing work (#331) is still
guarantees-only. Destination-passing itself has landed in a
quantity-independent form: `vecElim`/`listElim` folds whose cons case
rebuilds (`cons xHead ih` with the accumulator as the tail and a head
that mentions neither the accumulator nor the materialized tail) compile
to a single preallocated destination instead of per-step allocation (one
`newSeq`, O(n) writes). The conditional-cons (filter) shape — a
`boolElim` cons case with a cons-rebuild true branch, the accumulator as
the false branch, and a condition mentioning only the head (and, for
`vecElim`, the index) — compiles to the same destination with a write
pointer: the condition is tested per iteration and only kept heads are
written (capacity `xs.len + acc0.len`, truncated afterwards). Pi-motive
eliminators (#602) compile at the repr backend too: a `listElim` whose
motive codomain is a function type folds with a closure-valued
accumulator. The rebuild shape under one extra lambda
(`lam(a). ih (cons A xHead a)`, with the tail exactly the lambda binder
and the head mentioning neither the binder, the accumulator, nor the
materialized tail) compiles to the same single-destination fold,
returning one closure `lam(a). f0(dst & a)` over the reversed prefix —
O(n). Other function-valued cons cases compile to a closure chain built
through a per-step helper proc (a closure literal created in the loop
body would share Nim's lifted capture cell across iterations and
recurse forever); the chain is correct but O(n^2) for `seq` cons, since
each step copies its argument. In-place
reuse of linear buffers has landed in its first form (#413): a chain of
linear `let` bindings over `seq[int]` (List) representations compiles to
one Nim `var` that each step moves through (`move` at the step sites),
instead of one fresh buffer per step — a length-n chain costs one
allocation plus O(total work), not O(n) buffer copies. Chains of linear
`int` bindings compile to one reassigned `var acc: int`. Qualification is
conservative and syntactic: each binding used exactly once in straight-line
position (a use under a closure-forming binder does not qualify — a single
syntactic occurrence there is not an exactly-once runtime use), the chain
representation-uniform (`Vec` excluded: in-place length changes would
falsify the length index), and, for buffers, the chain head freshly
produced rather than aliasing a caller-retained buffer. Non-qualifying
shapes keep ordinary `let` emission with identical value semantics.

### Wrapper-boundary ownership rule (#413)

Quantity-1 `seq` parameters of compiled repr procs are `sink` when the
generated body needs ownership of the buffer (returns or stores it,
passes it to a callee, lifts it into a mutable chain, captures it in a
closure, concatenates onto it, or calls host code): the caller moves the
buffer in instead of sharing it. `sink` is a move hint only — value
semantics are unchanged, and an lvalue argument is still copied by the
caller under Nim's rules, so the boundary never aliases a caller-retained
buffer into an owning body. The typed wrapper mirrors the direct
entry's `sink` formal for an unadapted `seq` argument, so a temporary
moves through both entries and an lvalue copies exactly once, at
wrapper entry, when the Nim caller may retain its buffer. A
`sink` wrapper is not convertible to a borrowed proc type (nor
the reverse) when passed as a proc value; wrap it in a lambda
at such call sites. A
body that only reads the parameter (eliminator folds, length/index
reads, validation scans) borrows it instead: the formal is a plain
`seq`, the fold scrutinee binding is a `{.cursor.}` let, and the
crossing allocates and copies nothing (#581 Gate 4). The same
borrow applies one level down: a fold or `optionElim` element binder
whose carrier contains a `seq` binds the element with a
`{.cursor.}` let when the step body only reads through it, instead
of deep-copying the inner buffer per step; an escaping, stored, or
captured element keeps the owning copy. Never mutate a
buffer the caller may still hold: in-place mutation through a retained
Nim reference would leak through Nim value semantics. A callback the
checked body only invokes (never returns, stores, or passes on) has its
invocation-adapter validation inlined at each call site in the direct
entry, so the crossing allocates no closure environment; an escaping
callback keeps its validating closure (#581 Gate 4). `Vec` parameters
are never mutated in place (length invariant); quantity-1 `int`
parameters are plain values (`sink` is meaningless on `int`).

Checked definitions compile to native Nim procs per definition:
in-fragment definitions run compiled `eponymCompiled_<name>` procs (Value backend
`Value` backend) or, when their signature maps to plain host types,
`eponymCompiledRepr_<name>` procs (representation backend representation backend, emitting
direct host code such as Nim arithmetic). The repr backend covers the
invariant-carrier fragment stated in the
[runtime-fragment contract](runtime-fragment-contract.md): scalars
(`Int`/`Nat`/`Bool`, unit), `Vec`/`List`/`Option`, Sigma and records
(including dependent fields), indexed families, generic definitions,
and dependent callable signatures, each with boundary validation.
Eliminators compile to
sequence folds or `isSome` branches; each `Vec A n` parameter gets an entry
length check that raises `ValueError` on mismatch, preserving the interpreter
codec's loud failure. `eqElim` has a narrow repr-backend lowering when its proof
binder is erased, its motive is a two-lambda equality family, and the motive's
result type has a supported representation: codegen returns the base case,
preserving the host representation. This does not make equality proofs
runtime values. Imported generic definitions can be runtime callees when
call-site specialization applies (#602: the generic-helper exemption covers
imported defs, so `reverse`/`revAcc` from `lib/reverse.ep` execute as Nim);
generic `List[A]` folds can also inline simple checked generic helpers in the
cons case (for example, `genericIdentity[A]` and `genericListIdentity[A]`);
this also composes with a concrete `List[Option[Sig(Nat, Bool)]]` signature
while preserving nested Nat/Bool boundary checks. A generic helper such as
`genericListMapViaHelper[A]` also composes with an explicitly witnessed
`Option[Sig(Nat, Bool)]` through both typed and direct-representation entries,
which retain the recursive Nat/Bool boundary checks. It does not extend direct
codegen to arbitrary generic helper composition or unsupported dependent function
representations. A Nim generic type parameter instantiated with a structural
type needs a matching registered mapping or explicit `runtimeTypeWitness`;
without one, it can still be treated as an opaque host value instead of a
checked structural value. Automatic derivation from arbitrary Nim structure
remains unsupported;
an eliminator result applied to further arguments (over-application) applies
the extra arguments to the eliminator's result. A definition whose value is a
Pi-typed term that is not a lambda spine can now use representation backend when the returned
function has a supported flattened representation (#603): the repr proc
eta-applies it to the remaining Pi arguments, and the typed Nim wrapper
returns a closure over the already supplied arguments. Quantity-0 function
domains, dependent live-index domains, and mismatched host representations
remain unsupported. In the `Value` backend, a partially-applied or
bare eliminator eta-expands at macro time into nested `vHostFunc` closures
over the missing arguments whose innermost body is the saturated eliminator
dispatch call (#407) — the closure is an ordinary first-class function value,
so such definitions compile in the `Value` backend instead of falling back to the
interpreter. The repr backend also generates closures: a partially-applied
eliminator whose case arguments are present eta-expands at macro time into a
typed `{.closure.}` Nim proc over the missing arguments (at
representation-backend types), with the provided value arguments evaluated
left-to-right at the creation site and captured, and the saturated
eliminator match-compiled as the body (#407) — so such definitions compile
at the repr backend instead of falling back to Value backend. Case arguments are
inlined, never passed as values: a partial application missing its step /
cons / some case is honestly rejected by the repr backend with a named
diagnostic and falls back to the `Value` backend (which still
eta-expands it). A bare eliminator reference has no motive, so the closure
result representation cannot be established there either. Function types
themselves are representable (#407 slice 3): a (non-dependent) function
type maps to a `{.closure.}` Nim proc type, flattened across curried binders
(`Pi x:A. Pi y:B. C` is `proc (x: reprA, y: reprB): reprC {.closure.}`), so a
closure value — a partially-applied eliminator, or a compiled definition
whose uncurried host arity matches the flattened shape — can be stored in a
`let`, passed to another compiled definition, and applied there, all at the
repr backend. Dependency of a codomain on the bound value is erased: a live
index position (a `Vec` length) mentioning it is honestly rejected, as is a
quantity-0 function domain (its argument is erased at every call site).
Passing a compiled definition whose host arity does not match the flattened
formal — e.g. after quantity inference erases an unused parameter — is
rejected with a representation error (`needs eta-expansion`). A `let`-bound
definition reference flowing into an incompatible curried formal is also
rejected; the general application path does not track the formal's expected
shape there. Nested collections, non-`int` elements, indices mentioning
quantity-0-erased binders, and declared wrapper types that disagree with the
compiled representation are likewise compile-time errors. No accepted
`eponymBlock` call falls back to Value backend or the interpreter. See the
[pipeline trace](paxos-pipeline-trace.md) for the stage layout. Ordinary Nim
code remains the place to choose data structures and performance strategies
the compiler does not yet exploit.

To inspect backend selection during a Nim build, pass
`-d:eponymCodegenReport`. The compile-time report names each block-local
definition's emitted backend, why it did not reach the representation backend, and
definition calls that still use a runtime slow path (including definitions
from other blocks or imported `.ep` files). This reports code emitted for
the definition; typed wrapper eligibility can impose an additional boundary.

## Some demos still have host-side parts

The session and Paxos examples call checked roles through representation-backend
bound Nim adapters. `linear_handles.nim` keeps its direct and omega runtime
clients; its `withJob` bracket now crosses a typed host postulate as a
representation-compiled closure, with no Value interpreter in that strict
call path. `qtt_borrow.nim` is also a compile-time checking example: its former
raw callback adapter invoked the Value interpreter, so its runtime buffer
backend is deferred until strict codegen supports compiled closures. The
convex examples still elaborate and check their DCP certificates, but their
custom expression trees are compile-time-only until the backend can lower
them to host variants; the Nim solver examples were removed rather than
interpreting a Value tree at runtime. The [README](../README.md#use-cases)
links to each example and summarizes these boundaries.

## Platform support

Eponym is developed and CI-tested on Linux (Ubuntu) with Nim 2.4.0.
Windows and macOS are untested: the toolchain route (building the LSP
from nimble-installed sources on first use) should work wherever Nim
and nimble run, but no Windows or macOS testing has been done. If you
try either, please report what you find.

## Agent protocol

The headless agent protocol currently transports terms as surface-syntax
strings; pretty-print to parse round-tripping is not proven for every term.
Goal IDs are document-root-derived and change after edits, so clients must
re-identify goals by file, shed name, and position after recompilation. The
Named equality rewriting supports zero-argument definitions with a checked
`Eq` type. Direction and zero-based occurrence selection must identify one
feasible rewrite; postulated equality proofs remain assumptions under the
trust model. The per-step checking cost is unmeasured: state validation
re-elaborates every yellow shed source for each request and therefore scales
with the whole file (issue #591).
