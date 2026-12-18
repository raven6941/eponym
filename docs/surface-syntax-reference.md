# Eponym surface-syntax reference

The surface grammar is one grammar: what you write in a standalone `.ep`
file and what you write inside `eponymBlock:` in Nim are the same language
(issue #144; conformance is pinned by `tests/surface_conformance.nim`, and
the Nim-side mapping for every form is pinned by
`tests/test_embedded_macro_forms.nim`). The canonical grammar lives in
`src/eponym/parse_surf.nim`:

```
decl    = proc | def | postulate | elim | red | data | record | import
          | interface | command
term    = ... Pi | Sig | lam | let | ascription | application | ?digits | _ | Nat literals ...
```

Trust-model note: this document describes the syntax. What each construct
*guarantees* (and the known soundness gaps) is in `docs/trust-model.md`.

## Entering: `eponymBlock`

```nim
import eponym_mac
import eponym_embed
import elab
import eponym_init

eponymBlock:
  import "../../lib/nat.ep"

  data(Session, Univ):
    proc sendS(A: Univ, s: Session): Session
```

The macro converts the Nim AST block to Eponym source text, feeds it to the
canonical string parser, elaborates at Nim compile time, and generates
wrapper procs. Elaboration failures become Nim compiler errors. Standalone
`.ep` files skip the macro and go straight to the parser; the syntax is
identical.

### The Nim boundary

Choosing which mechanism below to reach for: the
[decision tree](boundary-decision-tree.md) walks the options top-down, one
question at a time.

Nim syntax is the *surface notation* for Eponym declarations inside the
block; it does not make the block a normal Nim procedure body. The macro
does not evaluate arbitrary Nim expressions, resolve Nim symbols, or inline
calls to Nim libraries. It translates a supported set of Nim AST shapes to
Eponym source, then the Eponym parser and checker decide their meaning.

| Inside `eponymBlock` | Meaning |
|---|---|
| `proc f(x: T): U = term` | Eponym definition; `term` must use Eponym forms |
| `proc f[A: Univ, n: Nat, b: Bool, i: Int](x: A): Vec[A, n] = ...` | Explicit Eponym binders; `[A: Univ]` maps to an opaque Nim generic type, `[n: Nat]` and `[i: Int]` map to `static[int]`, and `[b: Bool]` maps to `static[bool]`. Binders over `runtimeType` mappings use `static[NimType]` when Nim supports that type as a compile-time value. Value binders cross through their checked runtime codec. |
| `cons[A, n](x, xs)`, `Vec[A, n]` | Square brackets supply explicit Eponym parameters; parentheses supply term arguments. Recognized call-style explicit applications are rejected with a migration diagnostic. |
| `let x = term` in a definition body | Eponym local binding; one or more lets may precede the final term |
| `left + right`, `left - right`, `left * right`, `-value` | Lowered to checked Eponym `Int` primitives; the Eponym checker enforces operand types |
| `left == right` | Lowered to checked `boolEq` from `lib/bool.ep`; accepted only for `Bool` operands, not numeric or generic Nim equality |
| `left != right` | Lowered to checked `not (boolEq left right)`; accepted only for `Bool` operands and evaluates both operands eagerly |
| `not flag`, `left and right`, `left or right` | Checked `Bool` operations; `and`/`or` lower through thunked conditionals so Nim's short-circuit branch selection is preserved |
| `if condition: yes elif other: maybe else: no` | Pure conditional chain lowered to thunked `ifThenElse` calls from `lib/bool.ep`; import that file, use `Bool` conditions, and provide one expression per branch |
| `addInt(x, y)`, `suc(n)`, `f x`, `lam(x: T) => body` | Eponym applications and lambda forms, translated by the macro |
| `import "nat.ep"` | Eponym module import; relative to the source file first, then the installed package prelude. Absolute paths select an explicit file. |
| `bindPostulate(operation, nimProc)` | Explicit runtime binding; supported shapes are listed in [known limitations](known-limitations.md) |
| `bindPostulateMutable(operation, nimProc, ArgumentTypes..., ResultType)` | Trusted adapter that passes decoded locals to Nim `var` parameters and encodes the result; shared-reference mutation may still be visible |
| `runtimeCodec(Tree, NimType, encode, decode)` | Register typed Nim encoders/decoders for a named Eponym type or family; the codec implementation is trusted |
| `runtimeTypeWitness(EponymType, NimType)` | Explicitly map a closed Eponym type to the Nim carrier used when a generic `[A: Univ]` is instantiated with that type; existing recursive codecs validate it at typed and direct-representation boundaries. Bounded Option/List/Sigma compositions of unambiguous registered leaves derive this witness automatically; the explicit form remains for ambiguous carriers and shapes past the bound |
| `runtimeIndexedNat(F)` | Opt in a parameter-free `F : Nat -> Univ` family with `at(n: Nat): F[n]`, `atVec(n: Nat, xs: Vec Float n): F[n]`, or `atData(n: Nat, xs: VectorData[n]): F[n]`, plus `base(): F[zero]`; Vec requires `runtimeVector(Vec)` and `runtimeType(Float, float64)`, VectorData requires `runtimeType(VectorData, FVec)` where FVec is `seq[float64]` compatible |
| `runtimeIndexedNatRecursive(F)` | Opt in the same three constructors plus optional final `matVec(m,n,matrix: Mat[m,n], expr: F[n]): F[m]`; the data payload may be `Vec Float n` (requires `runtimeVector(Vec)` and `runtimeType(Float, float64)`) or opaque `VectorData[n]` (requires `runtimeType(VectorData, FVec)`); for matVec, require `runtimeType(Mat, FMat)` with FMat compatible with nested `seq[seq[float64]]`; validates indices, matrix dimensions, and payload lengths; lowers saturated recursive eliminators when the motive has an index-independent mapped atomic result, `VectorData[index]`, or `Vec A index` and matching syntactic methods, checking dependent vector result lengths at each fold node and folding a matVec child at its stored input index |
| `runtimeIndexedFamily(F)` | Opt in a declaration-derived typed representation for indexed or unindexed families, including uniform Univ parameters before a Nat/Bool index (layout template substituted per instantiation). Supports nullary literal-index constructors, Nat-argument result indices, scalar/opaque mapped payloads, `Vec A n` payloads, same-family recursion, cross-family indexed payloads, and direct-argument/literal index-changing relations with `Mat` payloads. Produces a declaration-ordered typed node with structural `RuntimeEither` payload layout and fixed-size recursive-child storage. Constructors, wrappers, Value codecs, and supported descriptor-driven folds validate result and child indices, exact child arity, Vec lengths, and Mat dimensions from constructor metadata. Recursive IH child indices refer to a constructor Nat binder or a literal zero/Bool child index. Mutual recursion between family members requires the group mapping below |
| `runtimeIndexedFamilyGroup(F, G, ...)` | Opt in one shared typed node and codec layout for a parameter-free Nat- or Bool-indexed family group (members may mix index kinds) from one source file. Supports direct first-order recursive fields between listed members, scalar/opaque mapped payloads, and descriptor-derived family/index checks at wrapper and Value-codec boundaries, including after host mutation. The mapping member order is canonicalized; node tags retain both the constructor and family identity. Direct folds support bounded groups with a common index-independent mapped result and matching constructor methods. Nested or higher-order group fields and constructor-index occurrences remain unsupported. |
| `runtimeCExpr(CExpr, VExpr)` | Legacy opt-in for an unindexed CExpr family with `vLogSum(n: Nat, expr: VExpr[n]): CExpr` and optional `cAdd(left, right: CExpr): CExpr`, `cConst(value: Float): CExpr`, and `cScale(factor: Float, expression: CExpr): CExpr`, after `runtimeIndexedNatRecursive(VExpr)`; generates a tagged typed wrapper, checked Value encode/decode, and saturated fold with an index-independent mapped atomic result; the logistic example now uses generic `runtimeIndexedFamily` mappings |
| `runtimeCExprLogSum(CExpr, VExpr)` | Compatibility alias for the single-constructor `vLogSum` form of `runtimeCExpr` |
| `runtimeValue(checkedDefinition)` | Rejected in strict `eponymBlock`; interpreter-backed runtime wrappers are not emitted |
| `compileTimeOnly(checkedDefinition)` | Explicitly type-check a definition with no runtime API; runtime callers are rejected and Nim calls produce a compile-time error |
| `requireCompiled()` | Redundant compatibility marker; all `eponymBlock`s already require representation-compiled runtime definitions and direct typed wrappers |
| `debugEcho[A](value)` | Opt-in runtime trace from `lib/debug.ep`; bind `debugEcho` with `debugEchoRuntimeValue` or a custom raw adapter. Type arguments must be statically known: each distinct instantiation gets a generated typed adapter, and int-fragment instantiations additionally get a representation-tier adapter with no `RuntimeValue` in its signature |
| `echo`, `for`, `var`, effectful Nim control flow, Nim library calls | Not supported as host Nim statements/expressions in the block |

The embedded `and` and `or` operators lower to thunked `ifThenElse`
applications, so their right operand keeps Nim's short-circuit behavior. The
ordinary `and` and `or` definitions in `lib/bool.ep` are strict Eponym
functions; they evaluate both arguments. Standalone `.ep` source can express
short-circuiting with `ifThenElse` and unit thunks. In either form, the
checked expression is Eponym code, not an arbitrary Nim expression.
The embedded `==` and `!=` operators are separate: they are defined only for
Bool operands by `boolEq` and `not` in `lib/bool.ep`, and check equality or
inequality of the two Bool constructors. They do not provide numeric or
generic equality, and evaluate both operands eagerly.

Put ordinary computation, IO, control flow, and Nim library calls outside
the block. Call the generated wrappers from Nim, and pass values across the
wrapper boundary using the supported runtime types. See the
[tutorial](tutorial.md) for a complete example. The accepted pure expression
subset is intentionally small; its current scope and trusted overflow/host-
effect boundaries are recorded in
[`pure-nim-subset-experiment.md`](pure-nim-subset-experiment.md).

When a checked definition returns a Pi-valued function, its Nim wrapper can
return a `{.closure.}` that captures the definition's supplied arguments. This
uses the representation backend and requires supported flattened argument and
result types; quantity-0 or dependent live-index closure domains remain
unsupported. Once returned, calls to the closure are ordinary Nim calls and
are not checked individually.

Already-supported nondependent Pi closures can also be stored in runtime
`List`, `Vec`, and `Option` values and invoked from checked eliminators. For
example, `Vec[Pi(Nat, Nat), n]` uses a sequence of typed Nim closures, while
`Option[Pi(Nat, Nat)]` uses an optional typed Nim closure. Dependent callable
element types remain unsupported.

Build with `-d:eponymTrustReport` to print a compile-time inventory of the
block's explicit runtime trust boundaries. It lists postulate adapters,
custom or opaque runtime mappings, and dependent-pair/record trust opt-ins,
with the guarantee each leaves to Nim. This is a human-readable build
diagnostic, not a machine-readable API.

For opaque scalar values, import `lib/float.ep` (`Float`) or `lib/text.ep`
(`String` and `Char`) and register `runtimeType` mappings to Nim's
`float64`, `string`, and `char`. The checker validates these types in
signatures and value flow. It does not provide literal syntax or built-in
operations for them; construction and operations come from Nim adapters.

### `bindPostulate` — trusted runtime adapter

```nim
proc incrementNim(value: int): int = value + 1

eponymBlock:
  postulate(Int, Univ)
  postulate(increment, Int -> Int)
  bindPostulate(increment, incrementNim)
  proc checkedRole(value: Int): Int = increment(value)

doAssert checkedRole(41) == 42
```

For this supported shape, the macro checks that the Eponym postulate is
`Int -> Int`, and Nim checks that the supplied procedure has type
`proc(int): int`. The implementation is trusted to honor its contract; Eponym
does not inspect or verify the Nim procedure body. Definitions over primitive
`Int`, `Nat`, and `Bool` generate fixed-arity Nim wrappers; `Nat` uses Nim
`int` with nonnegative runtime checks and `Bool` requires `bool.ep`. Type-level
generic binders `[A: Univ]` can use Nim generic values as opaque boxes when the
binder appears only in the checked signature. Nat binders `[n: Nat]` map to
Nim `static[int]`; Bool binders `[b: Bool]` map to `static[bool]` and require
`bool.ep`; Int binders `[i: Int]` also map to `static[int]` and cross as Eponym
integer values. All three value binder kinds can appear in checked signatures
and bodies. `runtimeValue(definition)` previously emitted typed dynamic
siblings, but strict `eponymBlock` rejects that interpreter-backed surface.
When a structural Nim instantiation of `A` should have checked Eponym meaning,
declare an unambiguous `runtimeTypeWitness(EponymType, NimType)` mapping; without
one, generic pass-through remains opaque. In particular, Nim `int` alone does
not determine whether a field means `Int`, `Nat`, or `Bool`.
Pass a runtime index as an ordinary checked function argument instead. A
binder over an explicitly mapped type can also use a Nim static generic value,
encoded through the mapping's runtime codec. Other Eponym
signatures need an explicit opaque mapping as shown below or one of the
supported structural codecs. Multi-argument Nim proc types with supported leaf
codecs can cross in either direction when annotated with `{.closure.}`. Calling
an explicit `proc` definition
without a supported runtime mapping fails at compile time with the missing
codec type in the diagnostic. A reachable postulate without a
binding fails when evaluated; diagnostics for missing bindings at expansion
time are not implemented.

The binding is declared once in the block and applies to checked uses there,
including imported definitions. Use sites name the postulate, while the
trusted binding remains beside its declaration for review. The generated
checked wrapper signature does not identify the Nim implementation; that
implementation is not evidence in the Eponym type.

Use `bindPostulateMutable` when an existing adapter needs `var` parameters.
It decodes arguments to mutable locals, invokes the Nim procedure,
and encodes its return value. The declared Eponym postulate still describes
the input and returned values; it does not describe mutation of the caller's
Nim variable or transfer ownership. A shallow/reference-like mapped value can
still share mutable storage with other Nim aliases, so mutation isolation is
not promised. See [known limitations](known-limitations.md#postulates-connect-checked-code-to-host-code)
for an example and the trust boundary.

Opaque Nim values can cross a checked role when the Eponym type is a named
postulate. Declare an explicit type mapping, then list the mapped Eponym types
in the postulate contract:

```nim
type ChannelHandle = object
  socketId: int

proc sendMessage(channel: ChannelHandle, message: string): ChannelHandle =
  result = channel

eponymBlock:
  postulate(Channel, Univ)
  postulate(Message, Univ)
  runtimeType(Channel, ChannelHandle)
  runtimeType(Message, string)
  postulate(send, Channel -> Message -> Channel)
  bindPostulate(send, sendMessage, Channel, Message, Channel)
  proc checkedSend(channel: Channel, message: Message): Channel =
    send(channel, message)
```

This generates a fixed-arity Nim wrapper for `checkedSend` and checks the
adapter's Nim signature. Eponym can pass the opaque boxes to the postulate,
but cannot inspect a `ChannelHandle` or prove that the Nim implementation
follows a protocol. Opaque `runtimeType` mappings must name postulated Eponym
types or indexed type families. A nullary, unindexed `data` declaration may
instead map to a Nim enum whose members use the same constructor names.
An indexed nullary constructor such as `Pi(n: Nat, Expr[n])` can bind to a
Nim `proc(): HostExpr` when the family has an explicit `runtimeType` mapping.
Its index is retained in Eponym's checked type and erased from the Nim value;
this is an index-independent host representation, not runtime index evidence.
The checker sees the declared postulate signatures for these constructors;
the host AST stays opaque, so this mapping does not add Eponym pattern
matching or constructor-disjointness proofs. A direct typed AST-building path
is exercised in `tests/test_indexed_host_ast.nim`.
Opaque bindings support `T -> T`, `T -> U`, `T -> Nat`,
`Nat -> T -> U`, and curried contracts of arbitrary arity when every argument
and result has a runtime codec. Opaque values need explicit `runtimeType`
mappings; primitive `Int`, `Nat`, and `Bool` use their built-in codecs. The
canonical length-indexed `Vec` family can opt into its sequence codec:

```nim
eponymBlock:
  import "lib/vec.ep"
  runtimeVector(Vec)
  proc keepVector[A: Univ, n: Nat](values: Vec[A, n]): Vec[A, n] = values

doAssert keepVector[int, 3](@[2, 3, 5]) == @[2, 3, 5]
```

`Vec[A, n]` maps to `seq[A]`. The wrapper checks that input and output
sequence lengths match the declared Nat index and recursively applies the
element codec, so nested `Vec` values map to nested Nim sequences. Length
expressions support a static Nat index, `zero`, `suc`,
`add`, and `mul`. The codec requires the canonical `nil` and `cons` shape from
`lib/vec.ep`; other indexed data families need their own codecs.

The direct codegen representation tier supports one nested `Vec` layer over
scalar `Int` or opaque host values as `seq[seq[T]]` when dimensions are
runtime values. The generated entry checks validate every nested length.
`tests/test_checked_nested_vec_matvec.nim` demonstrates this with a checked
matrix-vector fold.

The standard unindexed `List[A]` family has a matching sequence codec:

```nim
eponymBlock:
  import "lib/list.ep"
  runtimeList(List)
  proc keepList[A: Univ](values: List[A]): List[A] = values

doAssert keepList[int](@[2, 3, 5]) == @[2, 3, 5]
```

List elements use their recursive codecs, and runtime values must have the
checked `nil`/`cons` constructor shape. Other payload-bearing data families
need their own codec.
In strict direct codegen, a List may also contain already-supported
nondependent function values such as `Pi(Nat, Nat)`. These cross as Nim
closures and can be called from a checked `listElim`; callback code and
effects in Nim remain trusted.

For an optional value, `runtimeOption(Option)` maps a unary Eponym family with
canonical `none` and `some` constructors to `std/options.Option`:

```nim
import std/options

eponymBlock:
  import "lib/option.ep"
  runtimeOption(Option)
  proc keepOption[A: Univ](value: Option[A]): Option[A] = value

doAssert keepOption[int](some(7)) == some(7)
doAssert keepOption[int](none(int)).isNone
```

The payload uses its recursive runtime codec. Other payload-bearing data
constructors need their own explicit codecs.

For a payload-bearing data type with a different Nim representation, define
ordinary Nim encoder and decoder procedures before the block and register them
with `runtimeCodec`. Nim checks the procedure signatures when generated
wrappers or typed postulate bindings use the codec:

```nim
import eponym_mac
import eponym_embed

proc encodeTree(value: seq[int], globals: Globals): Value = ...
proc decodeTree(value: Value, globals: Globals): seq[int] = ...

eponymBlock:
  data(Tree, Univ):
    proc emptyTree(): Tree
    proc treeNode(value: Int, tail: Tree): Tree
  runtimeCodec(Tree, seq[int], encodeTree, decodeTree)
  proc keepTree(tree: Tree): Tree = tree
```

The codec receives the checked module's `Globals`, so it can use the exact
constructor identities. Its implementation is trusted: in particular, a
codec for an indexed family must check that host values agree with the Eponym
indices. Throw `ValueError` for malformed runtime values. This escape hatch
lets libraries bridge other Nim representations without adding built-in
knowledge of each data family.

For a postulate with one to three arguments and a non-dependent pair result,
`bindPostulatePair` lets a Nim callback return a typed tuple. The macro checks
the declared argument and pair field type heads and builds the runtime pair:

```nim
postulate(split, Channel -> Sig(Nat, Channel))
bindPostulatePair(split, splitChannel, Channel, Nat, Channel)
```

The Nim callback has type `proc(ChannelHandle): tuple[int, ChannelHandle]`.
The generated codec converts the arguments and tuple recursively. Dependent
Sigma results are rejected because the host signature cannot establish the
dependent index. Indices on mapped type families remain trusted by the adapter.

When a host representation must cross a dependent pair, the trust is explicit:

```nim
postulate(Channel, Nat -> Univ)
postulate(split, Channel(0) -> Sig(index: Nat, Channel(index)))
runtimeType(Channel, ChannelHandle)
bindPostulatePairTrusted(split, splitChannel, Channel, Nat, Channel)
```

This keeps the dependent type in the checked Eponym signature, but Nim cannot
prove that the returned `ChannelHandle` represents `Channel(index)`. The host
callback must uphold that relationship. Use ordinary `bindPostulatePair` for
non-dependent results; it rejects dependent pairs.

First-order wrappers also support non-dependent `Sig(A, B)` values as
two-element Nim tuples and non-dependent named Eponym records as mapped Nim
objects. Both recursively use primitive `Int`/`Nat` codecs and explicitly
mapped opaque leaves. Record fields follow declaration order internally, while
Nim checks the named object fields and their types. Records with dependent
fields require `runtimeRecordTrusted(Record)` and a mapped Nim object. Earlier
field names feed later codecs; structural codecs can validate relationships
they represent, while any remaining index correspondence is trusted.
Dependent `Sig` values still require the separate `runtimePairTrusted`
definition opt-in.

## Sheds: use-gated holes in `eponymBlock` (hole-driven development)

```nim
import eponym_mac
import sheds

eponymBlock:
  import "../../lib/nat.ep"

  postulate(Int, Univ)

  # Checked as usual: elaborates, gets a callable wrapper.
  proc double(x: Int): Int = addInt(x, x)

  # A shed: `![quadBody, ...]` names an unchecked scratch region whose
  # goal (here `Int`, from the ascribed return type) and context
  # (`n : Int`) are written to a sidecar file for the IDE/LSP.
  proc quad(n: Int): Int = ![ quadBody, n ++++ n ]
```

Sheds live in `eponymBlock:` (issue #478; the old `shedsBlock` macro
was removed). A shed is a hole with editor state: its draft, when
present, is used at compile time. A draft that checks fills the shed
(the def becomes an ordinary compiled def); a missing or failing draft
leaves the def *use-gated* — it elaborates, but calling it is a
compile error naming the shed, and the error propagates to callers.
Shed-free defs in the same block are unaffected, and the sidecar is
written whenever sheds are present (a file whose sheds were all filled
gets its stale sidecar cleared instead). See
`examples/embedded/sheds_walkthrough.nim` and the VS Code extension in
`editors/vscode/`.

When a refinement leaves a hole inside Nim command syntax (for example,
inside `lam(f) => lam(g) => _`), Nim cannot parse the usual prefix marker
`![name]` in that position. The editor uses `shedHole(name)` there as a
source-level encoding of the same named shed. `eponymBlock` records and
typechecks it like `![name]`, keeping the residual goal available after
the file recompiles. Ordinary user-created sheds remain `![name]`.

## Declarations

### `data` — indexed datatypes

```nim
data(NatD, Univ):
  proc zeroD(): NatD
  proc sucD(n: NatD): NatD
```

The first argument is the index type (`Univ` for unindexed types;
`Session -> Univ` for a type indexed by a session, as in
`examples/embedded/session_types.nim`). Constructors are declared with
`proc` inside the block; indices in the return type must be supplied
(`proc mkChan(s: Session): Chan(s)`). `data` desugars to
postulate/elim/red; the kernel motive-validates every generated iota rule
(see trust model). Strict positivity is checked at elaboration time (issue
#33): the type being defined may not occur in a constructor argument's
Pi-domain (negative position) or inside an index term; violations are
rejected with a located error naming the constructor and the offending
argument. The check is conservative for nested-inductive-through-indices
(see `docs/trust-model.md`).

#### Mutually recursive indexed families (initial slice, issue #724)

`mutual` also accepts a block of two or more `data` declarations
whose members may mix Nat-indexed, Bool-indexed, and unindexed
shapes and share one uniform Univ parameter telescope (#867),
and whose constructors contain direct first-order fields from
another family in the group:

```nim
mutual:
  data(Expr, Nat -> Univ):
    proc leaf(): Expr[zero]
    proc withPattern(n: Nat, p: Pattern[n]): Expr[n]
  data(Pattern, Nat -> Univ):
    proc withExpr(n: Nat, e: Expr[n]): Pattern[n]
```

The current slice predeclares the family names, checks the group together,
and generates one family-specific eliminator per member. Each eliminator
shares the group's motives and constructor methods; a cross-family recursive
field receives an induction hypothesis from that field's target-family
eliminator. The generated reductions are checked with the same kernel path as
single-family data.

This first slice rejects family occurrences in constructor indices, nested
payloads, and Pi domains. Runtime wrappers and codecs require an explicit
`runtimeIndexedFamilyGroup(Expr, Pattern)` mapping. Direct folds support a
common motive result representation -- index-dependent per member,
validated per node; an unindexed member's motive binds no index --
and matching constructor methods; scrutinee-value motives and
mismatched result representations fail closed.

### `elim` / `red` — manual eliminators and computation rules

`data` generates these, but you can write them directly (Experiment 4):

```nim
elim(boolElim, Pi(C: Bool -> Univ, C(true) -> C(false) -> Pi(b: Bool, C(b))))
red(boolElim(C, t, f, true), t)
red(boolElim(C, t, f, false), f)
```

(from `tests/test_embedded_macro_forms.nim`). The elaborator rejects
non-structurally-recursive `red` rules at declaration time (issue #36).

### `def` — clause-style definitions

```nim
def(isZeroD, NatD -> NatD):
  clause([zeroD], zeroD)
  clause([sucD(n)], zeroD)
```

(from `tests/test_embedded_macro_forms.nim`). Each `clause([patterns], rhs)` becomes one defining equation. Coverage and
termination of clause definitions are checked (issues #78, #36).
Clause definitions compile through the scrutinee family's
eliminator, including over higher-order, container, and wrapper
recursive fields of a single family: recursive calls on a
higher-order application (`f (k a...)`) or a Sigma projection
(`f (snd s)`) become induction-hypothesis applications, as does
recursion on an element matched by a nested container pattern
(`tOpt(m, some(t))`, `tList(m, cons(t, ts))`) through the
field's package induction hypothesis. Pattern arguments are
the constructor telescope only, so nested container patterns
spell `some(t)` / `cons(t, ts)` / `nil` embedded exactly as in
`.ep` source (bracket family-parameter arguments drop out). Over a
mutual-group family, clause definitions compile jointly from a
`mutual` block holding exactly one clause def per member; each
member's motive is its def's clause motive, and cross-family
recursive calls become the target member's induction-hypothesis
applications. A lone clause def over one member rejects by
name. Generic Univ-parameter joint defs over a parameterized
group compile standalone as Nim generic procs. Explicit index
or parameter binders before the scrutinee
(`Pi(n: Nat, Tree[n] -> Nat)`), patterned with a wildcard or
variable in every clause, lower like the implicit-index form;
recursive calls carry the prefix arguments.

### `proc` — function definitions

```nim
proc addD(x: NatD, y: NatD): NatD =
  natElim(lam(_: NatD) => NatD, x,
          lam(n: NatD, r: NatD) => sucD(r), y)
```

`proc name(args): Ret = body`. Bodies are ordinary terms; `by` tactics (below)
may discharge the whole body.

### `postulate` — axioms

```nim
postulate(sendNat, Pi(x: Nat, ch {.linear.}: Chan(sendS(Nat, endS())), Chan(endS())))
```

`postulate` asserts a type with no evidence — it is an axiom. Machine `Int`
and its primops are kernel axioms; a `postulate`d primop that lies
poisons every proof touching it (trust model).

`Float`, `String`, and `Char` are opaque host types, not core literals. Put
their operations in Nim and declare each operation as a postulate with a
matching `bindPostulate` adapter. The Eponym signature and the adapter's Nim
signature are checked, but the adapter's behavior is trusted; Eponym cannot
reduce a string comparison or reason about a floating-point result. This is
the v1 design boundary: it avoids making Nim's byte-string and floating-point
semantics part of Eponym's portable core. See
[known limitations](known-limitations.md#scalar-host-values-are-opaque).

### `record` — records (#37)

```nim
record(Pt):
  field(x, Int)
  field(y, Int)
```

(from `examples/embedded/records.nim`). Fields are declared with `field`;
construction is `mkPt(x, y)`, projection is `p.x`.

### `import`

```nim
import "../../lib/nat.ep"
```

Imports a prelude/stdlib file by path (issue #131): `lib/nat.ep`,
`lib/bool.ep`, `lib/list.ep`, `lib/vec.ep`, `lib/nat_lemmas.ep`. The
standalone grammar and the embedded form are the same statement.

### `interface` / `command` — ambient abilities (#177)

```nim
interface Console
command send : String -> 1 in Console
```

Frank-style ambient abilities threaded through `check`/`infer` at
elaboration time only — they never appear in the object program.

## Types and terms

### Universes and holes

Universes are written explicitly: `Univ : Type 1 : Type 2 : ...`.
`Pi`/`Sig` formation takes the maximum of the domain and codomain levels,
and `Type i` checks against `Type j` when `i <= j` at ascription points.
`Type` is contextual syntax: it parses as a universe only when followed by
an integer literal above zero (`Type 1`, `Type 2`, …); bare `Type` remains an ordinary
identifier, and `Type 0` is rejected in favor of `Univ`.

A bare `_` is a fresh hole in term position. `?0`, `?1`, and so on name holes within one
definition: occurrences of the same number share one unknown, while different
numbers are independent. For example, `(?0, ?0)` asks for a pair with the same
unknown value in both positions; `(?0, ?1)` allows the values to differ.
`_` is a discard in binder and pattern positions, and a hole in term positions.
Nim `_` in term position converts to a fresh hole.

### Application and pairs

Application is juxtaposition (`f x y`), and a parenthesized comma group in
argument position is a multi-argument call: `f(a, b)` means `f a b`, exactly
as in Nim. A pair value is `(a, b)` on its own; passing a pair as one
argument needs double parens, `f((a, b))` — again exactly as in Nim, so an
`.ep` example reads the same in embedded code. `fst`/`snd` take a single
atom, so `fst (a, b)` still projects from the pair. A pair checked against
a dependent `Sig` type is bidirectional: the first component checks against
the Sigma domain and the second against the codomain instantiated with the
first, so `proc makePack (n : Nat) (xs : Vec[Nat, n]) : Sig(k: Nat, Vec[Nat, k]) = (n, xs)`
elaborates in result, argument, and annotated-let positions
(`examples/ep/30-dependent-pair.ep`).

### Dependent functions: `Pi`

Call syntax, the final position is the codomain:

```nim
Pi(x: Nat, ch {.linear.}: Chan(sendS(Nat, endS())), Chan(endS()))
Pi({A: Univ}, A -> A)
```

Binders are `(name : Type)`; `{name : Type}` is *implicit* — solved by
Miller-pattern unification at use sites (issue #201). Non-dependent arrows
are sugar: `A -> B` is `Pi(_ : A). B`. (One grammar: `.ep` files and `eponymBlock` both use call syntax — see `tests/surface_conformance.nim`.)

### Dependent pairs: `Sig`

```nim
postulate(recvNat, Pi(ch {.linear.}: Chan(recvS(Nat, endS())), Sig(x: Nat, Chan(endS()))))
```

`Sig(x: Nat, Chan(endS()))` is the pair type; `fst(p)` / `snd(p)` project
(as in `server` in `examples/embedded/session_types.nim`).

### Lambdas: `lam`

The common lambda form is `lam(binder: Domain) => body`, in `.ep` files and
inside `eponymBlock`. The body is a full term, so it extends as far right as
possible; parentheses delimit a lambda used as an application argument or
function. Adjacent binders can be grouped, and their types can depend on
earlier binders. An omitted domain is inferred from the expected function
type.

```nim
lam(x: Nat, y: Nat) => addInt(x, y)
apply (lam(x: Nat) => double(x)) n
lam(x) => x                    # domain inferred from the expected Pi type
lam({A: Univ}) => lam(x: A) => x  # implicit identity
lam(1 x: Nat) => x             # quantity annotation in .ep text
lam(x {.linear.}: Nat) => x    # same binder in embedded Nim
```

Unannotated and implicit binders keep their established forms. In a Nim
block, quantity annotations use Nim pragmas; the macro maps them to the
same quantity-bearing lambda syntax used by `.ep`.

### `let` (typed)

Nim side: `let p = recvNat(ch)` binds `p` in the rest of the body (as in
`server` in the tutorial). Canonical surface: `let y = x in y`.
Ascriptions work too: `(t : T)` checks `t` against `T`.

### Quantities (QTT, issues #64/#66)

Binders carry a quantity: **linear** (use exactly once), **erased** (never
used), or **unrestricted** (the default, unchecked). In `eponymBlock` the
Nim-side spelling is a pragma:

```nim
proc client(ch {.linear.}: Chan(sendS(Nat, endS()))): Chan(endS()) =
  sendNat(zero(), ch)
```

`ch {.linear.}` becomes `(1 ch : ...)`; the elaborator rejects using a
linear variable zero or two-plus times. Types are checked in the all-0
context, so a type-level mention of a linear variable does not consume it.
In canonical surface text the spellings are `(1 x : T)` (linear),
`(0 x : T)` (erased), `(q x : T)` (quantity variable, issue #66).
Write `(2 x : T)` for an explicit unrestricted binder in `.ep`; numeric
quantities greater than two have the same unrestricted meaning. Embedded Nim
uses `x {.unrestricted.}: T` for the same annotation. This is useful when a
runtime index must remain an ordinary value while appearing in later types.

**Inference (issues #84/#371).** An unannotated binder gets its quantity
inferred from usage: zero relevant uses becomes erased (`0`); exactly one
runtime use on every supported path becomes linear (`1`); other or uncertain
usage becomes unrestricted (`ω`). Path-sensitive analysis covers Nim `if`,
complete generated finite eliminators, and supported unindexed first-order
recursive eliminators with ground result motives. Known global and primitive
call signatures let the analyzer exclude type arguments and q0 arguments
from runtime use counts. An erased argument combined with a runtime use keeps
the binder unrestricted. For complete generated eliminators whose indexed or
higher-order recursion is not summarized, a value used only as the scrutinee
is still known to be consumed once; branch-dependent captures remain
conservative. Closure-valued motives, user-written eliminators, unresolved
holes, and calls without an available signature also remain conservative.
Explicit annotations always override inference. Only *term* positions count as
uses: mentions in binder domains, type annotations, and eliminator motives neither
consume a linear variable nor violate erasure. Postulates have no body to
analyze, so annotate their quantity when the API requires linear use.

### Natural numbers

Integer literals are overloaded by the expected type. In checking mode
against `Nat` they become the primitive `tNatLit` (O(1) — not a `suc`
chain); against the postulated `Int` they are primitive integers. With
no expected type (inference mode) a literal defaults to `Nat` — one
default (issue #470), requiring `Nat` in scope. `1` is the integer
literal one. The unit type is `unitTy` and the unit value is `unitv`
(the renderer emits `unitTy`/`unitv`, so render→parse stays faithful).
`01` still parses as integer one, as a tolerated spelling.

`Nat` and primitive `Int` remain distinct types. To pass a natural number to
an Int-taking operation, import `lib/nat_to_int.ep` and write `natToInt(n)`.
To convert in the other direction, import `lib/int_to_nat.ep`, bind
`intToNat` to `intToNatHost` with `bindPostulate(intToNat, intToNatHost,
Int, Nat)`, and call it explicitly. Negative inputs raise `ValueError`.
For representation-compiled runtime wrappers, map `Int` and `Nat` to Nim
`int` with `runtimeType`.
Conversions are explicit; the elaborator does not insert them for you.

A term already typed as `Nat` (e.g. a let-bound literal with no
annotation, which infers `Nat`) used where `Int` is expected still
fails: the elaborator does not insert `natToInt` for you (accepted
residual, issue #470). Annotate the literal, or write `natToInt`
explicitly.

Inside `eponymBlock`, ordinary Nim integer literals can also be used for Nat
indices and bracketed arguments whose Eponym binder is `Nat`: for example,
`Vec[Nat, 2]`, `cons[Nat, 1](x, xs)`, and `vappend[Nat, 1, 1](xs, ys)`. The
macro uses the checked declaration telescope to distinguish the Nat argument
from an `Int` argument; an `Int` binder keeps Nim's literal-one spelling as
primitive `Int`. Imported prelude signatures use the same source-relative and
installed-package lookup as Eponym elaboration.

**Singleton types (issue #74).** In type position, a literal *is* its
singleton type: `(d : 2)` demands exactly `2`, Scala-3 literal-type style,
so `divBy2 : Nat -> (d : 2) -> Nat` is writable, and `divBy2 4 3` is
rejected with `inferred type 3 does not match expected type 2`. A
singleton widens to `Nat` at conversion goals — argument positions
(`divBy2 4 d` for `d : 2`), ascriptions (`(d : Nat)`), and, covariantly,
through Pi codomains and Sigma components (`proc f (d : 2) : Nat = d`
checks: the inferred `Pi(d:2).2` is accepted against the ascribed
`Pi(d:2).Nat`, mirroring the kernel's `check`, issue #223) — one
direction only (`tNatSing(k) <: Nat`; there is no narrowing). When the expected type still has unsolved metavariables
(inference-mode positions), the literal widens eagerly to `Nat` instead.

### Tactics: `by`

Call syntax on both sides: `= byTac(refl)`:

```nim
proc pf1 : Eq Int 42 42 = byTac(refl)
proc pf1(): Eq(Int, 42, 42) = byTac(refl)
proc idInt(x: Int): Int = byTac(assumption)
```

A `byTac(<tactic>)` body is discharged by an elaboration-time tactic term.
Tactic names resolve to registered tactics (`refl`, `assumption`, the
`natArithHandler` behind `byTac(arith)` for linear Nat equations, ...).
Conversion-handler effects fire at macro expansion/compile time, never in
the object program; evidence is revalidated LCF-style with handlers
uninstalled (issue #41, trust model).

### Equality

`Eq(A, x, y)` is propositional equality; `refl` proves `Eq(Int, 42, 42)`.
(#66-era core.)

## What's deliberately missing

### Boundary preview

Inside an `eponymBlock`, add `{.boundaryPreview.}` to a proc declaration
(after the return type, as in `proc f(n: Nat): Nat {.boundaryPreview.} = ...`,
the same position as `{.stagedType.}`) to print its generated Nim boundary,
including the selected `array` or `seq` at each representable formal and
result, emitted Vec entry checks, per-position plan facts (trust class,
boundary conversion, admitted capabilities), and the selected
Value/interpreter or
representation tier at macro-expansion time. A length used only in Vec
indices can become a `static[int]` generic and a fixed array; a length used by
the runtime body stays a runtime `int` and uses a checked sequence. A callback
whose type contains a length-indexed Vec is currently unavailable because its
closure boundary has no Vec length-check site; the preview reports that
reason. The pragma is diagnostic-only and does not alter generated code.

- Termination: single-function structural recursion (#36) plus mutual
  recursion via size-change termination (#42); anything beyond that, and
  looping type-level programs in general, are the author's problem.

## Further reading

- `docs/trust-model.md` — what the system checks vs. what is your problem.
- `docs/staging-design.md`, `docs/layers.md` — architecture (staging is
  experimental; `src/experimental/` holds code not on production paths).
- The `examples/embedded/` corpus and the compiling test corpus
  (`tests/test_embedded_macro_forms.nim`, `tests/surface_conformance.nim`)
  — every form above appears in a compiling example or test; the tutorial
  (`docs/tutorial.md`, issue #184) walks through them in order.
