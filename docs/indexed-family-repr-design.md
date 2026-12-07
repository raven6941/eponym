# First representation for transparent indexed data

**Status: implemented narrow slices for issue #581 plus generic
same-index/index-changing representation, cross-family indexed payloads, and
metadata-driven folds from #707/#708/#710/#711/#701.**
`runtimeIndexedFamily(F)` derives a tagged host
representation from checked family and constructor declarations. It supports
nullary literal-index constructors and first-Nat-index constructors with
scalar or opaque mapped fields, `Vec A n` payloads, and same-index recursive
fields. Payload products use a declaration-ordered nested `RuntimeEither`;
recursive children occupy a fixed-size array on the common typed node, which
avoids per-node child-sequence allocation and preserves cross-module type
identity. Descriptor-driven guards validate fixed indices, tag/layout
agreement, exact child arity, child family/index, and Vec lengths recursively.
Explicit Value codecs use those checks at the boundary while preserving typed
node storage internally. The exported initializer can still construct
arbitrary values; checked wrappers and codecs validate before consumption.
Index-changing constructors record each Nat argument, the result index, and
the expected indices of recursive and Vec/Mat fields. Indices may be a
constructor Nat argument or a non-negative literal; arithmetic index
expressions and cross-family recursive fields remain unsupported. Generic
descriptor-driven folds reconstruct method arguments and recursive hypotheses
from constructor metadata. Recursive IH lowering supports child indices that
refer directly to constructor Nat binders; literal child-index IH applications
fail closed with a specific unsupported diagnostic.

`runtimeIndexedNat(F)`
supports the two-constructor family below. `runtimeIndexedNatRecursive(F)`
supports one exact same-index recursive shape plus an optional fourth
index-changing matrix-vector constructor. The logistic expression families
now use `runtimeIndexedFamily` descriptors; the specialized mappings remain
compatibility paths. These accepted slices do not represent arbitrary
indexed-family programs.

## Accepted family shape

`runtimeIndexedNat(F)` is opt-in and accepts a parameter-free family
`F : Nat -> Univ` with a dynamic constructor and a nullary
`base(): F[zero]`. The dynamic constructor is `at(n: Nat): F[n]`,
`atVec(n: Nat, xs: Vec Float n): F[n]`, or
`atData(n: Nat, xs: VectorData[n]): F[n]`. The Vec payload form requires
`runtimeVector(Vec)` and `runtimeType(Float, float64)` earlier in the block.
The VectorData payload form requires `runtimeType(VectorData, FVec)` first,
where `FVec` is `seq[float64]` (including Nim's `seq[float]` alias). Both
payload forms check `xs.len == n` at generated boundaries and in their codecs.
Its constructor index must be the Nat binder exactly; computed indices,
additional indices, further constructors, other payload types, multiple
payloads, recursive fields, family parameters, and quantity-zero binders are
rejected.

## Same-index recursive subset

`runtimeIndexedNatRecursive(F)` is a separate opt-in with a distinct host type
so the original `RuntimeIndexedNatVariant` and `RuntimeIndexedNatVecVariant`
ABI stays unchanged. It accepts either exactly three same-index constructors or those three
followed by one matrix-vector constructor, in declaration order:

```text
var(n: Nat): F[n]
data(n: Nat, values: Vec Float n): F[n]
minus(n: Nat, left: F[n], right: F[n]): F[n]
```

The `Vec Float n` payload form requires `runtimeVector(Vec)` and
`runtimeType(Float, float64)`. The legacy `VectorData[n]` payload form remains
available with `runtimeType(VectorData, FVec)`, where `FVec` is
`seq[float64]` compatible. The generated host node retains a constructor tag
and Nat index, stores a typed sequence for `data`, and stores typed recursive
children for `minus`. Construction, typed wrapper boundaries, and recursive
Value conversion validate node indices and payload length. Constructor tags
follow declaration order. The optional `vMatVec(m,n,Mat[m,n],F[n]):F[m]`
node retains both indices and accepts only `FMat` compatible with
`seq[seq[float64]]`; construction and Value conversion validate row count
and every row width. `runtimeType(Mat,FMat)` alone is a trusted host type
assertion and does not prove matrix shape. Direct representation-tier
eliminator lowering supports the exact three-constructor family and its
optional final `vMatVec` constructor. It requires a two-binder motive with an
index-independent mapped atomic result, `VectorData[index]`, or `Vec A index`,
and a syntactic method for each constructor. A
dependent vector result is checked against its expected length at every fold
node. Same-index recursive
hypotheses are folded at the node index;
the `vMatVec` hypothesis is folded at its stored input index. Before dispatch,
node validation checks the expected output index, the input index, and matrix
dimensions. Other constructor lists and shapes are rejected by this indexed
mapping.
The same-index fixture is `tests/test_runtime_indexed_nat_recursive.nim`; the
specialized matrix-vector fixture is `tests/test_runtime_indexed_nat_matvec.nim`.

## Index-changing family fields

`runtimeIndexedFamily(F)` also accepts constructors whose result index differs
from a recursive child or indexed payload. For example, a constructor may have
the shape `step(input: Nat, output: Nat, child: F[input], values: Vec Nat
input, matrix: Mat[output,input]): F[output]`. The generated typed node stores
the constructor's Nat arguments and each child's expected index. Constructors,
deep validators, and Value codecs all consume the same descriptor, checking
child indices, vector lengths, and both matrix dimensions. Nat index
expressions are limited to direct constructor arguments and non-negative
literals. Same-family recursion is supported; cross-family recursive fields
remain unsupported. Non-recursive indexed payloads from another mapped family
are supported, including unindexed CExpr containing `VExpr[n]`. Boundary
guards compare stored node result indices and child expected indices with
descriptor-derived expressions before recursive validation.

## Recursive unindexed family

The logistic example maps `VExpr` and `CExpr` through generic
`runtimeIndexedFamily` descriptors. Their generated layouts are distinct, and
unindexed CExpr retains the index on its cross-family `VExpr[n]` payload. Its
supported shape includes
accepts the `vLogSum` leaf, optionally with one recursive `cAdd` node, one
scalar `cConst` leaf, and one mixed `cScale` node:

```text
vLogSum(n: Nat, expr: VExpr[n]): CExpr
cAdd(left: CExpr, right: CExpr): CExpr
cConst(value: Float): CExpr
cScale(factor: Float, expression: CExpr): CExpr
```

The tagged host value retains `n` with the typed recursive VExpr node; `cAdd`
stores two CExpr children, `cConst` stores its Float value, and `cScale` stores
a Float factor and one recursive child. Direct
construction, wrapper boundaries, and the
bidirectional Value codec validate tags, children, and the VExpr index. The
mapping rejects any other constructor. Its saturated eliminator accepts an
index-independent mapped atomic result; the `vLogSum` method can invoke the
VExpr eliminator, and the `cAdd` method receives each child with its induction
hypothesis; `cConst` evaluates its stored scalar; `cScale` receives the factor,
child, and folded child value. Other constructor forms remain unsupported. The old
`runtimeCExprLogSum(CExpr,VExpr)` spelling remains a single-constructor
compatibility alias.

The generic fold reads constructor and recursive-field positions from
descriptor metadata. It validates the node result index and each child
expected index against constructor arguments before folding. Recursive IH
lowering currently accepts child-index expressions that refer directly to a
constructor Nat binder; literal child-index IH applications remain
unsupported.

The logistic evaluation uses these mappings to consume a CExpr and call checked
VExpr and Vec folds. Its residual fold returns `Vec Float n`, so generated
code checks each intermediate vector's length against the corresponding
index. Same-index vector subtraction uses checked `vzipWith`; logistic data
uses `Vec Float n` directly, without a host conversion. Variable lookup,
scalar subtraction, matrix-vector multiply, softplus, and the zero seed remain
trusted host operations. The gradient and optimizer also remain host code.
The complete logistic objective and optimizer are not generated from Eponym;
the gradient, optimizer, and listed numeric host primitives remain trusted Nim.

## Host representation and identity

Use a generic host type with a static family key:

```nim
type RuntimeIndexedNatVariant*[familyKey: static[string]] = object
  constructor: int # at = 0, base = 1
  index: int

type RuntimeIndexedNatVecVariant*[familyKey: static[string]] = object
  constructor: int # atVec = 0, base = 1
  index: int
  payload: seq[float64]

proc initRuntimeIndexedNatVariant*[familyKey: static[string]](
    constructor, index: int): RuntimeIndexedNatVariant[familyKey]
proc runtimeIndexedNatConstructor*[familyKey: static[string]](
    value: RuntimeIndexedNatVariant[familyKey]): int
proc runtimeIndexedNatIndex*[familyKey: static[string]](
    value: RuntimeIndexedNatVariant[familyKey]): int
```

Generated consuming-module code uses the exported initializer and accessors;
the initializer is not a validation boundary. The family key is derived from
the normalized defining Eponym source path and family name. This is stable
across blocks and imports resolving to the same Eponym source in one
compilation environment, but it is not a portable serialized ABI: relocating
the source tree changes the key.

## Index preservation

Constructor lowering emits tag 0 for `at(n)` with the runtime Nat argument,
or tag 1 for nullary `base` at index zero. The Vec and VectorData payload
forms store a typed `seq[float64]` and check that its length equals the index.
The Vec codec reconstructs canonical Vec constructors and validates tail
indices. The VectorData codec boxes the sequence as an opaque value carrying a
`VectorData[n]` type witness, then checks its length on encoding and decoding.
That route relies on the trusted mapping that `VectorData[n]` denotes an FVec
of length `n`.
Tags are semantic and do not depend
on declaration order; eliminator method arguments do follow declaration
order. The Value fallback is bidirectional: encoding checks the family, tag,
constructor, and expected `F[n]`; decoding checks the expected family/index
before reconstructing the same tag. Neither path erases the index.

The generated eliminator telescope is motive, one method per constructor in
declaration order, Nat index, and scrutinee. Lowering finds each method slot
from the corresponding reduction contractum, checks the scrutinee's stored
index against the expected index, then applies the dynamic method to that
stored index and payload, or returns the fixed method value. The motive is a two-binder
lambda with an atomic mapped, index-independent result. Composite, indexed,
and otherwise unsupported result types, plus partially applied eliminators,
are rejected from repr codegen.

At each typed wrapper boundary, verify that a host argument or result has a
nonnegative stored index equal to the expected `F[n]` index. Internal
eliminator checks also remain in place because a host value may be reused or
mutated between wrapper calls. Host code remains trusted for behavior and
aliasing; Eponym validates the family and index facts used by checked code.

The macro registers the shared generic type under a deterministic family key
instead of emitting a per-family Nim type. Imported blocks that resolve the
same defining source path use the same Nim instantiation.

## Explicit exclusions

- constructor and method shapes outside the descriptor-driven subset documented
  above;
- family parameters, multiple indices, and computed result indices;
- constructor payloads other than the sole Nat index and one accepted
  `Vec Float n` or `VectorData[n]` dynamic payload;
- indexed eliminator results, partial eliminator application, and unsupported
  motive results;
- opaque `runtimeType` mappings and `RuntimeVariant` mappings.

The checked logistic AST structure and evaluator folds now use the generic
descriptor path. Its numerical primitives, gradient, and optimizer remain Nim
trust-boundary code, and other AST constructor shapes remain unsupported.
