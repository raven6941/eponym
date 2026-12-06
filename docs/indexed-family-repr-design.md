# First representation for transparent indexed data

**Status: implemented narrow first slice for issue #581.** It supports only
the one-constructor family below; it does not represent the logistic
`VExpr`/`CExpr` families or claim general indexed-family support.

## Accepted family shape

`runtimeIndexedNat(F)` is opt-in and accepts only a parameter-free family
`F : Nat -> Univ` with exactly one constructor, `at(n: Nat): F[n]`. The
constructor has one computational Nat binder, and the output index must be
that binder exactly. Reject quantity-zero binders, additional constructors,
payloads, computed indices, additional indices, family parameters, and
recursive or dependent fields explicitly.

## Host representation and identity

Use a generic host type with a static family key:

```nim
type RuntimeIndexedNatVariant*[familyKey: static[string]] = object
  constructor: int # always zero in this single-constructor slice
  index: int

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

Constructor lowering emits the `at` tag and the runtime Nat argument, after
checking that the index is nonnegative. The Value fallback is bidirectional:
encoding checks the family, sole constructor, Nat argument, and expected
`F[n]`; decoding checks the expected family/index before constructing the
host object. Neither path erases the index.

The generated eliminator telescope for this parameter-free, one-constructor
family is motive, method, Nat index, and scrutinee. Lowering checks the
scrutinee's stored index against the expected index argument, then applies the
sole method to that stored index. The method is compiled as `Nat -> R`, where
`R` is an atomic mapped result type and the motive is a two-binder lambda with
an index-independent result. Composite, indexed, and otherwise unsupported
result types, plus partially applied eliminators, are rejected from repr codegen.

At each typed wrapper boundary, verify that a host argument or result has a
nonnegative stored index equal to the expected `F[n]` index. Internal
eliminator checks also remain in place because a host value may be reused or
mutated between wrapper calls. Host code remains trusted for behavior and
aliasing; Eponym validates the family and index facts used by checked code.

The macro registers the shared generic type under a deterministic family key
instead of emitting a per-family Nim type. Imported blocks that resolve the
same defining source path use the same Nim instantiation.

## Explicit exclusions

- zero or multiple constructors, including the logistic AST families;
- family parameters, multiple indices, and computed result indices;
- constructor payloads other than the sole Nat index;
- indexed eliminator results, partial eliminator application, and unsupported
  motive results;
- opaque `runtimeType` mappings and `RuntimeVariant` mappings.

The logistic AST remains unsupported by direct codegen after this slice.
Supporting it requires typed payload codecs and recursively checked indexed
fields.
