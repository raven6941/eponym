# Proposed first representation for transparent indexed data

**Status: proposed for issue #581; not implemented.** This is deliberately a
small first slice, not a representation for the logistic `VExpr`/`CExpr`
families or a claim of general indexed-family support.

## Chosen host representation

For each eligible family `F`, generate a family-specific Nim object:

```nim
type FReprConstructor = enum
  fCtorA, fCtorB

type FRepr = object
  constructor: FReprConstructor
  index: int
```

The enum identifies the transparent Eponym constructor. `index` stores the
family's Nat index. The generated object has no payload fields: for this
slice, a constructor's only runtime field is its index. A family-specific
type prevents values from unrelated families being confused by the host type
system. The index is a nonnegative Nim `int`, following the existing Nat
representation.

## Accepted Eponym declarations

The family must have exactly one index and no parameters:

```text
data(F, Nat -> Univ):
  proc at(n: Nat): F[n]
  proc zeroCase(): F[zero]
```

Every constructor must be exactly one of these forms:

1. One computational binder `n: Nat`, with result index exactly `n`:
   `Pi(n: Nat, F[n])`.
2. No binders, with result index a normalized Nat literal: `F[k]`.

No quantity-zero binders, extra parameters, other runtime fields, computed
indices such as `n + 1`, multiple indices, family parameters, recursive
fields, or dependent payloads are accepted in this slice. Reject unsupported
shapes during representation selection with the constructor and shape named.

## Index preservation and checks

**Constructor lowering.** For `at(n)`, emit `(constructor = at, index = n)`;
for a fixed-index constructor, emit its constructor tag and literal index.
The checked constructor type supplies this mapping: the only runtime binder
must be the Nat variable used as the result index. The generated code also
checks that the index is nonnegative before constructing the host object.

**Eliminator lowering.** `FElim`'s type contains the family index immediately
before its scrutinee for this parameter-free family. Derive that position from
the checked eliminator type, rather than assuming an argument number. Before
dispatch, compare the scrutinee object's stored index with the compiled
expected index argument; reject a mismatch. Dispatch on its constructor enum.
For `at`, instantiate the constructor-field variable in the reduction
contractum with the stored index; the fixed-index case has no constructor
field. Compile the selected contractum through the ordinary repr compiler.
The contractum environment is innermost-first: constructor fields in reverse
application order, followed by eliminator arguments in reverse application
order. In this restricted slice, `at`'s sole field occupies slot 0. The
eliminator's case and motive variables must still be placed in their correct
slots when compiling the contractum; the index position alone does not define
the whole environment.

The eliminator motive must have a supported, index-independent result type in
this first slice. Returning another indexed family would require deriving and
checking a second output index and is excluded.

**Nim boundary entry and exit.** For each generated wrapper argument of type
`F[n]`, compile `n` using the wrapper's checked Pi telescope and verify the
host object's index equals it before calling the direct proc. For a result of
type `F[n]`, perform the corresponding equality check against the result
index instantiated from the wrapper's checked signature before returning the
host object. Both paths also check the index is nonnegative and that the
constructor tag belongs to `F`. Internal eliminator checks remain in place:
they protect each use against a mismatched index even when a value was
constructed earlier in the same generated procedure.

Do not route these values through `Value` to implement the direct path. The
host object is generated per family, and its constructor tag and index remain
visible to generated code. Any host-side construction or mutation of the
object remains a trust boundary; the entry and exit checks validate the
family/index facts Eponym relies on.

The macro must emit and register the generated family type for both direct
procedure signatures and typed wrappers. Give it a deterministic identity
derived from the defining Eponym module and family name, export that type for
wrapper signatures, and emit it once when multiple blocks see the same
family. This lets compiled definitions from separate blocks share one Nim
representation. Nim callers can hold values returned by generated wrappers;
convenient host constructor functions are outside this first slice. Direct
boundary entry still validates any received object before the compiled proc
uses it.

## Explicit exclusions

- `VExpr[n]` constructors with matrix, vector, or recursive expression fields;
- two or more family indices or explicit family parameters;
- constructor payloads other than the one Nat index;
- arbitrary index expressions and indexed eliminator results;
- opaque `runtimeType` mappings, `RuntimeVariant` Value codecs, and
  constructor adapters;
- partial eliminator application and families outside this exact shape.

After this slice, the logistic AST remains unsupported by direct codegen. The
next extension should add typed constructor payloads and recursively checked
indexed fields, then demonstrate the logistic AST end to end.

## Implementation checks

- `eponymBlock` can derive the expected family index from each checked
  wrapper telescope and instantiate it in both argument and result checks.
- Generated family type names remain stable for imported definitions and
  repeated blocks, without duplicate type declarations.
- Direct eliminator lowering binds the full reduction-template environment
  in the same order as the Value backend.
