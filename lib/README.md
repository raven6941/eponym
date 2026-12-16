# Eponym common library (`lib/`)

Shared Eponym definitions that would otherwise be copy-pasted into every
example (issue #114). Each module is a `.ep` file in the surface syntax.

## Using the library from an example

Add an `import` declaration with a path relative to the importing file
(issue #49). From `examples/ep/`:

```
import "../../lib/nat.ep"
```

From inside `lib/` itself, a bare filename suffices:

```
import "nat.ep"
```

Imports elaborate recursively and merge **unqualified** into one
environment (decisions.org: flat imports for v1; revisit on the first
name collision). Import cycles are a located error naming the files in
the cycle; a missing file reports the resolved path and the importing
chain. `tests/run_examples.nim` elaborates every file with
`elabCheckFile`, so real `import` declarations are exercised by CI.

## Modules

- **float.ep** — opaque `Float` type for checked signatures and runtime
  mappings. It has no Eponym literals or built-in arithmetic; bind operations
  to Nim explicitly.
- **text.ep** — opaque `String` and `Char` types for checked signatures and
  runtime mappings. Construction and text/character operations come from Nim.
- **nat.ep** — `Nat` (`data` with `zero`/`suc`), `add`, `mul`, and
  `natMin` with its checked `natMinSelf` equality.
  `add` recurses on its first argument (Idris's `plus` — `add zero n` ≡ `n`
  definitionally, which `append`'s motive relies on); `mul` is defined via
  `add`.
- **nat_to_int.ep** — explicit `natToInt : Nat -> Int`. Importing it also
  declares the primitive `Int` type and imports `nat.ep`. Use the conversion
  when a checked natural number must be passed to an Int-taking operation;
  Eponym does not insert this conversion implicitly.
- **int_to_nat.ep** — explicit, partial `intToNat : Int -> Nat`. It imports
  `nat_to_int.ep`; bind the postulate with `bindPostulate(intToNat,
  intToNatHost, Int, Nat)`. The provided Nim adapter rejects negative inputs.
- **eq.ep** — propositional equality: `Eq` (indexed family), `refl`,
  `cong`, `sym`, `trans`.
- **calc.ep** — flat `Eq` chains: `calc2`, `calc3`, and `calc4`.
- **order.ep** — abstract host-order family `Le` and its postulated rules:
  reflexivity, transitivity, antisymmetry, congruence, and `leOfEq`.
- **bool.ep** — `Bool`, `not`/`and`/`or`; lemma `notNot`.
- **debug.ep** — type-preserving `debugEcho[A]` postulate for explicit
  runtime tracing. Bind it to `debugEchoRuntimeValue` or a custom adapter
  through the non-strict runtime bridge (strict-block adapter emission is
  #962); output occurs only when a checked runtime wrapper executes.
- **list.ep** — `List`, `map`/`append`/`length`; lemmas `mapId`,
  `mapComp` (fusion), `appendAssoc`, `appendNilR`, `lengthAppend`.
- **reverse.ep** — quadratic specification `reverse`, accumulator
  implementation `revAcc`, and checked induction proofs
  `revAccCorrect`/`revAccNil`.
- **nat_lemmas.ep** — `addZeroR`/`addSucR` (induction), `addComm`/`addAssoc`
  (`by arith`, #41), `mulZeroR`, plus the computational check
  `twoPlusTwoIsFour` (`by refl` — `add 2 2` really computes to `4`).
- **vec.ep** — `Vec` (length-indexed), `vappend`, `vmap`, and `vzipWith`
  (same-index checked zip); `vzipWithAny` truncates at the shorter input.
  `vmapId` proves map-identity by induction — #125 showed the earlier
  failure was an ill-typed repro, not an elaborator bug.
- **schemes.ep** — recursion schemes over Nat/List (#48): `cataNat`,
  `cataList` (the eliminators, renamed), `anaList` (fuel-bounded unfold),
  `replicate`, `pred`, `isZero`; laws `cataNatRefl` (reflection),
  `cataMapFusion` (fold-after-map = fold with composed algebra),
  `hyloLenRepLaw`/`deforestLenRep` (deforestation:
  `length (replicate n x) = n`, fused = `fusedLenRep`).
- **schemes_vec.ep** — recursion schemes over Vec (#48): `cataVec`,
  `vmapFusion` (`vmap g (vmap f xs) = vmap (g . f) xs`). Lives in its own
  module because List's and Vec's `nil`/`cons` collide under unqualified
  import (see below).
- **borrow.ep** — opt-in borrow checking via QTT quantities (#122,
  #164): a resource type `Res`, a unique-borrow capability token
  `Borrow`, and the primitive borrow operations as postulates.
- **convex.ep** — DCP-style convexity checking (#101, #164): an
  expression AST (`CExpr`), the `Affine` and `Convex` certificate
  families, and `minimize`, which only accepts certifiably convex
  objectives.
- **linear.ep** — single-use handles / affine-linear types (#482): a
  one-shot acked job (`fresh → sent → acked → closed`), with q1 handles
  checked for exactly-once use.
- **option.ep** — optional values: `Option` with `none`/`some`.
- **session.ep** — session types (#28, #164): indexed protocol
  descriptions (`Session`), session-indexed channels (`Chan`), and the
  primitive channel operations as postulates.
- **typestate.ep** — phase-indexed handles / typestate (#481): a handle
  indexed by its phase, so send-before-connect, use-after-close, and
  double-close are type errors.
- **units.ep** — unit-aware quantities with runtime dimension values
  (#493): a unit value carries its dimension and an SI-normalized
  magnitude.
- **usage.ep** — term-level usage values (#88): QTT quantities (0/1/ω)
  reified as values of a data type, so a single operator indexed by a
  `Usage` value covers all quantities.

Import graph: `bool.ep` → `eq`; `nat.ep` → `eq`; `list.ep` → `nat`, `eq`;
`nat_lemmas.ep` → `nat`, `eq`; `vec.ep` → `nat`, `eq`;
`schemes.ep` → `nat`, `bool`, `list`, `eq`;
`schemes_vec.ep` → `nat`, `vec`, `eq`.
`Eq` lives in its own module so importing both `nat`-lemmas and
`list`-lemmas never defines it twice.

## Name collisions under unqualified import

`import` merges unqualified into one environment (decisions.org: flat
imports for v1). The first real collision arrived with #48: `list.ep`
and `vec.ep` both declare `nil`/`cons` constructors, so no single module
can import both — hence `schemes.ep` (Nat/List) and `schemes_vec.ep`
(Vec) are separate modules, and no example imports both. Workaround for
now: split modules along datatype-family lines. Qualified imports would
fix this properly; that is a follow-up, not v1.

## Conventions

- Keep modules small and dependency-light; this is a prelude, not a
  package manager.
- Every module must elaborate standalone — `run_examples.nim` walks
  `lib/` as part of the regression suite.
- Examples that *test the mechanism itself* (e.g. `09-data-nat.ep` tests
  `data` desugaring, `08-nat-postulate.ep` tests the postulate form) stay
  self-contained and do not import.
