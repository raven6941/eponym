# Experiment: a pure Nim subset inside `eponymBlock`

**Status:** `let`, unary minus, `+`, `-`, and `*` for Eponym `Int`; `not`,
`==`, `!=`, short-circuit `and`/`or`, and chained `if`/`elif`/`else` for
imported `Bool` lower to checked Eponym terms. Equality and inequality are
Bool-only; numeric/generic equality and ordering comparisons remain
unsupported.

## Motivation

`eponymBlock` uses Nim-shaped syntax, but its body is translated into
Eponym source. Nim statements, library calls, and arbitrary host expressions
do not run inside it. This phase boundary is sound and simple, but can make
an embedded definition feel less natural to a Nim programmer.

Explore a small, explicit subset of *pure expression syntax* that reads like
Nim and translates into Eponym terms. The supported expressions remain
subject to Eponym's parser, type checker, usage checker, and runtime wrapper
limits. The experiment must not execute arbitrary Nim code while claiming
that it was checked by Eponym.

## Initial scope to prototype

The implemented slice covers familiar expressions whose semantics can be
represented directly in the current core:

- local `let` bindings;
- unary minus and `+`, `-`, `*`, lowered to `subInt`, `addInt`, `subInt`, and
  `mulInt` respectively (only when Eponym checks the expression as `Int`).
  Overflow follows the existing primitive implementation; this syntax adds
  no overflow proof or checked arithmetic guarantee.
- `not`, `and`, and `or` over imported `Bool`;
- `left == right` over imported `Bool`, lowered to checked `boolEq`; this is
  not generic Nim equality or numeric equality;
- `left != right` over imported `Bool`, lowered to checked `not (boolEq left
  right)`; both operands are evaluated eagerly and other operand types are
  rejected by the checker;
- `if`/`elif`/`else` over imported `Bool`, lowered to the polymorphic
  `ifThenElse` definition from `lib/bool.ep`. Branches are unit thunks so only
  the selected branch runs. `and` and `or` use the same checked conditional
  lowering to preserve Nim's short-circuit behavior; their right operand is
  not evaluated when the left operand determines the result.

Potential next forms include:

- additional integer arithmetic/comparison operators, only where
  corresponding Eponym operations and types exist;
- broader statement forms.

Keep declarations, type syntax, imports, IO, mutation, loops, exceptions,
closures over host values, macros, templates, and arbitrary Nim procedure
calls outside the initial subset. Do not silently fall back to Nim
evaluation for an unrecognized expression.

## First vertical slice

The boundary, integer operators, Boolean equality and inequality, Boolean
operators, and chained conditionals are implemented and documented.
Compile-time equality cases check all four Bool pairs. Property tests compare
arithmetic wrappers with Nim for bounded values; Boolean conditionals and the
right operands of `and`/`or` are checked for selected-branch evaluation.

[`examples/embedded/pure_nim_subset.nim`](../examples/embedded/pure_nim_subset.nim)
is a runnable end-to-end example: Nim-shaped Boolean expressions lower to
checked Eponym, `notNot` proves `not (not flag)` equal to `flag`, and
Boolean elimination proves the access-policy refactoring
`enabled and (admin or owner)` = `(enabled and admin) or (enabled and owner)`.
For that executable policy, local `boolAnd`/`boolOr` helpers use the existing
`Bool` eliminator's direct runtime lowering; generated wrappers are exercised
over the full truth table. The example deliberately stays within existing
Bool semantics; it demonstrates a checked translation and proof path without
suggesting that arbitrary Nim expressions or a broad Nim fragment are
supported.

Continue with additional pure syntax only when the matching Eponym term and
runtime behavior already exist or can be added with separate soundness review.

## Settled semantics and remaining gate

The first slice uses Nim's `if`/`elif`/`else` syntax in `eponymBlock` and
lowers each branch through `ifThenElse` from `lib/bool.ep`. `and` and `or`
are also accepted there, but the macro lowers them to thunked conditionals:
the right operand is evaluated only when Nim's short-circuit semantics
require it. The strict `and`/`or` functions in `lib/bool.ep` are ordinary
Eponym functions and evaluate both arguments before application, so they are
not interchangeable with the embedded operators when the right side has
effects.

The supported integer operators are unary `-` and binary `+`, `-`, and `*`.
They lower to the existing checked `Int` primitives. Overflow follows those
primitives' runtime behavior; the checker does not prove that an operation
cannot overflow. Bool `==` and `!=` lower to `boolEq` and `not (boolEq ...)`
from `lib/bool.ep` and are checked only for Bool operands. Both evaluate their
operand expressions eagerly as ordinary function arguments; they do not
short-circuit. Numeric and generic equality, division, and ordering
comparisons are outside this slice. No guarantee is
added for the order or effects of calls to explicitly bound host postulates in
an operand, so effectful operands are outside this pure-expression subset.

These forms lower to Eponym terms and are checked by Eponym; they do not
evaluate arbitrary Nim expressions. The `and`/`or` short-circuit operators
are embedding conveniences rather than standalone `.ep` operators.
Standalone `.ep` programs can express the same behavior with `ifThenElse`
and unit thunks.

The next gate is to add syntax only alongside an existing or separately
reviewed Eponym operation, with evaluation order and host effects stated
explicitly. Any larger subset should first have a recognizable end-to-end
example; syntax that merely mirrors Nim without checked semantics is out of
scope. Editor and site presentation belongs with the broader syntax and LSP
work, rather than implying that every Nim expression is accepted here.

## Acceptance bar

The prototype is useful if it:

- feels recognizable to a Nim user;
- translates deterministically to checked Eponym terms;
- never executes arbitrary host code inside the checked fragment;
- preserves useful source locations in errors;
- remains small enough to explain in the syntax reference.

Explicitly bound host postulates remain trusted host code and may have effects
or raise exceptions. Conditional and Boolean short-circuit forms preserve
which branch is evaluated; arithmetic keeps the existing primitive overflow
semantics and does not prove absence of overflow.
