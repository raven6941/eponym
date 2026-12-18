# Indexed-tree demonstration (issue #925)

A reusable leaf-count-indexed tree library, one generic recursive
operation, and an ordinary Nim application consuming the generated
API. This is the downstream demonstration for comprehensive codegen
(#581): the definitions typecheck, the runtime roots compile under
`requireCompiled()` with no evaluator fallback, and one generic
implementation serves every instantiation.

## Run it

From a clean checkout, one command builds and runs the application:

```sh
nim c -r --hints:off --path:src --path:src/eponym \
  examples/indexed_tree/job_plan.nim
```

Expected output:

```
work items (5): @["fetch", "parse", "check", "compile", "link"]
batch sizes: @[2, 0, 1]
```

The acceptance/adversarial suite and the benchmark:

```sh
nim c -r --hints:off --path:src --path:src/eponym \
  tests/test_indexed_tree_demo.nim
nim c -d:release -r --hints:off --path:src --path:src/eponym \
  examples/indexed_tree/bench.nim
```

Both also run in the CI matrix (`tools/ci-local.sh` runs the test;
the benchmark is a measurement tool, not a gate).

## The pieces

- `tree.ep` — the checked family. `Tree[A, n]` is a binary tree
  whose index `n` is its leaf count: `leaf` has index `suc zero`,
  `branch` adds its children's indices.
- `tree_impl.nim` — the `eponymBlock`: runtime mappings
  (`runtimeType(Nat, int)`, `runtimeVector(Vec)`,
  `runtimeOption(Option)`, `runtimeIndexedFamily(Tree)`),
  `requireCompiled()`, and the checked definitions `mkLeaf`,
  `mkBranch`, `flattenMap`, `flattenCount`, `mkNatLeaf`.
  `flattenMap` is one generic clause definition,
  `Tree[A, n] -> (A -> B) -> Vec[B, n]`, compiled once as a Nim
  generic proc.
- `tree_lib.nim` — the public surface. It re-exports the checked
  wrappers and explicitly withholds the unchecked direct entries
  (`eponymCompiledRepr_*`), so an importing caller cannot name a
  path that skips boundary validation.
- `job_plan.nim` — the application: collect the ordered work items
  of a hierarchical job plan. The downstream scheduler allocates
  one slot per work item, so a flatten that dropped or duplicated
  a subtree would shift every slot assignment. That mistake is
  unrepresentable here: the result type `Vec[B, n]` is indexed by
  the same leaf count as the input tree.
- `bench.nim` — runtime/allocation measurements (below).

Instantiations exercised: `string -> string` (work items),
`Option[seq[int]] -> int` (structured payload: optional batches of
sub-job ids flattened to batch sizes), `int -> string`, and
`A -> Nat` via `flattenCount`. No per-instantiation code exists in
the library. The structured payload is `Option[Vec[Nat, _]]`-shaped
on the host (`Option[seq[int]]`); `Option[List[Nat]]` in one block
is blocked by the List/Vec `nil`/`cons` name collision (qualified
imports, #898), recorded as a limitation below rather than worked
around in the demo.

## Guarantees, separated

- **Checked length relation and typed computation.** The
  elaborator/kernel check `flattenMap` once, generically: for any
  `A`, `B`, `n`, a `Tree[A, n]` and an `A -> B` callback produce a
  `Vec[B, n]`. A flatten that drops the right subtree does not
  check — `tests/fixtures/embedded_err_indexed_tree_drop_subtree.nim`
  pins the diagnostic (`inferred type (Vec B m) does not match
  expected type (Vec B (add m k))`), run by
  `tests/test_embedded_error_path.nim`.
- **Runtime validation of host values.** Host values crossing the
  checked wrappers are validated against the index and payload
  domains: a tree presented at the wrong leaf count, branch counts
  that disagree with the children, a negative `Nat` payload, and a
  callback returning a negative `Nat` are each rejected with
  `ValueError` at the boundary (pinned in
  `tests/test_indexed_tree_demo.nim`). A malformed tree is
  otherwise unconstructible through the public API — constructors
  are not exported, only `mkLeaf`/`mkBranch` — so there is no
  unsafe public constructor to forge one with. Mutating a host
  `seq` after using it as a leaf payload does not affect the
  stored leaf (value semantics at the boundary).
- **Trusted mappings and host callback semantics.** The
  `runtimeType`/`runtimeVector`/`runtimeOption`/
  `runtimeIndexedFamily` declarations are trusted statements about
  host representations. The callback is ordinary Nim: Eponym
  checks its argument/result domains at the boundary (for
  `flattenCount`, results must be canonical `Nat`s), but what the
  callback computes is the host program's responsibility, as is
  the application's use of the flattened sequence.

## Agent-oriented walkthrough

The request shape this demo answers: "build a reusable
tree-processing component whose output length follows its input
tree's leaf count, integrate it into a small Nim application, and
reject invalid host inputs and callback results at the boundary."

1. State the invariant as an indexed family (`tree.ep`): leaf
   index 1, branch index the sum. Proof obligation: none beyond
   the declaration — positivity and index well-formedness are
   checked at declaration.
2. Write the operation as one generic clause definition
   (`flattenMap` in `tree_impl.nim`). Proof obligation: each
   clause's result must inhabit `Vec[B, n]` at the clause's index;
   the branch clause discharges it by appending the two recursive
   results, whose lengths add to the branch index by construction.
3. Declare the runtime mappings and `requireCompiled()`, so a
   definition that cannot lower to Nim fails the build instead of
   silently interpreting.
4. Export only the checked wrappers (`tree_lib.nim`); withhold the
   direct entries by name.
5. Consume from ordinary Nim (`job_plan.nim`), instantiating the
   generic proc explicitly (`flattenMap[string, string](5, plan,
   ...)` — the leaf count is an explicit argument, validated
   against the tree at the boundary).
6. Pin the adversarial cases and the deliberate-mistake diagnostic
   in tests (above), so the boundary behavior is regression
   evidence, not prose.

Expected diagnostics: the drop-subtree mistake fails elaboration
with the `Vec B m` vs `Vec B (add m k)` mismatch; malformed host
interactions raise `ValueError` naming the violated obligation.
This example is hand-authored; no agent-productivity measurement
is claimed.

## Measurements

Recorded 2026-12-18 on the development VM (shared CPU; treat
absolutes as indicative, the shape is the claim). Release build,
balanced trees, `flattenMap[int, int]`:

| leaves | ns/flatten | ns/leaf |
|-------:|-----------:|--------:|
| 16     | 5,208      | 325     |
| 256    | 90,554     | 353     |
| 1,024  | 376,925    | 368     |
| 4,096  | 2,014,646  | 491     |
| 16,384 | 8,182,136  | 499     |

Per-leaf cost grows slowly with size: the branch clause appends
the two flattened halves, so total copying is O(n log n) on a
balanced tree, and each node also pays boundary validation of its
index. Occupied-memory delta over each measurement loop is
dominated by the retained result sequences. Compile time for the
benchmark from a cold nimcache was ~19 s (elaborator closure
included); the generated C for the whole program is ~16.5k lines
and the release binary ~158 KB. These are runtime measurements of
the generated code, not AST counts.

## Limitations

- `Option[List[Nat]]` payloads in the same block as `Vec` are
  blocked by the List/Vec constructor-name collision (#898); the
  structured payload here is `Option[seq[int]]` on the host.
- The leaf index must be spelled `suc zero`; a fixed literal index
  (`Tree A 1`) on a non-nullary constructor is rejected by
  `runtimeIndexedFamily`.
- `flattenMap`'s leaf count and type parameters are explicit at
  Nim call sites (`flattenMap[string, string](5, plan, f)`); the
  count is validated, not inferred from the tree value.
- Append-based flattening is O(n log n) copying on balanced trees
  (O(n²) on degenerate ones); a destination-passing flatten is
  future work, not claimed here.
