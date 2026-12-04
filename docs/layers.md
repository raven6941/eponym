# Production and experimental code

Eponym's production language and tooling live under `src/eponym/`. Research
prototypes live under `src/experimental/` and are not required to use the
embedded language. The separation is by support and dependency status, rather
than a stack where experimental staging and relational engines underpin the
product.

## Production package

`src/eponym/` contains the language implementation and supported tooling:

- `parse_surf.nim`, `preterm.nim`, `elab.nim`, `unify.nim` — shared surface
  parser and bidirectional elaboration for `.ep` modules and Nim embedding.
- `eponym_init.nim`, `kernel_check.nim`, `usage_check.nim` — core terms,
  independent kernel audit, and quantitative usage checking.
- `eponym_mac.nim`, `eponym_embed.nim`, `codegen.nim`, `derive_repr.nim` —
  Nim macros, runtime boundary, representation derivation, and generated
  runtime code.
- `lsp.nim`, `sheds.nim`, `shed_state.nim`, `shed_layout.nim`,
  `shed_state_dag.nim` — language server and interactive proof editing.

The dependency rule is that these modules must not import from
`src/experimental/`. The production pipeline is described in
[`src/eponym/README.md`](../src/eponym/README.md); user-visible runtime and
trust boundaries are described in the [known limitations](known-limitations.md)
and [trust model](trust-model.md).

## Experimental and historical code

`src/experimental/` contains code that no production entry point imports.
It includes relational elaboration and miniKanren under
`src/experimental/relational/`, staging and residual-code experiments under
`src/experimental/staging/`, plus superseded prototypes and probes. These
experiments may inform future designs, but they are not product dependencies
or supported alternatives to the production elaborator and code generator.

Experimental code graduates only when a production path adopts it. The move
and its dependency changes should be explicit, with this page updated in the
same change. See [`src/experimental/README.md`](../src/experimental/README.md)
for the directory's graduation rule.

## Document ownership

- This page describes production versus experimental ownership and dependency
  boundaries.
- [`PLAN.md`](../PLAN.md) describes current architecture, roadmap, and status.
- [`src/eponym/README.md`](../src/eponym/README.md) describes implementation
  modules and the elaboration pipeline.

Keep these views synchronized when modules move, experiments graduate, or
architecture and roadmap status change.
