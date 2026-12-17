# [Eponym](https://github.com/raven6941/eponym)

Loosely, Epigram + Nim ~= Eponym. 
What if we took the influential system built by McBride and McKinna some 20 years ago, and implemented (some of) its ideas in Nim macros/metaprogramming?
Eponym brings dependent types and quantitative type checking to Nim as an embedded DSL, so you can check the parts of a Nim program that benefit from stronger guarantees.

**New here?** Start with the [tutorial](docs/tutorial.md) (from an installed
Nim toolchain to your first checked dependent type, ~15 minutes), look up any
language form in the [surface-syntax reference](docs/surface-syntax-reference.md), and read the
[trust model](docs/trust-model.md) to see what the system checks — and what
is your problem.

See [known limitations](docs/known-limitations.md) for the current Nim
runtime boundary, supported embedding surface, and code-generation gaps.
The [runtime-fragment contract](docs/runtime-fragment-contract.md) states
the finite admitted runtime fragment, and
[boundary costs](docs/boundary-costs.md) records measured crossing costs.
See the [release notes](docs/release-notes.md) for user-visible behavior
changes.

### Deliberate points of departure

QTT instead of ETT. Idris has demonstrated the 0/1/ω approach taken. This allows support for session types, and opt-in checking of the style popularized by rust.

Linear syntax is notably different to compromise with the macro approach to embedding in Nim.

## Use cases

Eponym can encode and check correctness properties on just the libraries and pathways that need it, while code for specific use cases can remain in normal Nim. The examples
show a few useful patterns:

- **Protocol state and message order** — model a session as a type and make
  invalid operations, such as sending after close or accepting a value that
  was not promised, fail during compilation. See
  [`session_types.nim`](examples/embedded/session_types.nim) and
  [`paxos_session.nim`](examples/embedded/paxos_session.nim). The smaller
  [`session_runtime_bindings.nim`](examples/embedded/session_runtime_bindings.nim)
  demo also runs checked sender/receiver roles through Nim channel adapters
  with a small Nat message codec. [`session_tcp_bindings.nim`](examples/embedded/session_tcp_bindings.nim)
  applies the same roles and codec to a loopback TCP socket, returning
  transport and codec failures as explicit result values.
- **Dimensions and shapes** — index vectors and matrices by their dimensions
  so operations like dot product and matrix-vector multiplication require
  compatible sizes. [`units_measure.nim`](examples/embedded/units_measure.nim)
  also demonstrates runtime-parsed unit dimensions, normalization to a
  common unit, and dimension-checked quantity operations.
  See [`convex_opt_vec.nim`](examples/embedded/convex_opt_vec.nim) for checked
  vector and matrix algorithms.
- **Mathematical certificates** — require a proof that an expression follows
  convexity rules before passing it to an optimizer. See
  [`convex_opt.nim`](examples/embedded/convex_opt.nim) and
  [`convex_opt_vec.nim`](examples/embedded/convex_opt_vec.nim).
- **Resource use and borrowing** — check that a borrow is used exactly once,
  that its owner is not used while borrowed, and that the borrow does not
  escape its scope. See [`qtt_borrow.nim`](examples/embedded/qtt_borrow.nim).
- **Interactive proof development** — explore goals and contexts in the
  editor, then refine, finish, or split a proof into cases. See the
  [shed walkthrough](examples/embedded/sheds_walkthrough.nim).
- **Proof-preserving refinement** — record a checked derivation as an
  artifact and verify one of three caller-pinned profiles: reversal v1.1,
  reversal generalization v1.2, or fold fusion v1.1. The consumer check runs
  in a fresh source tree without the producer's worktree state. It checks the
  `.ep` theorem relative to the reported Eponym checker and allowed
  assumptions; it does not certify the host implementation or accept
  arbitrary artifact shapes. See
  [refinement artifacts](docs/refinement-artifact.md).

Most examples show compile-time checking of Eponym models. The runtime bridge
generates typed Nim wrappers for the representation fragment documented on
the [known limitations](docs/known-limitations.md) page: primitive `Int`,
`Nat`, and `Bool`, the unit type, explicitly mapped opaque types, supported
`Sig` pairs and records (including dependent fields validated against
earlier fields), `Vec`/`List`/`Option`, indexed families, generic
definitions over `Univ` binders (emitted as Nim generic procs), and compiled
closure forms, including dependent callable signatures validated per
invocation, returned Pi-valued functions when their flattened representation
is supported, and callable values inside supported `List`, `Vec`, and
`Option` elements. Strict compilation is the default for every
`eponymBlock`: a runtime definition with no supported representation is a
compile error naming the gap, never a silent interpreter fallback;
`compileTimeOnly(name)` is the explicit opt-out for checked definitions
with no runtime API. The admitted fragment is invariant-carrier — the Nim
layout of a value never depends on a runtime value, and dependence becomes
a boundary check — as stated in the
[runtime-fragment contract](docs/runtime-fragment-contract.md), with
per-rule evidence in the
[capability manifest](docs/runtime-capabilities.json) and measured
crossing costs in [boundary costs](docs/boundary-costs.md). Full
checker/runtime parity remains the open target of
[#581](https://github.com/raven6941/eponym/issues/581): shapes that would
change representation with a runtime value (scrutinee-value motives,
non-uniform family parameters, recursive records) are named rejections
pending a separate design decision, not silent gaps. The session runtime demo
connects checked roles to Nim adapters, and
`paxos_session.nim` runs its checked proposer and acceptor through bound TCP
adapters. The QTT borrow callbacks and DCP certificate trees remain checked
at compile time and are marked `compileTimeOnly`: the borrow clients still
need a representation-compiled closure adapter, and the certificates do not
form a runtime API. Separately, `logistic_lbfgs.nim` generates evaluation of
its checked indexed `VExpr`/`CExpr` structure; variable lookup, numeric
primitives, and the optimizer remain host implementations. The bracketed callback in
`linear_handles.nim`, by contrast, is representation-compiled and crosses
the host boundary. The [known limitations](docs/known-limitations.md) page
records these boundaries, which definitions have generated runtime
wrappers, and which parts of the Nim boundary remain trusted or
disconnected.

## Why embedded

Eponym is deliberately *not* a standalone language.
The goal is not to build and grow a full independent compiler, stdlib, package system, community around a new language. Rather, if only _some_ of your program really calls for dependent typing, and some parts are fine with the type facilities already offered by Nim, then an embedded approach allows you to use the dependent types only where needed. I especially hope that libraries can host dependent reasoning, and use cases can get safety benefits whether or not they engage with dependent types directly.

## Writing eponym in Nim code

The `eponymBlock` macro lets you write Eponym directly in Nim:
```nim
import eponym_mac
import eponym_embed

eponymBlock:
  import "lib/nat.ep"   # shared prelude, not a per-file redefinition

  data(Session, Univ):
    proc sendD(A: Univ, k: A -> Session): Session
    proc recvD(A: Univ, k: A -> Session): Session
    proc endS(): Session
  ...
```
- The block uses Eponym's language through Nim-shaped syntax; it does not
  execute arbitrary Nim code. The current accepted forms and the proposed
  pure-Nim-subset experiment are described in the
  [surface-syntax reference](docs/surface-syntax-reference.md) and
  [experiment note](docs/pure-nim-subset-experiment.md). When a definition
  must cross into Nim (or a Nim value or operation into checked code), the
  [boundary decision tree](docs/boundary-decision-tree.md) walks the
  available mechanisms top-down.
- `Univ` is the universe; `?n` introduces named holes and `_` a fresh hole or discard; call syntax for declarations
  (`postulate(Int, Univ)`); `proc` not `def`; `=` not `:=` — it reads
  as Nim, and the elaborator typechecks it at compile time.
- Integer literals overload to `Nat` via `checkTm` (or primitive `Int`).
- Two-layer shape: the checked definitions are the proof layer; the
  surrounding Nim is the running layer. Checked runtime definitions compile
  to native Nim procs through the representation backend, which emits
  direct host code where a representation mapping applies
  (`Int`/`Nat`/`Bool` as `int`, the unit type as `tuple[]`,
  runtime-length `Vec` and `List` as sequences, fixed-length `Vec` at
  supported first-order boundaries as Nim arrays, and `Option` as
  `Option[int]`, with destination-passing folds for sequence eliminators).
  The interpreter and the boxed `Value` backend remain available only
  through explicit non-strict routes (for example `runtimeValue` markers
  and postulate value adapters); an ordinary `eponymBlock` never falls
  back to them silently. One nested `Vec` layer over scalar values maps to
  nested sequences for runtime dimensions, with recursive entry checks; see
  `tests/test_checked_nested_vec_matvec.nim`. Already-supported nondependent
  Pi closures can also be stored and called as `List` or `Vec` elements; see
  `tests/test_list_callable_composition.nim` and
  `tests/test_vec_callable_composition.nim` and
  `tests/test_option_callable_composition.nim`. `runtimeIndexedNat(F)` also
  supports a narrow `F : Nat -> Univ` family with `at(n): F[n]` or
  `atVec(n, xs: Vec Float n): F[n]`, plus `base(): F[zero]`, retaining and
  checking its constructor tag and index. The Vec payload form requires
  `runtimeVector(Vec)` and `runtimeType(Float, float64)`. A typed Nim wrapper
  for a definition needs a runtime representation mapping or codec for its
  type: without one, strict codegen rejects the wrapper instead of silently
  falling back to the interpreter. The logistic AST is an example of a
  checked structure that uses explicit host numerical primitives; see
  `tests/fixtures/embedded_err_574_logistic_checked_ast.nim`.
  Mutually recursive indexed families can opt into
  `runtimeIndexedFamilyGroup(F, G, ...)` for a shared typed node layout,
  checked host boundaries, and direct folds for the supported bounded shape.
  Indexed families also compose inside containers: `Option`/`List`/`Vec`
  elements, Sigma components, and record fields carrying a Nat- or
  Bool-indexed family cross checked boundaries with per-element index
  validation; see `tests/test_indexed_family_containers.nim`.
  Constructor fields built from `Option`/`List`/`Vec`/`Sigma` layers
  around a family member admit at arbitrary depth
  (`Option (List (Pattern n))`), with every leaf validated at its
  expected index; see `tests/test_indexed_family_deep_containers.nim`.
  A parameterized indexed family with uniform Univ parameters
  (`MFam : Univ -> Univ -> Nat -> Univ`) admits through the same
  mapping: its layout template substitutes each instantiation
  argument's carrier at use sites; see
  `tests/test_indexed_family_multi_parameterized.nim`. A
  parameterized unindexed family (`PTree : Univ -> Univ`) and
  mutual-group members sharing one uniform parameter telescope
  admit too; see
  `tests/test_indexed_family_parameterized_unindexed.nim`.
  Computed constructor indices (`Flag (not b)`, `Fam (natMin m n)`,
  `boolElim` conditionals) admit in the same descriptor language;
  see `tests/test_indexed_family_computed_indices.nim`. Defined Nat
  function indices (`DFam (dbl n)`) admit too, evaluated through the
  callee's compiled representation proc;
  see `tests/test_indexed_family_defined_indices.nim`. Mutual
  groups may be Bool-indexed or mix Nat and Bool members;
  see `tests/test_indexed_family_mutual_bool_groups.nim`. Members
  may also mix indexed and unindexed shapes, and a parameterized
  unindexed family may appear as another family's constructor
  payload, concretely instantiated included, with the payload
  node validated at every boundary; see
  `tests/test_indexed_family_unindexed_group_payload.nim`.
  Dependent eliminator motives -- each member's motive result
  mentioning its index, validated per fold node -- admit for
  single families and mutual groups alike; see
  `tests/test_indexed_family_dependent_motives.nim` and
  `tests/test_indexed_family_mutual_dependent_motives.nim`.
  The node carrier is spellable as `<Family>RuntimeNode`
  (generic over parameters), and a grouped cross-family child
  index may be conditional on a Bool argument; see
  `tests/test_indexed_family_conditional_group_carrier.nim`.
  Direct `Nat` wrappers validate non-negative `int` arguments and results;
  exported direct-representation procedures validate `Nat` and Bool-as-`int`
  values at their scalar boundaries. For `Nat` and `Bool` mapped to `int`,
  group boundaries also reject host-mutated invalid values directly and inside
  supported `Vec`, `List`, and `Option`
  payloads ([#734](https://github.com/raven6941/eponym/issues/734)) and
  structurally mapped record/Sigma fields ([#735](https://github.com/raven6941/eponym/issues/735));
  opaque/custom codecs remain explicit trust boundaries.
  `compileTimeOnly(name)` is the explicit opt-out for a checked
  definition with no runtime API.
  `requireCompiled()` remains accepted as a redundant compatibility marker,
  since strict compilation is already the default.
  `-d:eponymCodegenReport` names each definition's backend and why the
  representation backend did not apply where it did not. The
  [known limitations](docs/known-limitations.md) page carries the
  current backend coverage and the trust boundary.
- The headline demos in `examples/embedded/` are built this way:
  `paxos_session.nim` (Paxos as dependent session types with
  unforgeable promise tickets), `convex_opt_vec.nim` (DCP-checked
  logistic regression with dimension-indexed vectors), `qtt_borrow.nim`
  (Rust-style borrow discipline checked at compile time).


## Installation

Prerequisites: Nim 2.4 (tested with 2.4.0 via
[choosenim](https://github.com/dom96/choosenim)) and nimble. Older
2.x versions may work but are untested.

```sh
nimble install https://github.com/raven6941/eponym   # until the package is published
nimble install eponym        # from the nimble package directory (once published)
# or, from a checkout of this repo:
nimble install
```

Note: installing from the URL tracks the default branch until the
first release is tagged, so repeat installs can move under you.

This installs the production modules (`src/eponym/`, issue #189) and the
Eponym prelude (`lib/*.ep`) into the nimble package directory. Experimental
code under `src/experimental/` is deliberately not installed.

To use Eponym in your own project:

```nim
import eponym_mac   # eponymBlock macro
import eponym_embed

eponymBlock:
  import "nat.ep"   # resolves relative to THIS Nim file first
  runtimeType(Nat, int)
  proc two(): Nat = suc (suc zero)

echo two()   # 2
```

Relative `import "x.ep"` paths first resolve beside the Nim file containing
the block, then fall back to the installed package's `lib/` directory. You
can use a project-local `.ep` file to override a prelude by keeping the same
relative path, or use an absolute import path for an explicit location. See
`examples/embedded/` for complete examples of ordinary Nim programs using
Eponym-checked definitions.

Note: on first install nimble may prompt about a package-list download or
about `src/eponym/lib` — answer yes / continue; the prelude is installed
from the package root's `lib/` directory. Eponym's property-test library is
not needed to install or use Eponym; the CI script installs it separately.

## Building

Requires Nim 2.x (built with 2.4.0 via
[choosenim](https://github.com/dom96/choosenim)).

The CI matrix is the single source of truth (`.github/workflows/ci.yml`
just calls it); run it locally before every merge:

```sh
export PATH=$HOME/.nimble/bin:$PATH
sh tools/ci-local.sh
```

To build and run one suite while developing (flags from
`tools/ci-local.sh`):

```sh
export PATH=$HOME/.nimble/bin:$PATH
P="--path:src --path:src/eponym"
nim c -r --hints:off $P src/eponym/elab.nim   # build + run one test suite
nim c -r --hints:off $P tests/run_examples.nim            # 59 .ep examples
nim c -r --hints:off $P tests/fuzz_soundness.nim -- --seed 424242 -n 1000
# (src/eponym/lsp.nim is built but not run: it is a server that blocks on stdin.)
```

## REPL

An interactive read-eval loop — the fastest edit-check cycle for trying a
definition, querying a type, or evaluating a term:

```sh
P="--path:src --path:src/eponym"
nim c --hints:off $P src/repl.nim
./src/repl
```

```
eponym> :load lib/nat.ep
add : Pi(Nat, m. Pi(Nat, n. Nat))
...
eponym> proc two : Nat = suc (suc zero)
two : Nat
eponym> :type (add two two)
Nat
eponym> :eval (add (suc zero) two)
(suc (suc (suc zero)))
eponym> :quit
```

Commands:
- `:type <tm>`,
- `:eval <tm>` (weak-head normal form),
- `:load<file.ep>`,
- `:help`,
- `:quit`. 

Anything else is Eponym source: declarations
elaborate into the persistent session and stay in scope; multi-line
declarations work, and errors print as located messages without killing the
session. A scripted session is exercised in CI (`tests/repl_session.sh`).

## Examples

Three kinds, reflecting the project's dual nature as both a standalone
elaborator and an embedded Nim library:

- **`examples/ep/`** — 59 documented `.ep` surface-syntax programs,
  the elaborator's regression suite (run by `tests/run_examples.nim`),
  from basic `twice` through indexed `Vec` with `append` to
  negative cases for the session-type and borrow demos.
- **`lib/`** — the shared prelude: core types and lemmas (`nat.ep`,
  `bool.ep`, `list.ep`, `vec.ep`, `eq.ep`, `nat_lemmas.ep`), proof
  helpers (`calc.ep`, `order.ep`, `schemes.ep`, `schemes_vec.ep`), and
  DSL cores (`session.ep`, `convex.ep`, `borrow.ep`, `linear.ep`,
  `typestate.ep`, `units.ep`, `usage.ep`, `option.ep`, `float.ep`,
  `text.ep`, `debug.ep`, `nat_to_int.ep`, `int_to_nat.ep`). See
  [lib/README.md](lib/README.md) for the module list. Pulled in with
  `import` declarations (paths relative to the importing file).
- **`examples/embedded/`** — ordinary Nim programs whose Eponym-checked
  definitions are elaborated by `eponymBlock` at compile time, then used
  from plain Nim: Paxos, DCP convex optimization, QTT borrow-checking,
  session types, sensor fusion. Each has header comments explaining
  what the dependent types are buying.  

## Editor support

Eponym includes a Language Server Protocol (LSP) server and a [VS Code
extension](https://marketplace.visualstudio.com/items?itemName=raven6941.eponym-sheds) for interactive development with sheds. The extension shows each
goal with its context in an inline 2D view, and provides seven checked proof
actions — Intro, Construct, Apply, Rewrite, Refine, Give, and Case-split —
plus three commands for viewing and arranging the shed layout. These actions
create checker-validated proof-state branches. Undo selects a known prior
state immediately; save the chosen source projection to persist it and refresh
the sidecar.

In standalone `.ep` files, hovering a checked definition name shows its
Eponym type and reachable term-level postulate dependencies. In Nim files,
hovering a checked declaration shows the generated Nim signature, checks, and
trust boundaries from its enclosing `eponymBlock` when its metadata sidecar
is available. The same report lists reachable postulates used by the checked
term and whether the definition is marked `compileTimeOnly`; the list is
derived from checked dependencies and omits unrelated block postulates.

- Try the [shed walkthrough](examples/embedded/sheds_walkthrough.nim) for
  guided examples of the editor actions.
- Find setup and usage instructions in the [VS Code extension guide](editors/vscode/README.md)
  and [user guide](editors/vscode/USER_GUIDE.md).
- Browse the [extension source](editors/vscode/).
- The Nim LSP implementation is in [`src/eponym/lsp.nim`](src/eponym/lsp.nim).

<img width="520" height="289" alt="Screenshot 2026-10-17 at 9 44 08 AM" src="https://github.com/user-attachments/assets/cab4c01c-d761-4d11-9f9a-2bc5c9e2e54f" />
*example shed view*

## Trust model

[docs/trust-model.md](docs/trust-model.md) states what the system checks and
guarantees — and what is your problem. Strict positivity of `data`
declarations (#33), mutual-recursion termination (#42), and the universe
hierarchy (#52) are now checked at elaboration time. What remains your
problem: arbitrary type-level host programs, which may not terminate, and
the soundness of `postulate`d primops.  

## Layout

- `src/eponym/elab.nim`, `unify.nim`, `preterm.nim`, `parse_surf.nim` —
  the elaborator; `kernel_check.nim` — the independent LCF-style kernel
  that re-checks every elaborated core term; `usage_check.nim` — the QTT
  quantity discipline; `codegen.nim` and `derive_repr.nim` — code
  generation (Value and representation backends); `mutual_termination.nim`
  — size-change termination for mutual blocks; `erasure.nim` — the
  erasure pass; `eponym_embed.nim` — the runtime bridge.
- `src/eponym/eponym_init.nim` — initial-encoding ETT (de Bruijn AST,
  evaluator, `infer`/`check`/`areEqual`). The elaborator's target.
- `src/eponym/eponym_mac.nim` — the `eponymBlock` macro.
- `src/eponym/lsp.nim` — language server (Experiment 7).
- `src/experimental/` — code not on production paths, including the
  finally-tagless ETT (`eponym.nim`), the surface-syntax macro layer
  (`mac_surf.nim`), and the relational and staged elaboration routes.
- `tools/ci-local.sh` — the CI matrix (single source of truth; the GitHub
  workflow just calls it).
- `plan.org` — experiment plan and research tracks.
- `decisions.org` — design decision log.
- `research.org` — the driving question.
- [`.github/ISSUE_TRIAGE.md`](.github/ISSUE_TRIAGE.md) — issue labels, evidence
  status, and claiming conventions.
