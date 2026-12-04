# Proof-preserving refinement as a first-class artifact

Issue #584. Status: schema v1.1 and the strict `.ep` projection emitter are
landed. The v1 reversal shape remains as a compatibility fixture, while the
worked example uses the sound nil-specialized Eq chain.

## What a refinement is

A refinement relates a specification term to a derived term by a chain
of justified steps, where each step carries its proof — not a
generate-then-verify loop that throws the derivation away. The artifact
is the derivation: intermediate terms, the local context each step was
proved in, the lemmas it depends on, and the distinction between states
that are checked and states that are still speculative.

The relation is pointwise equality (`Eq`) unless a step says otherwise.
A step may also be a *backward* step: it introduces a goal (a shed)
instead of discharging one, and the node stays speculative until the
shed is filled and checked.

No new core type theory is needed for v1: every justification kind
below already exists in the checker or the library (`calc.ep`,
`list.ep`, `lib/reverse.ep` from #583).

## Artifact format (v1.1, `eponym.refinement/v1.1`)

A refinement artifact is one JSON file:

```json
{
  "schema": "eponym.refinement/v1.1",
  "program": "reversal",
  "spec": {"file": "lib/reverse.ep", "proc": "reverse"},
  "nodes": [ ... ],
  "projection": {"file": "lib/reverse.ep", "term": "revAcc", "proof": "revAccNil"}
}
```

A node is one of:

| kind | fields | meaning |
| --- | --- | --- |
| `spec` | `term`, `file` | the specification term; the single root |
| `step` | `parent`, `from`, `to`, `telescope`, `toType`, `justification`, `status` | one justified rewrite; `telescope` is an array of `{name, type}` binders in scope for the terms and `toType` is the type of `to` under those binders. `from`/`to` are `.ep` surface terms with explicit type arguments (e.g. `reverse A xs`, not the compact `reverse xs`); the emitter embeds them verbatim, so an artifact that abbreviates them does not elaborate |
| `branch` | `parent`, `note` | an alternative derivation sharing the prefix (a second `step` with the same `parent` is a branch; no separate kind is needed in v1) |

`parent` is the previous node's `id`; the nodes form a DAG (a tree in
v1 — a node has at most one parent, many children). The `from` of a
step must be the `to` of its parent (or the spec term for the first
step); the validator checks this. A step's justification proves
`Eq from to` or its symmetric form — `sym` is free, and the step
records which direction the cited proc proves in its note.

### Justifications

| kind | fields | meaning |
| --- | --- | --- |
| `refl` | — | definitional equality; no lemma |
| `cong` | `ref` | congruence; `ref` names the congruence lemma/proc |
| `trans` | `steps` | a calc chain; `steps` lists the step ids it composes (`calc2`/`calc3`/`calc4` in `lib/calc.ep`) |
| `lemma` | `file`, `proc`, optional `args`, optional `direction` | an already-proved proc; `args` instantiate its binders in order and `direction` is `fwd` (default) or `sym` |
| `induction` | `file`, `proc`, `eliminator`, `motive`, optional `args`, optional `direction` | eliminator application with an explicit motive — the #583 pattern (`listElim` with a Pi motive over the accumulator) |
| `shed` | `goalId` | backward step: introduces a goal; the node is speculative until the shed is filled |

`file`/`proc` references are checked by the validator: the named proc
must exist in the named `.ep` file, and that file must be checked by
the CI matrix (so a `checked` step's justification is kernel-checked,
not merely claimed). A `checked` step may only depend on `checked`
nodes; any node with a `shed` justification, or with a speculative
ancestor, is speculative. The artifact root is `checked` only if every
node on its path is checked.

### Local context and lemmas

Each step records the context it was proved in implicitly: the
`file`/`proc` it cites *is* the context (the proc's binders are the
local context, its body the proof). A step that needs a lemma proved
inside the derivation cites that lemma's proc; the lemma itself is a
node's justification, so proof dependencies are the justification
edges. There is no separate context field in v1 — if a derivation
needs a context that no existing proc captures, that is a gap the
format must grow to express, not something to smuggle into a note.

### Branching and replay

Branching is free: two steps with the same `parent` are two
derivations from one prefix. Replay is re-elaboration in order: check
each node's justification under its cited file, following `parent`
links from the root. The validator (v1) checks structure and
references; full replay — re-elaborating each cited proc — is the
checker's job via the CI matrix, and a replay command that walks the
artifact and re-checks each cited proc in dependency order is a
follow-up (it needs the per-proc checking entry point #585 will use).

### Projection

`projection` names the final executable term and the proc proving it
equal to the spec (`revAcc` / `revAccNil`). The v1.1 emitter generates
one `<step-id>_term` definition and one `<step-id>_eq` certificate per
step, then emits the final derived term. It imports every file cited by
a step or justification, but does not import a file merely to re-define
an emitted proc. Generated terms are elaborated by the normal `.ep`
checker; the emitter never interprets or weakens proofs.

v1 artifacts remain valid under the validator, but cannot be emitted
because they lack the v1.1 telescope and result type.

## Relation to sheds and proof state

The artifact reuses sheds in exactly one place in v1: the `shed`
justification, which names a shed goal id. The shed's own state —
goal, context, status, source anchor — lives in the content-addressed
shed proof state (`src/eponym/shed_state.nim`,
`docs/shed-state-dag.md`); the artifact does not duplicate it. The
v2 step is a `RefinementStep` node kind in `shed_state_dag.nim`, so a
refinement step becomes content-addressed the same way a shed
transition is, and an artifact root becomes a shed proof-state root
the LSP can answer hypotheticals about. That integration is not
attempted here: the shed DAG's node kinds and canonical encoding are
versioned (`eponym.shed.node v1`), and extending them belongs with the
#585 protocol work, which decides what the agent actually asks the LSP
to do with a refinement.

## Worked example

`examples/refinement-reversal.json` records the #583 reversal derivation in
this format: spec `reverse`, the nil instance (`appendNilR`), the nil
specialization of the generalized induction proof (`revAccCorrect`,
`listElim` with a Pi motive), and the projection to `revAcc` certified by
`revAccNil`. The v1 generalization step from `reverse xs` to
`append (reverse xs) acc` was unsound as an `Eq` step: `appendNilR` proves
only the nil instance. Strict emitter elaboration caught this, and the
finding is recorded here rather than hidden. The explicit `generalize`
step kind is issue #609; it is not part of v1.1.

The chain's two forward step proofs compose with `calc2` and then `sym` to
give exactly the statement of `revAccNil`. The emitter preserves the
telescopes, emits checked term and Eq definitions for each step, supplies
all calc endpoints, and applies each cited proof using its own telescope
binders. `cong` justifications use their v1 `ref` field, with `proc` as a
compatibility fallback. It embeds artifact terms verbatim — it never
rewrites, interprets, or abbreviates a term — so the artifact is the
source of the generated code, and an artifact whose terms are not valid
`.ep` surface fails elaboration loudly instead of being silently repaired.

Validate it with:

```
nim c -r tools/check_refinement_artifact.nim examples/refinement-reversal.json
```

The v1 compatibility fixture is `examples/refinement-reversal-v1.json`.
Generate the checked golden outputs with:

```
nim c -r tools/emit_refinement_ep.nim examples/refinement-reversal.json examples/refinement-reversal.generated.ep
nim c -r tools/emit_refinement_ep.nim examples/refinement-trans.json examples/refinement-trans.generated.ep
```

## Non-goals for v1

- No `by ring` or tactic language; `calc2`/`calc3`/`calc4` are the
  transitivity mechanism, and long proofs split into lemma procs per
  the #567 pattern.
- No new relation: steps are pointwise `Eq`. A refinement relation
  (observational / simulation) is a later schema version, if a
  derivation needs one.
- No `.ep` surface syntax for refinements; the JSON artifact is the
  artifact, and `.ep` procs are what it cites.
- No replay command yet (see above).

## Follow-ups

- #590 (`docs/spec-validation.md`): separate evidence that a
  specification matches intent from a checked derivation, with worked
  reversal and logistic/DCP examples.
- #585 (agent protocol): what the agent asks for, step by step, when
  it builds a refinement interactively — including the replay command.
- Shed-DAG `RefinementStep` node kind; artifact root as a proof-state
  root.
- Per-step elaboration cost: #591 measures whether interactive
  per-step checking is feasible; if a step is too expensive to check
  on demand, large justified steps (one lemma proc per step, #567
  pattern) are the mitigation, and the artifact format already
  supports them.
