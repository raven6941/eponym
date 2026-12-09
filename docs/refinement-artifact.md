# Proof-preserving refinement as a first-class artifact

Issue #584. Schema v1.1 and its `.ep` projection emitter are landed. The
strict reversal verifier from #586 and fresh-consumer demonstration from
#592 are also landed. Schema v1.2 adds an explicit, instance-checked
generalization transition. The verifier currently accepts three fixed
profiles: reversal v1.1, its accumulator generalization v1.2, and one
non-reversal fold-fusion v1.1 artifact.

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

`file`/`proc` references are checked structurally: the named proc must
exist in the named `.ep` file. The validator does not establish that the
proc proves the recorded equality, and a node's `status: "checked"` is
artifact metadata, not a verification result. The generated `.ep` must be
elaborated by Eponym's checker; strict acceptance additionally requires the
source pins and policy described below. A `checked` step may only depend on
`checked` nodes; any node with a `shed` justification, or with a speculative
ancestor, is marked speculative. These status fields do not replace replay
or kernel checking.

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
derivations from one prefix. The structural validator checks structure
and references. The agent protocol's `eponym/replay` action re-elaborates
cited source files, but deliberately reports `sources-checked-unverified`;
it does not claim that a projection was checked. The strict CLI below accepts
only explicitly pinned artifact profiles and checks their proof chains and
projection witnesses through the Eponym checker and kernel.

### Projection

`projection` names the final executable term and the proc proving it
equal to the spec (`revAcc` / `revAccNil`). The v1.1 emitter generates
one `<step-id>_term` definition and one `<step-id>_eq` certificate per
step. Generated terms are elaborated by the normal `.ep` checker; the
emitter never interprets or weakens proofs.

## Strict verification profiles

`tools/verify_refinement_artifact.nim` accepts three narrow profiles, including
two reversal profiles:
`examples/refinement-reversal.json` with
`examples/trust-policies/reversal-v1.json`, and the v1.2 generalized reversal
with `examples/trust-policies/reversal-v1.2-generalize.json`. The v1.1
profile composes its two generated step certificates into an `Eq` theorem
from `reverse A xs` to `revAcc A xs (nil A)`. The v1.2 profile allows only
the accumulator generalization whose recorded instance is `acc = nil A`,
then specializes the generalized induction step at that instance. Both
profiles also check `revAccNil` in the reverse direction against the exact
claim type. The generated declarations go through Eponym's ordinary
elaboration/kernel path using the same imported definitions the artifacts
cite.

Each policy pins checker identity (verifier, emitter, elaborator, codegen,
kernel, and Nim version), as well as artifact SHA-256 and the `.ep` import
closure. The reversal policies pin the five-file closure (`calc.ep`, `eq.ep`,
`list.ep`, `nat.ep`, and `reverse.ep`).
Its `spec` entry pins both the selected `reverse` definition and the SHA-256
of its source file; verification requires that identity to equal the
`sourceHashes` entry for `lib/reverse.ep` and reports it in the result.
It allows the complete reachable postulate set: type formers `Eq` and `List`,
plus the term-level constructors `cons`, `nil`, and `refl`. The verifier rejects
an unpinned import or any other reachable postulate.
The policy's digest must come from a caller-trusted configuration. Do not
compute it from an untrusted policy file at the time of verification.

### Fold fusion v1.1 (#662)

The third profile verifies the concrete `mapThenLength xs = lengthAfterMap
xs` projection in `examples/refinement-fold-fusion.ep`, using the general
`cataMapFusion` theorem from `lib/schemes.ep`. This is a second program
profile, not general acceptance for arbitrary v1.1 artifacts. The profile
requires exactly one checked step with the pinned `cataMapFusion`
specialization, the telescope `(xs:List Nat)`, and the named
`mapThenLengthProof` projection witness. It rejects changed endpoints,
arguments, node order, or projection names.

Each accepted profile's caller policy pins the artifact, the source identity,
the complete Eponym import closure, the verifier/emitter/elaborator/codegen/
kernel source hashes, a `checker.sourceHashes` pin for every Nim file in
the verifier's transitive import closure (exact set; missing, extra, or
mismatched pins are rejected; the hashes are embedded at compile time, so
a stale verifier binary cannot accept pins refreshed for checker sources
it was not built from), the Nim version, and the reachable assumptions. The
fold-fusion profile's assumptions are `Eq`, `List`, `Nat`, `cons`, `nil`,
`refl`, `suc`, and `zero`. The fresh-consumer test verifies the policy-pinned
artifact without producer state or `.git` metadata. The profile demonstrates independent
checking of one non-reversal calculation; it does not make the verifier a
general artifact checker.

```sh
nim c -r --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-fold-fusion.json \
  examples/trust-policies/fold-fusion-v1.json \
  65e29676919d5ce10bd832fdfb4ee9bb22b967c7970a8bf7b3d728665e2c0ed3
```

```sh
sha256sum examples/trust-policies/reversal-v1.json
nim c -r --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal.json \
  examples/trust-policies/reversal-v1.json <caller-pinned-policy-sha256>

sha256sum examples/trust-policies/reversal-v1.2-generalize.json
nim c -r --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal-v1.2.json \
  examples/trust-policies/reversal-v1.2-generalize.json \
  358ae6e8d6abd3c077563ece5330e36e125d9ae2ba2ca088730c60e091f9067a
```

The JSON result includes artifact, policy, spec, and source hashes; the actual
reachable assumptions; and the verifier commit and source hashes. Its stable
`acceptanceScope` object separates the result established by the checker from
remaining trust claims: `proof` is verified relative to the pinned policy,
while `specificationFidelity` is assumed, and `nimCodegen`, `hostAdapters`,
and `runtimeBehavior` are not verified or established. Consumers must trust
the reported Eponym checker/kernel and the caller-pinned policy. The verifier
establishes the checked `.ep` theorem relative to that trust base. It does not
verify Nim wrappers or host adapters, or connect the mathematical
specification to host runtime semantics; those remain separate trust
evidence as described in `docs/spec-validation.md` and `docs/trust-model.md`.

The current strict profiles cannot verify host adapters. They therefore
reject any artifact or trust-policy field whose name contains `adapter`,
including an allowance list. This is fail-closed behavior: adapter metadata
must not appear to have been accepted merely because the checked `.ep`
theorem passed. The report continues to mark `hostAdapters` as
`not-verified`.

The trust-policy schema is closed at the top level and in its fixed objects
(`artifact`, `spec`, `checker`, `projection`, and `claim`). Unknown fields are
rejected, so a policy cannot carry an unsupported assurance claim that the
verifier silently ignores. `sourceHashes` remains a path-to-digest map.

The strict verifier also rejects unknown fields in the artifact itself,
including nested specification, node, telescope, justification, and projection
objects. The general artifact format may carry more metadata, but the current
acceptance profiles do not assign semantics to it. Requiring an explicit
schema update before such fields can be used prevents a producer from adding
an assurance-looking claim (for example, about runtime behavior or trusted
proof dependencies) that the verifier ignores.

### Independent consumer run (#592, #662)

A consumer needs a checkout containing the verifier and kernel sources, the
five pinned `.ep` sources, the artifact, and the matching trust policy. It
does not need the producer's worktree, process, cache, or generated proof
state. `tests/test_refinement_consumer.sh` compiles and verifies the two
reversal profiles and the fold-fusion profile in a fresh source tree without
`.git` metadata.

```sh
nim c -r --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal.json \
  examples/trust-policies/reversal-v1.json \
  1d8f756d783709e9b24d5035fd76ab47511a600c59176ef4ce74b0fe138a3e88
```

The final argument is the consumer's pinned policy digest. Obtain it through
a channel the consumer trusts; calculating a digest from an untrusted policy
file at verification time would not pin that policy. CI exercises the same
command from a temporary source tree with no `.git` directory and only the
files listed above. It accepts only when the source chain composes to the
policy claim and the named projection witness checks against the same `Eq`
type. The report identifies the checker and source hashes and lists the
reachable postulates. A consumer still trusts the verifier/kernel
implementation, the specification's fidelity to intent, and the policy hash
and contents. This check does not establish that generated Nim code or host
adapters implement the checked definitions at runtime.

Other schemas, speculative or shed nodes, branches, and non-reversal
artifacts outside the pinned fold-fusion profile fail closed. General v1.1
replay and policy coverage remain future work.

v1 artifacts remain valid under the validator, but cannot be emitted
because they lack the v1.1 telescope and result type.

## Generalization transition (v1.2, `eponym.refinement/v1.2`)

Accumulator-style calculation often proves a more general statement than
the current goal. A generalize transition records that move without
claiming an equality between the original term and the term with a free
new variable. The v1.2 `spec` object records the root `term`, its `type`,
and the root `telescope`. Every step has a `stepKind`: `rewrite` preserves
its parent's telescope; `generalize` extends it with fresh trailing
binders and records an `instance` mapping for every added binder.

For example, the reversal derivation can generalize
`reverse A xs` to `append A (reverse A xs) acc` with the instance
`acc = nil A`. Its checked obligation is only
`Eq (List A) (reverse A xs) (append A (reverse A xs) (nil A))`, which
`appendNilR` proves in the parent telescope. It does not claim that
`reverse A xs` equals `append A (reverse A xs) acc` for arbitrary `acc`.
The following `revAccCorrect` step is checked under the extended
telescope, then the emitter specializes it at the recorded instance
before composing the chain. Eponym's ordinary elaborator and kernel check
the generated instance equality and composed theorem.

```json
{
  "schema": "eponym.refinement/v1.2",
  "spec": {
    "file": "lib/reverse.ep", "proc": "reverse",
    "term": "reverse A xs", "type": "List A",
    "telescope": [{"name":"A","type":"Univ"}, {"name":"xs","type":"List A"}]
  },
  "nodes": [
    {"id":"rev-spec", "kind":"spec", "status":"checked",
     "file":"lib/reverse.ep", "term":"reverse A xs"},
    {"id":"generalize-acc", "kind":"step", "stepKind":"generalize",
     "parent":"rev-spec", "status":"checked",
     "from":"reverse A xs", "to":"append A (reverse A xs) acc",
     "toType":"List A",
     "telescope":[{"name":"A","type":"Univ"}, {"name":"xs","type":"List A"},
                  {"name":"acc","type":"List A"}],
     "instance":{"acc":"nil A"},
     "justification":{"kind":"lemma", "file":"lib/list.ep",
                      "proc":"appendNilR", "args":["A","reverse A xs"],
                      "direction":"sym"}}
  ]
}
```

The validator requires the parent telescope to be an exact prefix, all
new binders to be fresh, and the instance to map exactly those binders.
The generated instance helper gives Eponym's checker the declared binder
types and parent context, so ill-typed instance terms fail elaboration.
Proof mismatch also fails: the cited proof must establish the equality
after applying the instance. The validator checks structure; it does not
check those typing or proof obligations by itself. The v1.2 emitter currently
supports linear chains of at most four steps, keeps the value type
invariant across a generalize transition, and accepts `refl`, `lemma`,
`cong`, or `induction` as step justifications. This is the initial
accumulator-generalization profile; broader dependent instances and
branching remain future work.

The strict source-pinned verifier and independent-consumer harness accept the
v1.1 reversal and fold-fusion profiles, plus the specific v1.2
reversal-generalize profile in
`examples/trust-policies/reversal-v1.2-generalize.json`. That profile permits
only the recorded `acc = nil A` instance, the checked `appendNilR` step, and
the generalized `revAccCorrect` step. The emitter generates the generalize
equality at that instance, specializes the second step through it, and the
verifier kernel-checks a policy-bound chain against the named projection.
Other v1.2 artifacts and transitions remain unsupported; changing the schema
version alone does not enable them. The v1.1 artifact and generated outputs
remain unchanged.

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
- No general DAG replay or universal trust-policy command yet; the strict
  verifier described above is limited to the pinned reversal profile.

## Follow-ups

- #590 (`docs/spec-validation.md`): separate evidence that a
  specification matches intent from a checked derivation, with worked
  reversal and logistic/DCP examples.
- #585 (agent protocol): what the agent asks for, step by step, when
  it builds a refinement interactively; source-only replay remains explicitly
  unverified outside the strict reversal profile.
- Shed-DAG `RefinementStep` node kind; artifact root as a proof-state
  root.
- Per-step elaboration cost: #591 measures whether interactive
  per-step checking is feasible; if a step is too expensive to check
  on demand, large justified steps (one lemma proc per step, #567
  pattern) are the mitigation, and the artifact format already
  supports them.
