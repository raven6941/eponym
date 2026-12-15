# Agent-facing protocol

This document specifies the headless agent surface for Eponym's existing LSP
server. It is deliberately an adapter over the state-addressed shed DAG, not a
second proof-state model.

## 1. Transport and state model

The server speaks JSON-RPC 2.0 over stdio with `Content-Length` framing. The
framing implementation is `readMessage`/`writeMessage` in
`src/eponym/lsp.nim:110-126`; the existing server loop is at
`src/eponym/lsp.nim:3508`. Agent methods use the existing `eponym/` prefix.
Terms remain surface-syntax strings and are re-parsed by the server.

The client first sends `textDocument/didOpen`, then
`eponym/createShedState` with `{textDocument:{uri}}`. The result contains a
content-addressed `stateId`, serialized nodes, environment fingerprint, and
goals `{goalId,name,goal,context,status,nimLine,nimCol}`. A client may send
returned nodes back when a server does not have them.

`eponym/queryShedStateActions` accepts `{textDocument,stateId,goalId,nodes?}`
and returns action descriptors with a `committed` flag, or
`{needsNodes,stateId}`. The client chooses
an action and calls `eponym/transitionShedState` with
`{textDocument,stateId,goalId,action:{id,arguments},nodes?}`. A successful
transition returns `successorStateId`, `transitionId`, changed DAG `nodes`, an
edit and document text, successor goals, validation
`{accepted,status,yellowCount}`, and `subSheds`. The transition is hypothetical:
the client adopts the successor root and applies the returned document text;
the server does not accept it as a linear history. Saving recompiles the file
and refreshes its sidecar. `eponym/commit` records a fully checked, adopted
successor root as the document's current accepted root. The full agent loop —
inspect, discover, apply a lemma, adopt, commit — is demonstrated in
`tests/test_agent_protocol_demo.nim`. The separate-process stdio flow in
`tests/test_agent_protocol_stdio.nim` also asks `eponym/define` to propose a
checked lemma, lets the client persist the returned text, imports it into a
Nim `eponymBlock`, applies it to the open goal, recompiles the adopted source,
and commits that checked root.

The transition request validates that `params` and `action.arguments` are
objects, that `action.id` is a string, and that `textDocument.uri`, `stateId`,
and `goalId` are strings. Malformed envelopes return the structured
`action-arguments` diagnostic before proof-state lookup.
`queryShedStateActions` similarly validates its params object and the URI,
state ID, and goal ID string fields before resolving the state.
`commit` validates its params object, URI/state ID strings, and optional node
array before restoring a state. `replayShedTransitions` validates its params
object, URI/state ID strings, required steps array, and optional node array
before replaying; malformed routing data returns `action-arguments` before
document or proof-state lookup.
The source-oriented `define` and `replay` methods validate that `params` is an
object and that each required and optional field has the expected JSON type;
`define.kind` must be `proc` or `lemma`. Invalid requests return
`action-arguments` before source generation or artifact inspection.

The existing adapters `eponym/shedStateLayout`, `eponym/refineShed`,
`eponym/introShed`, `eponym/availableShedActions`, and related shed methods
remain available. Their disk-backed behavior is implemented around the pure
plans such as `refineShedPlan` (`src/eponym/lsp.nim:906`),
`refineFromContextShedPlan` (`:1315`), and
`refineEqualityShedPlan` (`:1441`). The legacy server-owned
`submitShedAction` surface is not part of this protocol.

Goal IDs are derived from the document root and therefore change on any edit.
Across recompiles, agents re-identify a goal by `(file, shed name, position)`;
they must not persist a goal ID across edits.

### 1a. `eponym/applyLemmaShed`

Input:

```json
{"stateId":"…","goalId":"…","lemma":{"file":"…","proc":"…","arguments":["n"]},"nodes":[…]}
```

`textDocument.uri`, `stateId`, and `goalId` must be JSON strings. Invalid or
missing routing fields return the structured `action-arguments` diagnostic
before the server attempts to resolve the proof state.

`nodes` is the optional rehydration array shared with the state-addressed
trio: a client whose server does not hold the root sends the nodes with the
request, and an unknown root without nodes returns `needsNodes` instead of
an error. This applies a named lemma proc as the goal's term. Optional
`lemma.arguments` is an ordered array of Eponym term strings; the server
parenthesizes each term when constructing the application. For example,
`identityLemma` with `arguments: ["n"]` produces `identityLemma (n)`, and the
checker decides whether the proc and supplied terms fit the goal. `lemma.file`,
`lemma.proc`, and any supplied arguments are stored on the transition node as
caller-supplied derivation provenance. The citation does not authorize the
lemma or prove that the named file declares it; the proc must be in scope in
the document's module, and the checker validates the elaborated term. No text
heuristic is consulted: a proc that is not in scope,
or one the checker rejects, fails through elaboration, not through a filename
search.

The result has the same successor/transition/edit/goals/validation/subSheds
shape as `transitionShedState`. A rejected application is a proposal
failure: it changes no source, sidecar, accepted state, or DAG root.

This is NOT an occurrence rewrite. A true rewrite — naming a lemma and
rewriting the goal at a selected occurrence, with equality transport — is
`eponym/rewriteShed`, specified in §3; it generalizes
`refineEqualityShedPlan` (`src/eponym/lsp.nim:1441`) from server-discovered
context hypotheses to an agent-named proc, reusing its occurrence
enumeration and `replaceOccurrenceAt` (`src/eponym/lsp.nim:486`).
`applyLemmaShed` takes no `occurrence` parameter.

## 2. Structured diagnostics

Agent-method failures retain JSON-RPC `-32601` (unknown method) and `-32602`
(invalid request/action) and carry `data`:

```json
{"code":"unknown-state","message":"…","location":{…},"expected":"…","hint":"…"}
```

`location`, `expected`, and `hint` are omitted when unavailable. Stable codes:

* `unknown-state` — state root is absent or cannot be restored;
* `unknown-goal` — goal is absent from that root;
* `stale-environment` — document, sidecar, or environment fingerprint changed;
* `action-unavailable` — action is not an affordance of the selected goal;
* `action-arguments` — arguments do not match the affordance;
* `elab-failed` — checking, parsing, or the selected plan failed.

`eponym/rewriteShed` (§3) uses `rewrite-no-match` — the
named lemma has no checked occurrence; `rewrite-ambiguous-occurrence` —
the supplied selection leaves more than one candidate. `eponym/commit` uses
`commit-open-goals` for an incomplete root and `commit-not-adopted` when the
client has not synchronized the returned source.

The checker may put the wanted goal type in `expected` and one actionable
suggestion in `hint`; absent values are omitted rather than sent as empty
strings. Standard LSP method errors keep their existing contract.

## 3. Named equality rewrite

`eponym/rewriteShed` accepts:

```json
{"textDocument":{"uri":"file:///…"},"stateId":"…","goalId":"…",
 "lemma":{"file":"…","proc":"addZeroLeft","arguments":["n"]},
 "direction":"forward",
 "occurrence":0,"nodes":[…]}
```

`nodes`, `direction`, `occurrence`, and `lemma.arguments` are optional. The
named proc, applied to the supplied terms in the selected goal's context,
must have a checked `Eq A x y` type. With no arguments, it must be a
zero-argument equality proof as before. The server enumerates checked endpoint
occurrences and builds the `eqElim` transport using the same plan as
interactive rewrite. `direction` is `forward` or `reverse`; `occurrence` is a
zero-based preorder index among matching occurrences. Omitting either is
accepted only when the remaining selection identifies one candidate;
ambiguous requests return `rewrite-ambiguous-occurrence`. The lemma file,
proc, and supplied arguments are recorded in the transition arguments. A
rejected rewrite changes no source, sidecar, accepted state, or DAG root.
Postulated equality proofs remain trusted assumptions; the protocol does not
certify their host behavior.

`define {file,name,type,term?,kind}` appends an agent-named definition or lemma
to that `.ep` file, then re-elaborates the proposal in memory to check it; the
agent names the file and no new file format is introduced. The result returns
`documentText`; saving remains an explicit client adoption step. `kind` is
`proc` or `lemma` (both use the existing `proc` surface declaration), and an
omitted term proposes `_`.

`replay {artifact,baseDir?}` walks parent and trans-step dependencies before
re-elaborating each distinct cited `.ep` file in first-use order. It checks
that cited procedures exist in their file. Relative paths resolve against
`baseDir` (default: current working directory). A per-procedure checking
entry point does not yet exist, so whole-file re-elaboration is the fallback.
This is source validation only: replay does not verify that the artifact's
projection proof proves its term or that the proof follows from the spec and
steps. A successful result reports `status: "sources-checked-unverified"`,
`sourceFilesChecked: true`, and `projectionVerified: false`; each file entry
uses `sourceFileChecked: true`. It intentionally does not return an ambiguous
`checked: true`. Consumers must not treat this response as proof acceptance.
The `eponym/replay` method accepts the artifact form. State-transition
transcripts are handled by the separate `eponym/replayShedTransitions`
method below.

`eponym/replayShedTransitions` re-executes a transcript of checked state
transitions against a supplied initial `stateId` and its
optional Merkle `nodes`. Each step names a goal by its stable shed name and
contains the original `{id,arguments}` action. The consumer should also pin
`expectedSuccessorStateId` for each step; a mismatch returns the structured
`replay-state-mismatch` error. The initial state must match the synchronized
document and current `.nim` file. The server runs the transcript on a private
session copy, checking every action through the usual state-action path, and
returns the per-step results, final state ID, and resulting source. It does
not mutate the live server document or accepted-root record, including when a
step fails. A transcript may also use action IDs `applyLemmaShed` and
`rewriteShed` for the corresponding named-protocol operations. Their
`arguments` object contains the same operation-specific fields as that method
request after omitting `textDocument`, `stateId`, `goalId`, and `nodes`; for
example, `applyLemmaShed` takes `{lemma:{file,proc,arguments?}}`, while
`rewriteShed` takes `{lemma:{file,proc,arguments?},direction?,occurrence?}`.
Each such step is rechecked through its existing checked protocol path and is
still guarded by `expectedSuccessorStateId`. Refinement artifact projection
claims remain a separate path.

`RefinementStep` nodes are content-addressed in the shed-state DAG in the same
way as shed transitions (see `docs/refinement-artifact.md`).

`eponym/commit` accepts:

```json
{"textDocument":{"uri":"file:///…"},"stateId":"…","nodes":[…]}
```

`nodes` is the optional rehydration array. The server restores and validates
the root, requires it to have no remaining goals, checks every retained
generated Eponym source for errors and open holes, and requires its source
text to match the currently synchronized document. Only after all checks pass
does it record `stateId` as the document's current accepted root and return
the adopted text plus an `eponym.checked-state-receipt/v1`. The receipt binds
the state ID to SHA-256 digests of the document and retained generated Eponym
sources. Its `assurance` is `server-checked-state-only` and
`strictArtifactVerified` is false: the receipt records which source the LSP
checked, but does not prove a refinement claim or apply a trust policy. A
failed proposal does not replace the previously accepted root. Commit remains
an in-memory server acknowledgment: it does not write the file or emit a
refinement artifact, and its accepted-root record is lost when the server
exits. The strict refinement artifact verifier is a separate
consumer-facing path.

`tests/test_agent_fold_fusion_consumer.nim` is the agent-produced
producer-to-consumer slice under #811. The producer applies the caller-pinned
`mapThenLengthProof` to a Nim goal (a rejected lemma application first leaves
the accepted source unchanged), adopts and recompiles the result, commits it,
and persists a bundle through the public exporter tool. The bundle schema,
`eponym.agent-refinement-bundle/v1`, is the public handoff format: the exact
Nim `document`, `proofSource`, refinement `artifact`, trust `policy`, the
full `.ep` source closure in `sources`, and the `producerReceipt`, each file
as a relative materialization `path` plus its exact `source` text.

`tools/export_agent_bundle.nim` is the producer side. Given a producer
root whose layout already matches the artifact and policy pins, it reads
the exact document, proof source, artifact, policy, `.ep` source closure,
and checked-state receipt files, validates them through the same
`tools/agent_bundle.nim` module the consumer uses (relative
non-traversing paths, no duplicate paths, a receipt naming this exact
document, artifact/policy pins matching the bundled paths), refuses to
overwrite an existing bundle, and writes the bundle JSON. Its summary
prints the policy SHA-256 for the caller to compare against the policy
they authorized; export itself establishes no trust, and a consumer must
pin the digest from a trusted source outside the bundle, never from the
bundle or the export summary alone:

```sh
nim c -r --path:src --path:src/eponym --path:tools \
  tools/export_agent_bundle.nim <producer-root> <bundle-out.json> \
  --document=<relative .nim path> --proof-source=<relative .ep path> \
  --artifact=<relative .json path> --policy=<relative .json path> \
  --receipt=<relative .json path> [--source=<relative .ep path> ...]
```

`tools/accept_agent_bundle.nim` is the consumer side:

```sh
nim c -r --path:src --path:src/eponym --path:tools \
  tools/accept_agent_bundle.nim <bundle.json> <consumer-root> \
  <expected-policy-sha256>
```

The bundle is untrusted producer output. The tool rejects duplicate JSON
keys, unknown or missing fields, non-relative or traversing paths, duplicate
paths, a receipt that does not name this exact document, and a document that
does not import the bundled proof source (so a swapped document with a
refreshed receipt digest cannot ride on the proof's acceptance; the import
check is a structural binding, not a compile of the document), and a
document that imports the proof source but never references the
policy-pinned accepted implementation (`projection.term` — `mapThenLength`
for fold-fusion-v1, `revAcc` for the reversal profiles) in code: a
mismatched runtime entry, a mention only in a comment (including a
`##[` documentation block comment) or string, or a mention only as a
member, qualified, field, or named-argument name (`box.mapThenLength`,
`Box(mapThenLength: 1)`, `f(mapThenLength = 1)` — spellings that never
touch the in-scope binding), is rejected the same way.
A document that binds the entry name itself — its own `let`/`proc` of
that name, an entry of that name in a section-style
`let`/`var`/`const`/`type` declaration, an `enum` member of that name,
a parameter or `lam` binder of that name, an `as` binder
of that name (`except E as name`, or an import alias such as
`import std/strutils as name`), or an import that binds that name
(a module of that name — `import name`, `import sub/name`, a
bracket-list or section-style entry — a symbol brought in by
`from module import name`, or the module name bound by
`from name import nil`; renaming on import binds only the alias), in
the host document or the embedded block, including a style variant
such as `map_then_length` (Nim identifiers are style-insensitive
apart from the first letter) — is also rejected: its reference would
resolve to that unchecked definition, the caller's argument, the
caught exception, or the imported module or symbol, not the accepted
implementation. A document containing a Nim `include` statement
(plain, string-path, section-style, or nested after `when …:`/`;`) is
also rejected: `include` splices a file that is never in the bundle
into the document, so its definitions are unchecked and resolve
against whatever the consumer environment provides; a mention in a
comment or string is not a statement and stays accepted. The bundled
`.ep` closure must also be exactly the closure the policy pins in
`sourceHashes` — no extra unpinned source, none missing, hashes matching —
and every `.ep` file the document imports must belong to that closure, so
unchecked definitions cannot be materialized or imported under cover of an
accepted proof. The import check is spelling-insensitive — extra spacing,
a second comma-separated import, or an escaped spelling such as
`import "lib/extra\x2eep"` (the macro reads the decoded string) elaborates
identically through the embedded block macro, so it is rejected
identically. The document also may not introduce its own unchecked
assumptions: a `postulate` declared in the document itself, a manual
eliminator or computation rule (`elim(...)`/`red(...)` — a Pi-typed
constant with no definition, plus rules trusted like an axiom), a trusted
runtime directive (`runtimePairTrusted`/`runtimeRecordTrusted`), a
`bindPostulate*` host adapter (`bindPostulate`, `bindPostulateValue`,
`bindPostulateMutable`, `bindPostulatePair`,
`bindPostulatePairTrusted`), a `runtimeCodec` (its custom encoder/decoder
behavior is trusted), or a `runtimeTypeWitness` (the Eponym-type/host-carrier
correspondence it selects is trusted) is rejected even with a refreshed receipt
digest, because the policy's allowed assumptions govern only the pinned
`.ep` closure and never authorize a document-side adapter. The exporter
applies the same checks producer-side. Caller
authorization comes from outside the bundle: the bundled policy counts only
if its SHA-256 equals the caller-pinned digest, and that policy in turn pins
the artifact, spec, source closure, checker identity, claim, and exact
allowed assumptions. The consumer root must be new or empty — no producer
cache, `.git` metadata, or stale files — and the tool materializes the bundle
there and runs the strict verifier, which re-checks the actual proof against
the pinned claim. A rejection after materialization removes the materialized
files again (and the root, if the tool created it), so nothing rejected is
left behind to compile and the same root can be retried. A producer that weakens the specification and refreshes
every hash and status inside the bundle is still rejected, because the
pinned policy digest never came from the bundle. The verdict is one JSON
object (`eponym.agent-bundle-acceptance/v1`, exit 0 accepted / 1 rejected)
keeping three things distinct: proof validity relative to the pinned policy,
the producer receipt (`trustedForAcceptance: false`), and host runtime
semantics (unverified).

The test then compiles and runs the materialized `mapThenLength` and
`lengthAfterMap` two ways: through the existing Nim `runtimeValue` bridge,
and through strict direct Nim code generation — an ordinary `eponymBlock`
importing the materialized proof source with `requireCompiled()`, no
runtime bridge and no interpreter-backed wrapper (the accepted definition
passes bare `suc` to `map`, which eta-expands at the function-typed
position). It then changes `mapThenLength` to return one more than the
checked result; recompiling either the materialized document or the strict
direct fixture rejects the mutant because the pinned proof no longer
checks. This exercises one narrow runtime result and mutant; the
`runtimeValue` bridge remains test-only. The same test then repeats the
export/accept/run cycle for a second pinned profile, reversal-v1: the
document is a strict direct-codegen consumer of `lib/reverse.ep`
(`revNat` checked against the `reverse` specification by `revAccNil`),
the fold-fusion policy pin does not authorize the reversal bundle, and a
materialized `revAcc` mutant that drops the head fails to recompile.
The cycle then repeats for the strict verifier's remaining profile,
reversal-v1.2-generalize, whose claim is general in the element type
and accumulator: the document instantiates the accepted implementation
at `List Nat` and `List (List Nat)`, the reversal-v1 pin does not
authorize the generalized bundle, and the same head-dropping mutant is
rejected. The fresh consumer also supplies a negative Nat nested in
`List (List Nat)` and confirms the generated direct boundary rejects it.
Bundle acceptance now covers every strict-verifier profile;
broader runtime coverage beyond these profiles remains in #811's scope.

## Decisions

1. Existing-server stdio JSON-RPC and `eponym/` are retained to reuse the
   deployed LSP loop.
2. Wire terms stay strings to preserve the current surface syntax; a versioned
   term codec is a follow-up.
3. Re-identification uses file/name/position because doc-root goal IDs change
   on edits.
4. Proposal, client adoption, and server acknowledgment are separate steps.
   `commit` records one current accepted root per document in memory, without
   adding file-write or persistence semantics.
5. `define` and artifact `replay` use whole-file elaboration as the checking
   boundary; the client still adopts returned source text explicitly.
6. No type-theory or elaborator changes are made; this is a protocol adapter.

## Known limitations

Surface pretty-print → parse round-tripping for all terms is not yet proven.
Goal IDs are fragile across edits and must be re-identified as above. Per-step
cost is unmeasured: `validateStateForQuery` re-elaborates every yellow shed's
source on each request, so cost scales with the whole file (issue #591); the
refinement artifact's large-justified-steps mitigation remains available.
Accepted-root commit status is process-local; it does not survive LSP restart,
write source files, or serialize a refinement artifact.
