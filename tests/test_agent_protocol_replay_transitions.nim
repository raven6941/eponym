## Issue #585: replay a checked state-action transcript in a fresh LSP server.
import json
import os
import osproc
import strutils
import tables
import lsp
import shed_state_dag

const RepoRoot = parentDir(parentDir(currentSourcePath()))

proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    echo "FAIL: ", label
    quit(1)

proc compileFixture(path, scratch: string): tuple[ok: bool, output: string] =
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let cmd = quoteShell(nim) & " c --hints:off -d:eponymRuntimeBridgeTests" &
    " --nimcache:" & quoteShell(scratch / "nimcache") &
    " --path:" & quoteShell(RepoRoot / "src") &
    " --path:" & quoteShell(RepoRoot / "src" / "eponym") &
    " -o:" & quoteShell(scratch / "fixture") & " " & quoteShell(path)
  let (output, code) = execCmdEx(cmd)
  (code == 0, output & "\n[nim exit code: " & $code & "]")

let scratch = getTempDir() / "eponym_agent_replay_transitions"
removeDir(scratch)
createDir(scratch)
let file = scratch / "replay_transitions.nim"
let natLib = (RepoRoot / "lib" / "nat.ep").replace("\\", "/")
let eqLib = (RepoRoot / "lib" / "eq.ep").replace("\\", "/")
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"" & natLib & "\"\n" &
  "  import \"" & eqLib & "\"\n" &
  "  proc reflexive: Pi(n: Nat, Eq Nat n n) = ![proof]\n"
writeFile(file, source)
let compiled = compileFixture(file, scratch)
check(compiled.ok, "replay transcript fixture compiles: " & compiled.output)
if not compiled.ok: quit(1)

let uri = "file://" & file
var producer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
producer.documents[uri] = source
let boot = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in boot, "initial proof state is created")
let initialStateId = boot["result"]["stateId"].getStr()
var initialGoalId = ""
for goal in boot["result"]["goals"]:
  if goal["name"].getStr() == "proof":
    initialGoalId = goal["goalId"].getStr()
check(initialGoalId.len > 0, "initial goal is available")

# Build the expected transcript with the existing single-step API.
let first = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/transitionShedState", "params": {
    "textDocument": {"uri": uri}, "stateId": initialStateId,
    "goalId": initialGoalId,
    "action": {"id": "intro", "arguments": {"count": 1}},
    "nodes": boot["result"]["nodes"]}})
check("result" in first, "first transcript action introduces the binder")
let afterIntro = first["result"]["successorStateId"].getStr()
var introducedGoal = false
var introducedGoalId = ""
for goal in first["result"]["goals"]:
  if goal["name"].getStr() == "proof":
    introducedGoal = true
    introducedGoalId = goal["goalId"].getStr()
check(introducedGoal, "introduced goal retains its stable name")
let second = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/transitionShedState", "params": {
    "textDocument": {"uri": uri}, "stateId": afterIntro,
    "goalId": introducedGoalId,
    "action": {"id": "refine", "arguments": {"term": "refl Nat n"}}}})
check("result" in second, "second transcript action closes the reflexive goal")
let expectedFinal = second["result"]["successorStateId"].getStr()
let expectedSource = second["result"]["documentText"].getStr()

# A fresh LSP server receives only the root node closure and the action trace.
var consumer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
consumer.documents[uri] = source
consumer.committedShedStates.add((uri, "existing-accepted-root"))
let replay = handleMessage(consumer, %*{"jsonrpc": "2.0", "id": 4,
  "method": "eponym/replayShedTransitions", "params": {
    "textDocument": {"uri": uri}, "stateId": initialStateId,
    "nodes": boot["result"]["nodes"],
    "steps": [
      {"goal": "proof", "action": {"id": "intro", "arguments": {"count": 1}},
       "expectedSuccessorStateId": afterIntro},
      {"goal": "proof", "action": {"id": "refine", "arguments": {"term": "refl Nat n"}},
       "expectedSuccessorStateId": expectedFinal}]}})
check("result" in replay, "fresh server replays the complete transcript")
if "result" in replay:
  check(replay["result"]["status"].getStr() ==
    "transitions-replayed-and-checked", "replay reports checked transitions")
  check(replay["result"]["stateId"].getStr() == expectedFinal,
    "replayed final state ID matches ordinary transitions")
  check(replay["result"]["sourceText"].getStr() == expectedSource,
    "replay yields the same adopted source")
  check(replay["result"]["steps"].len == 2,
    "replay returns each checked transition")
check(consumer.documents[uri] == source,
  "replay leaves the server's synchronized document unchanged")
check(not consumer.stateNodeCache.contains(NodeId(initialStateId)),
  "replay leaves the live server's node cache unchanged")
check(consumer.committedShedStates[0].stateId == "existing-accepted-root",
  "replay preserves the live server's accepted-root record")

var rejectingConsumer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
rejectingConsumer.documents[uri] = source
rejectingConsumer.committedShedStates.add((uri, "existing-accepted-root"))
let rejected = handleMessage(rejectingConsumer, %*{"jsonrpc": "2.0", "id": 5,
  "method": "eponym/replayShedTransitions", "params": {
    "textDocument": {"uri": uri}, "stateId": initialStateId,
    "nodes": boot["result"]["nodes"],
    "steps": [{"goal": "proof",
      "action": {"id": "intro", "arguments": {"count": 1}},
      "expectedSuccessorStateId": "not-the-real-state"}]}})
check("error" in rejected and
  rejected["error"]["data"]["code"].getStr() == "replay-state-mismatch",
  "a changed expected state ID rejects replay")
check(rejectingConsumer.documents[uri] == source,
  "rejected transcript leaves the server document unchanged")
check(not rejectingConsumer.stateNodeCache.contains(NodeId(initialStateId)) and
  rejectingConsumer.committedShedStates[0].stateId == "existing-accepted-root",
  "rejected transcript preserves the live cache and accepted root")

let malformed = handleMessage(rejectingConsumer, %*{"jsonrpc": "2.0", "id": 6,
  "method": "eponym/replayShedTransitions", "params": {
    "textDocument": {"uri": uri}, "stateId": initialStateId,
    "nodes": boot["result"]["nodes"],
    "steps": [{"goal": "proof", "action": {"id": "intro"}}]}})
check("error" in malformed and
  malformed["error"]["data"]["code"].getStr() == "action-arguments",
  "malformed transcript steps use structured diagnostics")

echo "ok: checked shed transition transcript replay"
