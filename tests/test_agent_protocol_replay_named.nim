## Issue #585: replay named lemma and equality-rewrite operations.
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

let scratch = getTempDir() / "eponym_agent_replay_named"
removeDir(scratch)
createDir(scratch)
let file = scratch / "replay_named.nim"
let natLib = (RepoRoot / "lib" / "nat.ep").replace("\\", "/")
let eqLib = (RepoRoot / "lib" / "eq.ep").replace("\\", "/")
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"" & natLib & "\"\n" &
  "  import \"" & eqLib & "\"\n" &
  "  proc zeroLemma : Nat = zero\n" &
  "  proc zeroCalc: Eq[Nat, add(zero, zero), zero] = refl[Nat](zero)\n" &
  "  proc lemmaTarget: Nat = ![lemmaGoal]\n" &
  "  proc rewriteTarget: Eq[Nat, add(zero, zero), suc(zero)] = ![rewriteGoal]\n"
writeFile(file, source)
let compiled = compileFixture(file, scratch)
check(compiled.ok, "named replay fixture compiles: " & compiled.output)
if not compiled.ok: quit(1)

let uri = "file://" & file
var producer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
producer.documents[uri] = source
let boot = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in boot, "initial named replay state is created")
if "result" notin boot: quit(1)
let root = boot["result"]["stateId"].getStr()
let rootNodes = boot["result"]["nodes"]
var lemmaGoal, rewriteGoal = ""
for goal in boot["result"]["goals"]:
  case goal["name"].getStr()
  of "lemmaGoal": lemmaGoal = goal["goalId"].getStr()
  of "rewriteGoal": rewriteGoal = goal["goalId"].getStr()
  else: discard
check(lemmaGoal.len > 0 and rewriteGoal.len > 0,
  "both named-operation goals are available")

let applied = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/applyLemmaShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": lemmaGoal,
    "lemma": {"file": file, "proc": "zeroLemma"}, "nodes": rootNodes}})
check("result" in applied, "named lemma fills the selected goal")
if "result" notin applied: quit(1)
let expectedApply = applied["result"]["successorStateId"].getStr()
var rewriteGoalAfterApply = ""
for goal in applied["result"]["goals"]:
  if goal["name"].getStr() == "rewriteGoal":
    rewriteGoalAfterApply = goal["goalId"].getStr()
check(rewriteGoalAfterApply.len > 0,
  "unrelated goal remains available after applying a lemma")

let rewritten = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": expectedApply,
    "goalId": rewriteGoalAfterApply,
    "lemma": {"file": eqLib, "proc": "zeroCalc"},
    "direction": "forward", "occurrence": 0}})
check("result" in rewritten, "named equality lemma rewrites the selected goal")
if "result" notin rewritten:
  echo $rewritten
  quit(1)
let expectedRewrite = rewritten["result"]["successorStateId"].getStr()

var consumer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
consumer.documents[uri] = source
let replay = handleMessage(consumer, %*{"jsonrpc": "2.0", "id": 4,
  "method": "eponym/replayShedTransitions", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "nodes": rootNodes,
    "steps": [
      {"goal": "lemmaGoal",
       "action": {"id": "applyLemmaShed", "arguments": {
         "lemma": {"file": file, "proc": "zeroLemma"}}},
       "expectedSuccessorStateId": expectedApply},
      {"goal": "rewriteGoal",
       "action": {"id": "rewriteShed", "arguments": {
         "lemma": {"file": eqLib, "proc": "zeroCalc"},
         "direction": "forward", "occurrence": 0}},
       "expectedSuccessorStateId": expectedRewrite}]}})
if "result" notin replay: echo $replay
check("result" in replay, "fresh server replays lemma and rewrite steps")
if "result" in replay:
  check(replay["result"]["steps"].len == 2,
    "replay returns both checked named operations")
  check(replay["result"]["steps"][0]["result"]["successorStateId"].getStr() ==
      expectedApply and
    replay["result"]["steps"][1]["result"]["successorStateId"].getStr() ==
      expectedRewrite,
    "replay reproduces both expected successor state IDs")
else:
  echo $replay
check(consumer.documents[uri] == source,
  "named-operation replay leaves the live document unchanged")
check(not consumer.stateNodeCache.contains(NodeId(root)),
  "named-operation replay leaves the live node cache unchanged")

echo "ok: named lemma and rewrite transcript replay"
