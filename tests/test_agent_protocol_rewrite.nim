## Issue #585: state-addressed rewriting with a named, checked Eq lemma.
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

let scratch = getTempDir() / "eponym_agent_protocol_rewrite"
removeDir(scratch)
createDir(scratch)
let file = scratch / "rewrite_agent.nim"
let natLib = (RepoRoot / "lib" / "nat.ep").replace("\\", "/")
let eqLib = (RepoRoot / "lib" / "eq.ep").replace("\\", "/")
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"" & natLib & "\"\n" &
  "  import \"" & eqLib & "\"\n" &
  "  proc zeroCalc: Eq[Nat, add(zero, zero), zero] = refl[Nat](zero)\n" &
  "  compileTimeOnly(parameterizedZeroLeft)\n" &
  "  proc parameterizedZeroLeft (n: Nat): Eq[Nat, add(zero, n), n] = " &
    "refl[Nat](n)\n" &
  "  proc repeatedTarget: Eq[Nat, add(zero, zero), add(zero, zero)] = " &
  "![repeatedTargetBody]\n" &
  "  proc missingTarget: Eq[Nat, suc(zero), zero] = ![missingTargetBody]\n" &
  "  proc parameterizedTarget (n: Nat): Eq[Nat, add(zero, n), n] = " &
    "![parameterizedBody]\n"
writeFile(file, source)
let compiled = compileFixture(file, scratch)
check(compiled.ok, "named rewrite fixture compiles and writes a sidecar: " &
  compiled.output)
if not compiled.ok: quit(1)

let uri = "file://" & file
var server = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
server.documents[uri] = source
let boot = handleMessage(server, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in boot, "createShedState succeeds")
let root = boot["result"]["stateId"].getStr()
var repeatedGoal, missingGoal, parameterizedGoal = ""
for goal in boot["result"]["goals"]:
  case goal["name"].getStr()
  of "repeatedTargetBody": repeatedGoal = goal["goalId"].getStr()
  of "missingTargetBody": missingGoal = goal["goalId"].getStr()
  of "parameterizedBody": parameterizedGoal = goal["goalId"].getStr()
  else: discard
check(repeatedGoal.len > 0 and missingGoal.len > 0 and
      parameterizedGoal.len > 0,
  "all open goals are represented")

let ambiguity = handleMessage(server, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": repeatedGoal,
    "lemma": {"file": eqLib, "proc": "zeroCalc"},
    "nodes": boot["result"]["nodes"]}})
check("error" in ambiguity and
  ambiguity["error"]["data"]["code"].getStr() == "rewrite-ambiguous-occurrence",
  "repeated matches require an explicit direction/occurrence")

let noMatch = handleMessage(server, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": missingGoal,
    "lemma": {"file": eqLib, "proc": "zeroCalc"}, "direction": "forward",
    "nodes": boot["result"]["nodes"]}})
check("error" in noMatch and
  noMatch["error"]["data"]["code"].getStr() == "rewrite-no-match",
  "a named lemma with no matching endpoint is rejected")

let badDirection = handleMessage(server, %*{"jsonrpc": "2.0", "id": 7,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": repeatedGoal,
    "lemma": {"file": eqLib, "proc": "zeroCalc"}, "direction": 42,
    "nodes": boot["result"]["nodes"]}})
check("error" in badDirection and
  badDirection["error"]["data"]["code"].getStr() == "action-arguments",
  "malformed rewrite options return a structured argument error")

let rewritten = handleMessage(server, %*{"jsonrpc": "2.0", "id": 4,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": repeatedGoal,
    "lemma": {"file": eqLib, "proc": "zeroCalc"}, "direction": "forward",
    "occurrence": 1, "nodes": boot["result"]["nodes"]}})
check("result" in rewritten, "named occurrence rewrite succeeds")
if "result" in rewritten:
  let result = rewritten["result"]
  check(result["validation"]["accepted"].getBool(),
    "the generated equality transport is checker-accepted")
  check(result["documentText"].getStr().contains("eqElim") and
        result["documentText"].getStr().contains("zeroCalc"),
    "successor source uses the named lemma and equality eliminator")
  var rewrittenGoal = false
  for goal in result["goals"]:
    if goal["goal"].getStr().contains("Eq Nat (add zero zero) zero"):
      rewrittenGoal = true
  check(rewrittenGoal, "the selected second occurrence becomes the residual goal")

let parameterizedRewrite = handleMessage(server, %*{"jsonrpc": "2.0", "id": 8,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root,
    "goalId": parameterizedGoal,
    "lemma": {"file": eqLib, "proc": "parameterizedZeroLeft",
      "arguments": ["n"]},
    "direction": "forward", "occurrence": 0,
    "nodes": boot["result"]["nodes"]}})
check("result" in parameterizedRewrite,
  "parameterized Eq lemma rewrites using a goal-context argument: " &
  $parameterizedRewrite)
if "result" in parameterizedRewrite:
  let result = parameterizedRewrite["result"]
  check(result["documentText"].getStr().contains(
      "parameterizedZeroLeft (n)"),
    "successor source applies the named lemma to the supplied argument")
  var rewrittenGoal = false
  for goal in result["goals"]:
    if goal["goal"].getStr().contains("Eq Nat n n"):
      rewrittenGoal = true
  check(rewrittenGoal,
    "parameterized rewrite returns the correctly specialized residual goal")

let malformedArguments = handleMessage(server, %*{"jsonrpc": "2.0", "id": 9,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root,
    "goalId": parameterizedGoal,
    "lemma": {"file": eqLib, "proc": "parameterizedZeroLeft",
      "arguments": "n"}, "nodes": boot["result"]["nodes"]}})
check("error" in malformedArguments and
  malformedArguments["error"]["data"]["code"].getStr() == "action-arguments",
  "malformed parameter arrays return a structured argument error")

let illTypedArgument = handleMessage(server, %*{"jsonrpc": "2.0", "id": 10,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root,
    "goalId": parameterizedGoal,
    "lemma": {"file": eqLib, "proc": "parameterizedZeroLeft",
      "arguments": ["Nat"]}, "nodes": boot["result"]["nodes"]}})
check("error" in illTypedArgument,
  "ill-typed parameterized rewrite arguments are rejected")

let unknownLemma = handleMessage(server, %*{"jsonrpc": "2.0", "id": 5,
  "method": "eponym/rewriteShed", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": repeatedGoal,
    "lemma": {"file": eqLib, "proc": "notAProof"},
    "nodes": boot["result"]["nodes"]}})
check("error" in unknownLemma, "an unknown named lemma is rejected")
let stillOpen = handleMessage(server, %*{"jsonrpc": "2.0", "id": 6,
  "method": "eponym/queryShedStateActions", "params": {
    "textDocument": {"uri": uri}, "stateId": root, "goalId": repeatedGoal,
    "nodes": boot["result"]["nodes"]}})
check("result" in stillOpen and
  stillOpen["result"]["goalId"].getStr() == repeatedGoal,
  "rejected rewrites leave the parent proof state actionable")

echo "ok: named rewrite protocol checks passed"
