## #811 producer-to-consumer slice: agent action, checked-state receipt,
## persisted bundle, independent verification, runtime execution, and mutant.
import json
import os
import osproc
import strutils
import tables
import lsp
import shed_state_dag
import sha256

const RepoRoot = parentDir(parentDir(currentSourcePath()))
const FoldPolicyDigest =
  "89cd9eb7f60bb08dcfa608a2534b2e8efde16aeb1f9aab2a9816d8af901e3a8b"

proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    echo "FAIL: ", label
    quit(1)

proc compileFixture(path, scratch: string; run = false;
    sourceRoot = RepoRoot): tuple[ok: bool, output: string] =
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let action = if run: " c -r" else: " c"
  let cmd = quoteShell(nim) & action & " --hints:off -d:eponymRuntimeBridgeTests" &
    " --nimcache:" & quoteShell(scratch / "nimcache") &
    " --path:" & quoteShell(sourceRoot / "src") &
    " --path:" & quoteShell(sourceRoot / "src" / "eponym") &
    " -o:" & quoteShell(scratch / "producer") & " " & quoteShell(path)
  let (output, code) = execCmdEx(cmd, workingDir = sourceRoot)
  (code == 0, output & "\n[nim exit code: " & $code & "]")

proc copyConsumerRuntime(root: string) =
  createDir(root / "src")
  createDir(root / "tools")
  createDir(root / "lib")
  createDir(root / "examples" / "trust-policies")
  copyDir(RepoRoot / "src" / "eponym", root / "src" / "eponym")
  for tool in ["verify_refinement_artifact.nim", "emit_refinement_ep.nim"]:
    copyFile(RepoRoot / "tools" / tool, root / "tools" / tool)
  for lib in ["bool", "calc", "eq", "list", "nat", "schemes"]:
    copyFile(RepoRoot / "lib" / (lib & ".ep"), root / "lib" / (lib & ".ep"))
  copyFile(RepoRoot / "examples" / "refinement-fold-fusion.json",
    root / "examples" / "refinement-fold-fusion.json")
  copyFile(RepoRoot / "examples" / "trust-policies" / "fold-fusion-v1.json",
    root / "examples" / "trust-policies" / "fold-fusion-v1.json")

let scratch = getTempDir() / "eponym_agent_fold_fusion_consumer"
removeDir(scratch)
createDir(scratch)
let producerDir = scratch / "producer"
let consumerDir = scratch / "consumer"
createDir(producerDir)
createDir(consumerDir)
let epFile = producerDir / "refinement-fold-fusion.ep"
copyFile(RepoRoot / "examples" / "refinement-fold-fusion.ep", epFile)
let nimFile = producerDir / "agent_fold_fusion.nim"
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"" & epFile.replace("\\", "/") & "\"\n" &
  "  runtimeType(Nat, int)\n" &
  "  runtimeList(List)\n" &
  "  compileTimeOnly(agentFoldResult)\n" &
  "  proc agentFoldResult (xs: List Nat) : " &
    "Eq Nat (mapThenLength xs) (lengthAfterMap xs) = ![foldFusionGoal]\n" &
  "  runtimeValue(mapThenLength)\n" &
  "  runtimeValue(lengthAfterMap)\n" &
  "\nwhen isMainModule:\n" &
  "  doAssert mapThenLength(@[1, 2, 3]) == 3\n" &
  "  doAssert lengthAfterMap(@[1, 2, 3]) == 3\n" &
  "  echo \"ok: accepted fold-fusion implementation runs through runtimeValue\"\n"
writeFile(nimFile, source)
let uri = "file://" & nimFile
let compiledBefore = compileFixture(nimFile, producerDir)
check(compiledBefore.ok,
  "agent host fixture compiles with an open proof goal: " & compiledBefore.output)
if not compiledBefore.ok: quit(1)

var producer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
producer.documents[uri] = source
let bootResponse = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in bootResponse, "agent inspects the open fold-fusion goal")
let boot = bootResponse["result"]
var goalId = ""
for goal in boot["goals"]:
  if goal["name"].getStr() == "foldFusionGoal":
    goalId = goal["goalId"].getStr()
check(goalId.len > 0, "agent receives a stable fold-fusion goal ID")

let applied = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/applyLemmaShed", "params": {
    "textDocument": {"uri": uri}, "stateId": boot["stateId"].getStr(),
    "goalId": goalId,
    "lemma": {"file": (RepoRoot / "examples" / "refinement-fold-fusion.ep"),
      "proc": "mapThenLengthProof", "arguments": ["xs"]},
    "nodes": boot["nodes"]}})
check("result" in applied, "agent applies the pinned fold-fusion theorem")
let proposedSource = applied["result"]["documentText"].getStr()
check(proposedSource.contains("mapThenLengthProof (xs)"),
  "agent proposal names the verified projection witness")
writeFile(nimFile, proposedSource)
producer.documents[uri] = proposedSource

let compiledAfter = compileFixture(nimFile, producerDir)
check(compiledAfter.ok, "client adopts and recompiles the proposal: " &
  compiledAfter.output)
if not compiledAfter.ok: quit(1)
let adoptedResponse = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in adoptedResponse and adoptedResponse["result"]["goals"].len == 0,
  "adopted agent result has no remaining goals")
let adopted = adoptedResponse["result"]
let committed = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 4,
  "method": "eponym/commit", "params": {
    "textDocument": {"uri": uri}, "stateId": adopted["stateId"].getStr(),
    "nodes": adopted["nodes"]}})
check("result" in committed, "producer commits the checked adopted state")
let receipt = committed["result"]["receipt"]
check(receipt["schema"].getStr() == "eponym.checked-state-receipt/v1",
  "commit returns a versioned checked-source receipt")

# Persist only caller-visible contents and the producer receipt. The trusted
# policy digest remains a consumer-side constant below, outside the bundle.
let epSource = readFile(epFile)
let artifactSource = readFile(RepoRoot / "examples" / "refinement-fold-fusion.json")
let policySource = readFile(RepoRoot / "examples" / "trust-policies" / "fold-fusion-v1.json")
let bundle = %*{
  "schema": "eponym.agent-refinement-bundle/v1",
  "document": {"path": "agent_fold_fusion.nim", "source": proposedSource},
  "proofSource": {"path": "examples/refinement-fold-fusion.ep", "source": epSource},
  "artifact": {"path": "examples/refinement-fold-fusion.json", "source": artifactSource},
  "policy": {"path": "examples/trust-policies/fold-fusion-v1.json", "source": policySource},
  "producerReceipt": receipt
}
let bundlePath = producerDir / "agent-refinement-bundle.json"
writeFile(bundlePath, $bundle)
let importedBundle = parseJson(readFile(bundlePath))
check(importedBundle["schema"].getStr() ==
    "eponym.agent-refinement-bundle/v1",
  "persisted bundle survives process-style serialization and reload")
let importedReceipt = importedBundle["producerReceipt"]
check(sha256Hex(importedBundle["document"]["source"].getStr()) ==
    importedReceipt["sourceDigests"][0]["sha256"].getStr(),
  "bundle source matches the producer receipt")

# Rehydrate the bundle into a new directory with no producer cache or .git
# metadata, then use the ordinary strict verifier in a separate Nim process.
copyConsumerRuntime(consumerDir)
check(not dirExists(consumerDir / ".git"), "consumer has no producer Git metadata")
let consumerDoc = importedBundle["document"]["source"].getStr().replace(
  epFile.replace("\\", "/"),
  (consumerDir / importedBundle["proofSource"]["path"].getStr()).replace("\\", "/"))
let consumerEp = importedBundle["proofSource"]["source"].getStr()
writeFile(consumerDir / "agent_fold_fusion.nim", consumerDoc)
writeFile(consumerDir / importedBundle["proofSource"]["path"].getStr(), consumerEp)
writeFile(consumerDir / importedBundle["artifact"]["path"].getStr(),
  importedBundle["artifact"]["source"].getStr())
writeFile(consumerDir / importedBundle["policy"]["path"].getStr(),
  importedBundle["policy"]["source"].getStr())
let nim = findExe("nim")
let verifyCmd = quoteShell(nim) & " c -r --hints:off" &
  " --nimcache:" & quoteShell(consumerDir / "nimcache") &
  " --path:src --path:src/eponym --path:tools" &
  " tools/verify_refinement_artifact.nim ." &
  " examples/refinement-fold-fusion.json" &
  " examples/trust-policies/fold-fusion-v1.json " & FoldPolicyDigest
let (report, verifyCode) = execCmdEx(verifyCmd, workingDir = consumerDir)
check(verifyCode == 0 and report.contains(
    "\"status\":\"verified-kernel-checked-relative-to-policy\""),
  "fresh consumer independently verifies the agent bundle: " & report)
check(report.contains("\"profile\":\"fold-fusion-v1\"") and
  report.contains("\"runtimeSemantics\":\"not-verified; host adapters remain a separate trust boundary\""),
  "consumer keeps the proof result separate from unverified host semantics")
let runtime = compileFixture(consumerDir / "agent_fold_fusion.nim", consumerDir,
  run = true, sourceRoot = consumerDir)
check(runtime.ok and runtime.output.contains(
    "ok: accepted fold-fusion implementation runs through runtimeValue"),
  "fresh consumer compiles and runs the accepted implementation through Nim runtimeValue wrappers: " &
    runtime.output)

# A producer cannot weaken the pinned spec and self-authorize it by replacing
# source and artifact hashes inside the persisted bundle.
let changedSpec = consumerEp.replace(
  "length Nat (map Nat Nat suc xs)", "zero")
writeFile(consumerDir / bundle["proofSource"]["path"].getStr(), changedSpec)
let (rejectedReport, rejectedCode) = execCmdEx(verifyCmd,
  workingDir = consumerDir)
check(rejectedCode != 0 and rejectedReport.contains(
    "source SHA-256 mismatch: examples/refinement-fold-fusion.ep"),
  "consumer rejects a changed spec under its caller-pinned policy")
let mutant = compileFixture(consumerDir / "agent_fold_fusion.nim", consumerDir,
  sourceRoot = consumerDir)
check(not mutant.ok and mutant.output.contains("eponymBlock elaboration error") and
    mutant.output.contains("linear variable 'xs' passed to an erased"),
  "consumer rejects a behavior mutant that no longer proves the checked claim: " &
    mutant.output)

echo "ok: agent-produced fold-fusion result reached a fresh strict consumer and ran in Nim"
