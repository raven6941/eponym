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
  "8eb5e9fc3305e7d3d93cbdc158a10b0b0f26aac7e4edccbce620d8d21bab9ccc"

var scratch = ""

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

proc acceptBundle(bundlePath, consumerRoot, policyDigest: string):
    tuple[ok: bool, output: string] =
  ## Run the public consumer acceptance tool in a separate process, built
  ## from this checkout (the consumer's own toolchain), against a bundle
  ## file and a fresh consumer root.
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let binary = scratch / "accept_agent_bundle"
  if not fileExists(binary):
    let buildCmd = quoteShell(nim) & " c --hints:off" &
      " --nimcache:" & quoteShell(scratch / "accept-nimcache") &
      " --path:" & quoteShell(RepoRoot / "src") &
      " --path:" & quoteShell(RepoRoot / "src" / "eponym") &
      " --path:" & quoteShell(RepoRoot / "tools") &
      " -o:" & quoteShell(binary) & " " &
      quoteShell(RepoRoot / "tools" / "accept_agent_bundle.nim")
    let (buildOutput, buildCode) = execCmdEx(buildCmd, workingDir = RepoRoot)
    if buildCode != 0: return (false, buildOutput)
  let (output, code) = execCmdEx(quoteShell(binary) & " " &
    quoteShell(bundlePath) & " " & quoteShell(consumerRoot) & " " &
    policyDigest, workingDir = RepoRoot)
  (code == 0, output)

scratch = getTempDir() / "eponym_agent_fold_fusion_consumer"
removeDir(scratch)
createDir(scratch)
let producerDir = scratch / "producer"
let consumerDir = scratch / "consumer"
createDir(producerDir)
createDir(consumerDir)
createDir(producerDir / "examples")
createDir(producerDir / "lib")
let epFile = producerDir / "examples" / "refinement-fold-fusion.ep"
copyFile(RepoRoot / "examples" / "refinement-fold-fusion.ep", epFile)
for lib in ["bool", "eq", "list", "nat", "schemes"]:
  copyFile(RepoRoot / "lib" / (lib & ".ep"), producerDir / "lib" / (lib & ".ep"))
let nimFile = producerDir / "agent_fold_fusion.nim"
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"examples/refinement-fold-fusion.ep\"\n" &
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

let rejected = handleMessage(producer, %*{"jsonrpc": "2.0", "id": 20,
  "method": "eponym/applyLemmaShed", "params": {
    "textDocument": {"uri": uri}, "stateId": boot["stateId"].getStr(),
    "goalId": goalId,
    "lemma": {"file": (RepoRoot / "examples" / "refinement-fold-fusion.ep"),
      "proc": "lengthAfterMap", "arguments": ["xs"]},
    "nodes": boot["nodes"]}})
check("error" in rejected and readFile(nimFile) == source and
    producer.documents[uri] == source,
  "rejected agent action leaves the accepted source unchanged")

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
var bundleSources = newJArray()
for lib in ["bool", "eq", "list", "nat", "schemes"]:
  bundleSources.add(%*{"path": "lib/" & lib & ".ep",
    "source": readFile(RepoRoot / "lib" / (lib & ".ep"))})
let bundle = %*{
  "schema": "eponym.agent-refinement-bundle/v1",
  "document": {"path": "agent_fold_fusion.nim", "source": proposedSource},
  "proofSource": {"path": "examples/refinement-fold-fusion.ep", "source": epSource},
  "artifact": {"path": "examples/refinement-fold-fusion.json", "source": artifactSource},
  "policy": {"path": "examples/trust-policies/fold-fusion-v1.json", "source": policySource},
  "sources": bundleSources,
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
# metadata. The public acceptance tool materializes the bundle and runs the
# strict verifier against the caller-pinned policy digest, which lives
# outside the bundle.
check(not dirExists(consumerDir / ".git"), "consumer has no producer Git metadata")
let (accepted, report) = acceptBundle(bundlePath, consumerDir, FoldPolicyDigest)
check(accepted and report.contains("\"status\":\"accepted\"") and
    report.contains(
      "\"status\":\"verified-kernel-checked-relative-to-policy\""),
  "fresh consumer independently accepts the agent bundle: " & report)
check(report.contains("\"profile\":\"fold-fusion-v1\"") and
  report.contains("\"trustedForAcceptance\":false") and
  report.contains("host adapters remain a separate trust boundary"),
  "consumer keeps proof, producer receipt, and host semantics distinct")
let runtime = compileFixture(consumerDir / "agent_fold_fusion.nim", consumerDir,
  run = true, sourceRoot = RepoRoot)
check(runtime.ok and runtime.output.contains(
    "ok: accepted fold-fusion implementation runs through runtimeValue"),
  "fresh consumer compiles and runs the accepted implementation through Nim runtimeValue wrappers: " &
    runtime.output)

# Malformed exports are rejected before materialization: unknown fields,
# duplicate keys, and path traversal never reach the consumer root.
var unknownField = parseJson($bundle)
unknownField["producerStatus"] = %"verified"
let unknownPath = producerDir / "bundle-unknown-field.json"
writeFile(unknownPath, $unknownField)
let (unknownOk, unknownReport) = acceptBundle(unknownPath,
  scratch / "consumer-unknown", FoldPolicyDigest)
check(not unknownOk and unknownReport.contains("unknown field in bundle") and
    not dirExists(scratch / "consumer-unknown"),
  "consumer rejects a malformed bundle with an unknown field: " & unknownReport)
let dupPath = producerDir / "bundle-duplicate-key.json"
writeFile(dupPath, ($bundle).replace("\"schema\":",
  "\"schema\":\"eponym.agent-refinement-bundle/v1\",\"schema\":"))
let (dupOk, dupReport) = acceptBundle(dupPath, scratch / "consumer-dup",
  FoldPolicyDigest)
check(not dupOk and dupReport.contains("duplicate key in bundle") and
    not dirExists(scratch / "consumer-dup"),
  "consumer rejects a bundle with duplicate keys: " & dupReport)
var traversal = parseJson($bundle)
traversal["proofSource"]["path"] = %"../refinement-fold-fusion.ep"
let traversalPath = producerDir / "bundle-traversal.json"
writeFile(traversalPath, $traversal)
let (travOk, travReport) = acceptBundle(traversalPath,
  scratch / "consumer-traversal", FoldPolicyDigest)
check(not travOk and travReport.contains("invalid bundle path") and
    not dirExists(scratch / "consumer-traversal"),
  "consumer rejects a bundle path escaping the consumer root: " & travReport)

# A producer that weakens the spec and refreshes every hash and status
# inside the bundle still fails: the caller-pinned policy digest is outside
# the bundle, and the pinned policy pins the original spec source.
var weakened = parseJson($bundle)
let weakenedSpec = epSource.replace(
  "length Nat (map Nat Nat suc xs)", "zero")
weakened["proofSource"]["source"] = %weakenedSpec
var weakenedPolicy = parseJson(policySource)
weakenedPolicy["spec"]["sha256"] = %sha256Hex(weakenedSpec)
weakenedPolicy["sourceHashes"]["examples/refinement-fold-fusion.ep"] =
  %sha256Hex(weakenedSpec)
weakened["policy"]["source"] = %($weakenedPolicy)
let weakenedPath = producerDir / "bundle-weakened.json"
writeFile(weakenedPath, $weakened)
let (weakOk, weakReport) = acceptBundle(weakenedPath,
  scratch / "consumer-weakened", FoldPolicyDigest)
check(not weakOk and weakReport.contains(
    "does not match caller-pinned digest") and
    not dirExists(scratch / "consumer-weakened"),
  "consumer rejects a weakened spec with refreshed bundle hashes: " &
    weakReport)
# Even with the original policy, the weakened proof source fails the
# policy's spec pin inside the strict verifier.
var weakened2 = parseJson($bundle)
weakened2["proofSource"]["source"] = %weakenedSpec
let weakened2Path = producerDir / "bundle-weakened2.json"
writeFile(weakened2Path, $weakened2)
let (weak2Ok, weak2Report) = acceptBundle(weakened2Path,
  scratch / "consumer-weakened2", FoldPolicyDigest)
check(not weak2Ok and weak2Report.contains(
    "source SHA-256 mismatch: examples/refinement-fold-fusion.ep"),
  "consumer rejects a weakened spec under its caller-pinned policy: " &
    weak2Report)

# Behavior mutant: change the accepted implementation to return one more
# than the checked result while keeping the pinned proof. Compiling the
# materialized document through ordinary Nim now fails, because the proof
# no longer checks against the mutated definition.
let mutantEp = consumerDir / "examples" / "refinement-fold-fusion.ep"
writeFile(mutantEp, readFile(mutantEp).replace(
  "length Nat (map Nat Nat suc xs)", "suc (length Nat (map Nat Nat suc xs))"))
let mutant = compileFixture(consumerDir / "agent_fold_fusion.nim", consumerDir,
  sourceRoot = RepoRoot)
check(not mutant.ok and mutant.output.contains("eponymBlock elaboration error"),
  "consumer rejects a behavior mutant that no longer proves the checked claim: " &
    mutant.output)

echo "ok: agent-produced fold-fusion result reached a fresh strict consumer and ran in Nim"
