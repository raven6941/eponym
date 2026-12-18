## #811 producer-to-consumer slice: agent action, checked-state receipt,
## persisted bundle, independent verification, runtime execution, and mutant.
import json
import os
import osproc
import streams
import strutils
import tables
import lsp
import shed_state_dag
import sha256

const RepoRoot = parentDir(parentDir(currentSourcePath()))
const FoldPolicyDigest =
  "fb22d5c82dfb878a33269d15f80cda7522c40df0d5b4fca07551deb6befd154f"
const ReversalPolicyDigest =
  "c7fbb0fcdfc5fb793101bcb81c0329fdfe8e25e15767282e6906fad9f8e75d9b"
const GeneralizedReversalPolicyDigest =
  "c3d07c2cd0eaf30951a885448c504f3f489de171c81ebb705565f3c549d9ab4d"

var scratch = ""

proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    echo "FAIL: ", label
    quit(1)

proc request(input, output: Stream, id: int, methodName: string,
             params: JsonNode): JsonNode =
  ## Send one JSON-RPC request and ignore asynchronous notifications until
  ## the response carrying this request's id arrives.
  writeMessage(input, %*{"jsonrpc": "2.0", "id": id,
    "method": methodName, "params": params})
  while true:
    result = readMessage(output)
    if result.isNil:
      raise newException(IOError,
        "stdio server exited before responding to " & methodName)
    if "id" in result:
      if result["id"].getInt(-1) != id:
        raise newException(IOError,
          "stdio server returned the wrong response for " & methodName &
            ": " & $result)
      return

proc notification(input, output: Stream, methodName: string,
                  params: JsonNode): JsonNode =
  writeMessage(input, %*{"jsonrpc": "2.0", "method": methodName,
    "params": params})
  result = readMessage(output)
  if result.isNil or result.getOrDefault("method").getStr() !=
      "textDocument/publishDiagnostics":
    raise newException(IOError,
      "stdio server returned an unexpected notification for " & methodName &
        ": " & $result)

proc compileFixture(path, scratch: string; run = false;
    sourceRoot = RepoRoot; workingDir = ""): tuple[ok: bool, output: string] =
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let action = if run: " c -r" else: " c"
  let cmd = quoteShell(nim) & action & " --hints:off -d:eponymRuntimeBridgeTests" &
    " --nimcache:" & quoteShell(scratch / "nimcache") &
    " --path:" & quoteShell(sourceRoot / "src") &
    " --path:" & quoteShell(sourceRoot / "src" / "eponym") &
    " -o:" & quoteShell(scratch / "producer") & " " & quoteShell(path)
  let (output, code) = execCmdEx(cmd,
    workingDir = if workingDir.len > 0: workingDir else: sourceRoot)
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

proc exportBundle(producerRoot, bundleOut: string,
    extraSources: seq[string] = @[];
    document = "agent_fold_fusion.nim";
    proofSource = "examples/refinement-fold-fusion.ep";
    artifact = "examples/refinement-fold-fusion.json";
    policy = "examples/trust-policies/fold-fusion-v1.json";
    sources: seq[string] = @["lib/bool.ep", "lib/eq.ep", "lib/list.ep",
      "lib/nat.ep", "lib/schemes.ep"]): tuple[ok: bool, output: string] =
  ## Run the public producer exporter in a separate process against the
  ## producer root layout the artifact and policy pins already name.
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let binary = scratch / "export_agent_bundle"
  if not fileExists(binary):
    let buildCmd = quoteShell(nim) & " c --hints:off" &
      " --nimcache:" & quoteShell(scratch / "export-nimcache") &
      " --path:" & quoteShell(RepoRoot / "src") &
      " --path:" & quoteShell(RepoRoot / "src" / "eponym") &
      " --path:" & quoteShell(RepoRoot / "tools") &
      " -o:" & quoteShell(binary) & " " &
      quoteShell(RepoRoot / "tools" / "export_agent_bundle.nim")
    let (buildOutput, buildCode) = execCmdEx(buildCmd, workingDir = RepoRoot)
    if buildCode != 0: return (false, buildOutput)
  var cmd = quoteShell(binary) & " " & quoteShell(producerRoot) & " " &
    quoteShell(bundleOut) &
    " --document=" & document &
    " --proof-source=" & proofSource &
    " --artifact=" & artifact &
    " --policy=" & policy &
    " --receipt=producer-receipt.json"
  for source in sources:
    cmd.add(" --source=" & source)
  for extra in extraSources:
    cmd.add(" --source=" & extra)
  let (output, code) = execCmdEx(cmd, workingDir = RepoRoot)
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

var directProducer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
directProducer.documents[uri] = source
let directBootResponse = handleMessage(directProducer, %*{"jsonrpc": "2.0",
  "id": 1, "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in directBootResponse,
  "direct server path discovers the fold-fusion goal")
let directBoot = directBootResponse["result"]
var directGoalId = ""
for goal in directBoot["goals"]:
  if goal["name"].getStr() == "foldFusionGoal":
    directGoalId = goal["goalId"].getStr()
check(directGoalId.len > 0, "direct server path returns the goal ID")
let directRejected = handleMessage(directProducer, %*{"jsonrpc": "2.0",
  "id": 20, "method": "eponym/applyLemmaShed", "params": {
    "textDocument": {"uri": uri},
    "stateId": directBoot["stateId"].getStr(),
    "goalId": directGoalId,
    "lemma": {"file": (RepoRoot / "examples" / "refinement-fold-fusion.ep"),
      "proc": "lengthAfterMap", "arguments": ["xs"]},
    "nodes": directBoot["nodes"]}})
check("error" in directRejected and readFile(nimFile) == source and
    directProducer.documents[uri] == source,
  "rejected direct action leaves the accepted source unchanged")

let nim = findExe("nim")
if nim.len == 0: quit("nim not on PATH (agent fold-fusion consumer test)")
let serverPath = scratch / "lsp"
let serverBuild = quoteShell(nim) & " c --hints:off --path:" &
  quoteShell(RepoRoot / "src") & " --path:" &
  quoteShell(RepoRoot / "src" / "eponym") &
  " --nimcache:" & quoteShell(scratch / "nimcache-server") &
  " -o:" & quoteShell(serverPath) & " " &
  quoteShell(RepoRoot / "src" / "eponym" / "lsp.nim")
let (serverBuildOutput, serverBuildCode) = execCmdEx(serverBuild)
check(serverBuildCode == 0,
  "build public stdio LSP server: " & serverBuildOutput)
if serverBuildCode != 0: quit(1)

var child = startProcess(serverPath, options = {poUsePath})
let input = child.inputStream
let output = child.outputStream
let initialized = request(input, output, 1, "initialize", %*{"capabilities": {}})
check("result" in initialized, "fold-fusion stdio initialize succeeds")
writeMessage(input, %*{"jsonrpc": "2.0", "method": "initialized",
  "params": {}})
let opened = notification(input, output, "textDocument/didOpen",
  %*{"textDocument": {"uri": uri, "languageId": "nim", "version": 1,
    "text": source}})
check("params" in opened,
  "stdio client opens the fold-fusion proof document")
let bootResponse = request(input, output, 2, "eponym/createShedState",
  %*{"textDocument": {"uri": uri}})
check("result" in bootResponse,
  "stdio agent inspects the open fold-fusion goal")
let boot = bootResponse["result"]
var goalId = ""
for goal in boot["goals"]:
  if goal["name"].getStr() == "foldFusionGoal":
    goalId = goal["goalId"].getStr()
check(goalId.len > 0, "stdio agent receives the fold-fusion goal ID")

let stdioRejected = request(input, output, 3, "eponym/applyLemmaShed", %*{
  "textDocument": {"uri": uri}, "stateId": boot["stateId"].getStr(),
  "goalId": goalId,
  "lemma": {"file": (RepoRoot / "examples" / "refinement-fold-fusion.ep"),
    "proc": "lengthAfterMap", "arguments": ["xs"]},
  "nodes": boot["nodes"]})
check("error" in stdioRejected and readFile(nimFile) == source,
  "stdio rejected action leaves the client source unchanged")

let applied = request(input, output, 4, "eponym/applyLemmaShed", %*{
  "textDocument": {"uri": uri}, "stateId": boot["stateId"].getStr(),
  "goalId": goalId,
  "lemma": {"file": (RepoRoot / "examples" / "refinement-fold-fusion.ep"),
    "proc": "mapThenLengthProof", "arguments": ["xs"]},
  "nodes": boot["nodes"]})
check("result" in applied,
  "stdio agent applies the pinned fold-fusion theorem")
let appliedResult = applied["result"]
let proposedSource = appliedResult["documentText"].getStr()
check(proposedSource.contains("mapThenLengthProof (xs)"),
  "stdio proposal names the verified projection witness")
writeFile(nimFile, proposedSource)

let compiledAfter = compileFixture(nimFile, producerDir)
check(compiledAfter.ok, "stdio client adopts and recompiles the proposal: " &
  compiledAfter.output)
if not compiledAfter.ok: quit(1)
let changed = notification(input, output, "textDocument/didChange", %*{
  "textDocument": {"uri": uri, "version": 2},
  "contentChanges": [{"text": proposedSource}]})
check("params" in changed,
  "stdio client synchronizes the adopted proposal")
check(appliedResult["goals"].len == 0,
  "stdio proposal has no remaining goals")
let committed = request(input, output, 5, "eponym/commit", %*{
  "textDocument": {"uri": uri},
  "stateId": appliedResult["successorStateId"].getStr(),
  "nodes": appliedResult["nodes"]})
check("result" in committed and committed["result"]["committed"].getBool(),
  "stdio producer commits the client-adopted checked state")
check(committed["result"]["documentText"].getStr() == proposedSource,
  "stdio commit acknowledges the adopted source exactly")
let receipt = committed["result"]["receipt"]
check(receipt["schema"].getStr() == "eponym.checked-state-receipt/v1",
  "stdio commit returns a versioned checked-source receipt")
writeMessage(input, %*{"jsonrpc": "2.0", "method": "exit"})
check(child.waitForExit(5000) == 0, "fold-fusion stdio server exits cleanly")
close(child)

# Persist only caller-visible contents and the producer receipt, through
# the public exporter tool in a separate process. The trusted policy
# digest remains a consumer-side constant below, outside the bundle; the
# exporter's printed digest is checked against it, never trusted as the
# pin itself.
let epSource = readFile(epFile)
let artifactSource = readFile(RepoRoot / "examples" / "refinement-fold-fusion.json")
let policySource = readFile(RepoRoot / "examples" / "trust-policies" / "fold-fusion-v1.json")
createDir(producerDir / "examples" / "trust-policies")
writeFile(producerDir / "examples" / "refinement-fold-fusion.json", artifactSource)
writeFile(producerDir / "examples" / "trust-policies" / "fold-fusion-v1.json",
  policySource)
writeFile(producerDir / "producer-receipt.json", $receipt)
let bundlePath = producerDir / "agent-refinement-bundle.json"
let (exported, exportReport) = exportBundle(producerDir, bundlePath)
check(exported and exportReport.contains("\"status\":\"exported\"") and
    exportReport.contains("\"policySha256\":\"" & FoldPolicyDigest & "\""),
  "producer exporter writes the bundle and reports the policy digest: " &
    exportReport)
let bundle = parseJson(readFile(bundlePath))
# Exporter negatives: it refuses to overwrite, to bundle a traversing or
# duplicate source path, and to export a document edited after the
# receipt was issued.
let (overwriteOk, overwriteReport) = exportBundle(producerDir, bundlePath)
check(not overwriteOk and overwriteReport.contains("already exists"),
  "exporter refuses to overwrite an existing bundle: " & overwriteReport)
let (travExportOk, travExportReport) = exportBundle(producerDir,
  producerDir / "bundle-traversal-export.json", @["../outside.ep"])
check(not travExportOk and travExportReport.contains("invalid bundle path") and
    not fileExists(producerDir / "bundle-traversal-export.json"),
  "exporter rejects a traversing source path: " & travExportReport)
let (dupExportOk, dupExportReport) = exportBundle(producerDir,
  producerDir / "bundle-duplicate-export.json", @["lib/nat.ep"])
check(not dupExportOk and dupExportReport.contains("duplicate bundle path") and
    not fileExists(producerDir / "bundle-duplicate-export.json"),
  "exporter rejects a duplicate source path: " & dupExportReport)
writeFile(producerDir / "lib" / "extra.ep", "postulate extraAssumption : Nat\n")
let (extraExportOk, extraExportReport) = exportBundle(producerDir,
  producerDir / "bundle-extra-export.json", @["lib/extra.ep"])
check(not extraExportOk and
    extraExportReport.contains("not in the policy-pinned source closure") and
    not fileExists(producerDir / "bundle-extra-export.json"),
  "exporter rejects a source outside the policy-pinned closure: " &
    extraExportReport)
writeFile(nimFile, proposedSource & "\n# edited after receipt\n")
let (staleOk, staleReport) = exportBundle(producerDir,
  producerDir / "bundle-stale-export.json")
check(not staleOk and
    staleReport.contains("does not match producer receipt digest") and
    not fileExists(producerDir / "bundle-stale-export.json"),
  "exporter rejects a document edited after its receipt: " & staleReport)
writeFile(nimFile, proposedSource)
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

# Strict direct codegen: the same materialized bundle files compile
# through an ordinary strict `eponymBlock` with `requireCompiled()` — no
# test-only runtime bridge and no interpreter-backed `runtimeValue`
# wrapper. The accepted `mapThenLength` passes bare `suc` to `map`, which
# eta-expands at the function-typed position (#805).
let directPath = consumerDir / "direct_fold_fusion.nim"
writeFile(directPath,
  "import eponym_mac\n\n" &
  "eponymBlock:\n" &
  "  import \"examples/refinement-fold-fusion.ep\"\n" &
  "  runtimeType(Nat, int)\n" &
  "  runtimeList(List)\n" &
  "  proc directMapThenLength(xs: List[Nat]): Nat = mapThenLength(xs)\n" &
  "  proc directLengthAfterMap(xs: List[Nat]): Nat = lengthAfterMap(xs)\n" &
  "  requireCompiled()\n\n" &
  "doAssert directMapThenLength(@[1, 2, 3]) == 3\n" &
  "doAssert directLengthAfterMap(@[1, 2, 3]) == 3\n" &
  "doAssert directMapThenLength(@[]) == 0\n" &
  "echo \"ok: accepted fold-fusion implementation runs through strict direct codegen\"\n")
let direct = compileFixture(directPath, consumerDir, run = true,
  sourceRoot = RepoRoot)
check(direct.ok and direct.output.contains(
    "ok: accepted fold-fusion implementation runs through strict direct codegen"),
  "fresh consumer compiles and runs the accepted implementation through strict direct Nim codegen: " &
    direct.output)
let directSidecarPath = directPath.changeFileExt("sheds.json")
let directSidecar = parseJson(readFile(directSidecarPath))
var checkedMapEntryPresent = false
for entry in directSidecar["runtimeEntries"].elems:
  if entry["checkedName"].getStr() == "mapThenLength" and
      entry["sourceFile"].getStr().endsWith("refinement-fold-fusion.ep") and
      entry["nimEntry"].getStr() == "eponymCompiledRepr_mapThenLength":
    checkedMapEntryPresent = true
    break
check(checkedMapEntryPresent,
  "fresh compiler sidecar binds the pinned fold-fusion definition to its generated direct Nim entry")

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
# policy-pinned closure hash in shared bundle validation, before
# materialization. The consumer root must stay empty: nothing rejected
# is left behind to compile, and the same root accepts a corrected
# bundle on retry. (Rejection after materialization, with cleanup, is
# exercised by the strict verifier path in the acceptance tool.)
var weakened2 = parseJson($bundle)
weakened2["proofSource"]["source"] = %weakenedSpec
let weakened2Path = producerDir / "bundle-weakened2.json"
writeFile(weakened2Path, $weakened2)
createDir(scratch / "consumer-weakened2")
let (weak2Ok, weak2Report) = acceptBundle(weakened2Path,
  scratch / "consumer-weakened2", FoldPolicyDigest)
var weak2RootEmpty = dirExists(scratch / "consumer-weakened2")
if weak2RootEmpty:
  for _ in walkDir(scratch / "consumer-weakened2"):
    weak2RootEmpty = false
check(not weak2Ok and weak2Report.contains(
    "does not match policy-pinned hash: examples/refinement-fold-fusion.ep") and
    weak2RootEmpty,
  "consumer rejects a weakened spec and leaves the consumer root empty: " &
    weak2Report)
let (retryOk, retryReport) = acceptBundle(bundlePath,
  scratch / "consumer-weakened2", FoldPolicyDigest)
check(retryOk and retryReport.contains("\"status\":\"accepted\""),
  "consumer root accepts a corrected bundle after a rejection: " &
    retryReport)

# A rejection after materialization (here: an artifact whose bytes no
# longer match the policy pin, caught by the strict verifier) removes
# the materialized files again, root included when the tool created it.
var alteredArtifact = parseJson($bundle)
alteredArtifact["artifact"]["source"] =
  %(alteredArtifact["artifact"]["source"].getStr() & "\n")
let alteredArtifactPath = producerDir / "bundle-altered-artifact.json"
writeFile(alteredArtifactPath, $alteredArtifact)
let (alteredOk, alteredReport) = acceptBundle(alteredArtifactPath,
  scratch / "consumer-altered-artifact", FoldPolicyDigest)
check(not alteredOk and alteredReport.contains(
    "refinement artifact SHA-256 does not match policy pin") and
    not dirExists(scratch / "consumer-altered-artifact"),
  "consumer cleans up materialized files after a verifier rejection: " &
    alteredReport)

# A swapped document with a refreshed receipt digest must not ride on the
# proof's acceptance: the document has to import the bundled proof source.
var swapped = parseJson($bundle)
let swappedDoc = "echo \"unrelated implementation\"\n"
swapped["document"]["source"] = %swappedDoc
swapped["producerReceipt"]["sourceDigests"][0]["sha256"] =
  %sha256Hex(swappedDoc)
let swappedPath = producerDir / "bundle-swapped-document.json"
writeFile(swappedPath, $swapped)
let (swapOk, swapReport) = acceptBundle(swappedPath,
  scratch / "consumer-swapped", FoldPolicyDigest)
check(not swapOk and swapReport.contains(
    "does not import the bundled proof source") and
    not dirExists(scratch / "consumer-swapped"),
  "consumer rejects a swapped document with a refreshed receipt: " &
    swapReport)

# The bundled closure must be exactly the policy-pinned closure: an extra
# unpinned .ep source, or a missing pinned one, is a malformed export even
# though the proof itself is untouched.
var extraSource = parseJson($bundle)
extraSource["sources"].add(%*{"path": "lib/extra.ep",
  "source": "postulate extraAssumption : Nat\n"})
let extraSourcePath = producerDir / "bundle-extra-source.json"
writeFile(extraSourcePath, $extraSource)
let (extraOk, extraReport) = acceptBundle(extraSourcePath,
  scratch / "consumer-extra-source", FoldPolicyDigest)
check(not extraOk and
    extraReport.contains("not in the policy-pinned source closure") and
    not dirExists(scratch / "consumer-extra-source"),
  "consumer rejects an extra unpinned bundle source: " & extraReport)
var missingSource = parseJson($bundle)
var keptSources = newJArray()
for entry in missingSource["sources"]:
  if entry["path"].getStr() != "lib/eq.ep":
    keptSources.add(entry)
missingSource["sources"] = keptSources
let missingSourcePath = producerDir / "bundle-missing-source.json"
writeFile(missingSourcePath, $missingSource)
let (missingOk, missingReport) = acceptBundle(missingSourcePath,
  scratch / "consumer-missing-source", FoldPolicyDigest)
check(not missingOk and
    missingReport.contains("missing a policy-pinned source: lib/eq.ep") and
    not dirExists(scratch / "consumer-missing-source"),
  "consumer rejects a bundle missing a pinned source: " & missingReport)

# A document that also imports an .ep file outside the pinned closure
# (with a refreshed receipt digest) must not ride on the proof's
# acceptance: those definitions were never checked against the policy.
var extraImport = parseJson($bundle)
let extraImportDoc = proposedSource.replace(
  "import \"examples/refinement-fold-fusion.ep\"",
  "import \"examples/refinement-fold-fusion.ep\"\n  import \"lib/extra.ep\"")
extraImport["document"]["source"] = %extraImportDoc
extraImport["producerReceipt"]["sourceDigests"][0]["sha256"] =
  %sha256Hex(extraImportDoc)
let extraImportPath = producerDir / "bundle-extra-import.json"
writeFile(extraImportPath, $extraImport)
let (extraImportOk, extraImportReport) = acceptBundle(extraImportPath,
  scratch / "consumer-extra-import", FoldPolicyDigest)
check(not extraImportOk and
    extraImportReport.contains("outside the bundled") and
    not dirExists(scratch / "consumer-extra-import"),
  "consumer rejects a document importing an unpinned .ep file: " &
    extraImportReport)

# The same smuggled import spelled so an exact `import "..."` search
# would miss it: the embedded block macro works from Nim AST, so extra
# spacing and a second comma-separated import elaborate identically.
for (label, spelling) in [
    ("spaced", "import \"examples/refinement-fold-fusion.ep\"\n" &
      "  import  \"lib/extra.ep\""),
    ("comma", "import \"examples/refinement-fold-fusion.ep\", " &
      "\"lib/extra.ep\""),
    # The macro reads the decoded strVal, so an escaped dot still names
    # lib/extra.ep while an undecoded scan sees no `.ep` suffix.
    ("escaped", "import \"examples/refinement-fold-fusion.ep\"\n" &
      "  import \"lib/extra\\x2eep\""),
    ("unicode-escaped", "import \"examples/refinement-fold-fusion.ep\"\n" &
      "  import \"lib/extra\\u002eep\"")]:
  var variant = parseJson($bundle)
  let variantDoc = proposedSource.replace(
    "import \"examples/refinement-fold-fusion.ep\"", spelling)
  variant["document"]["source"] = %variantDoc
  variant["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(variantDoc)
  let variantPath = producerDir / ("bundle-extra-import-" & label & ".json")
  writeFile(variantPath, $variant)
  let (variantOk, variantReport) = acceptBundle(variantPath,
    scratch / ("consumer-extra-import-" & label), FoldPolicyDigest)
  check(not variantOk and
      variantReport.contains("outside the bundled") and
      not dirExists(scratch / ("consumer-extra-import-" & label)),
    "consumer rejects a " & label & "-spelled unpinned .ep import: " &
      variantReport)

# A document that introduces its own unchecked assumption (here an
# embedded postulate, with a refreshed receipt digest) must not ride on
# the proof's acceptance: postulates in the pinned .ep closure are
# governed by the policy's allowed assumptions, but one declared in the
# document itself was never checked against that policy.
var docPostulate = parseJson($bundle)
let docPostulateDoc = proposedSource.replace(
  "  runtimeValue(mapThenLength)",
  "  postulate smuggledAssumption : Nat\n" &
  "  runtimeValue(mapThenLength)")
docPostulate["document"]["source"] = %docPostulateDoc
docPostulate["producerReceipt"]["sourceDigests"][0]["sha256"] =
  %sha256Hex(docPostulateDoc)
let docPostulatePath = producerDir / "bundle-document-postulate.json"
writeFile(docPostulatePath, $docPostulate)
let (docPostOk, docPostReport) = acceptBundle(docPostulatePath,
  scratch / "consumer-document-postulate", FoldPolicyDigest)
check(not docPostOk and
    docPostReport.contains("unchecked assumption") and
    docPostReport.contains("postulate") and
    not dirExists(scratch / "consumer-document-postulate"),
  "consumer rejects a document postulate with a refreshed receipt: " &
    docPostReport)

# The same hole one step removed: a `bindPostulate*` directive binds a
# Nim procedure to a postulate as a block-level axiom. Even binding a
# policy-allowed postulate to an unauthorized host adapter must not ride
# on the proof's acceptance with a refreshed receipt digest.
for directive in ["bindPostulate(smuggledAdapter, hostProc)",
    "bindPostulateValue(smuggledAdapter, hostProc)",
    "bindPostulateMutable(smuggledAdapter, hostProc, Nat, Nat)",
    "bindPostulatePair(smuggledAdapter, hostProc, Nat, Nat, Nat)",
    "bindPostulatePairTrusted(smuggledAdapter, hostProc, Nat, Nat, Nat)"]:
  let name = directive.split('(')[0]
  var docBind = parseJson($bundle)
  let docBindDoc = proposedSource.replace(
    "  runtimeValue(mapThenLength)",
    "  " & directive & "\n" &
    "  runtimeValue(mapThenLength)")
  docBind["document"]["source"] = %docBindDoc
  docBind["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(docBindDoc)
  let docBindPath = producerDir / ("bundle-document-" & name & ".json")
  writeFile(docBindPath, $docBind)
  let (docBindOk, docBindReport) = acceptBundle(docBindPath,
    scratch / ("consumer-document-" & name), FoldPolicyDigest)
  check(not docBindOk and
      docBindReport.contains("unchecked assumption") and
      docBindReport.contains(name) and
      not dirExists(scratch / ("consumer-document-" & name)),
    "consumer rejects a document " & name &
      " adapter with a refreshed receipt: " & docBindReport)

# A manual eliminator is a postulate-like constant (a Pi type with no
# definition) and `red` adds computation rules trusted like an axiom, so
# either one declared in the document is an unchecked assumption the
# policy never authorized, even with a refreshed receipt digest.
for directive in ["elim(smuggled, Pi(u: Nat, Eq Nat zero (suc zero)))",
    "red(smuggled(C, t, f, true), t)"]:
  let name = directive.split('(')[0]
  var docElim = parseJson($bundle)
  let docElimDoc = proposedSource.replace(
    "  runtimeValue(mapThenLength)",
    "  " & directive & "\n" &
    "  runtimeValue(mapThenLength)")
  docElim["document"]["source"] = %docElimDoc
  docElim["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(docElimDoc)
  let docElimPath = producerDir / ("bundle-document-" & name & ".json")
  writeFile(docElimPath, $docElim)
  let (docElimOk, docElimReport) = acceptBundle(docElimPath,
    scratch / ("consumer-document-" & name), FoldPolicyDigest)
  check(not docElimOk and
      docElimReport.contains("unchecked assumption") and
      docElimReport.contains(name) and
      not dirExists(scratch / ("consumer-document-" & name)),
    "consumer rejects a document " & name &
      " directive with a refreshed receipt: " & docElimReport)

# A document runtimeCodec trusts its custom encoder/decoder behavior and
# a runtimeTypeWitness trusts the Eponym-type/host-carrier correspondence
# it selects, so either one declared in the document is an unauthorized
# adapter the policy never covered, even with a refreshed receipt digest.
for directive in ["runtimeCodec(Nat, int, encNat, decNat)",
    "runtimeTypeWitness(Nat, int)"]:
  let name = directive.split('(')[0]
  var docAdapter = parseJson($bundle)
  let docAdapterDoc = proposedSource.replace(
    "  runtimeValue(mapThenLength)",
    "  " & directive & "\n" &
    "  runtimeValue(mapThenLength)")
  docAdapter["document"]["source"] = %docAdapterDoc
  docAdapter["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(docAdapterDoc)
  let docAdapterPath = producerDir / ("bundle-document-" & name & ".json")
  writeFile(docAdapterPath, $docAdapter)
  let (docAdapterOk, docAdapterReport) = acceptBundle(docAdapterPath,
    scratch / ("consumer-document-" & name), FoldPolicyDigest)
  check(not docAdapterOk and
      docAdapterReport.contains("unchecked assumption") and
      docAdapterReport.contains(name) and
      not dirExists(scratch / ("consumer-document-" & name)),
    "consumer rejects a document " & name &
      " adapter with a refreshed receipt: " & docAdapterReport)

# A document that imports the pinned proof source but never references
# the policy-pinned accepted implementation (`projection.term`, here
# `mapThenLength`) is a mismatched runtime entry: acceptance of the proof
# must not read as acceptance of an unrelated document, even with a
# refreshed receipt digest. A mention in a comment or string is not a
# reference.
for (label, doc) in [
    ("absent-entry",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n"),
    ("comment-entry",
      "# mapThenLength\nimport eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n" &
      "echo \"mapThenLength\"\n"),
    # A `##[` documentation block comment is still a comment: blanking
    # only its first line would leave the mention below scanned as code.
    ("doc-comment-entry",
      "##[\nmapThenLength\n]##\nimport eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n"),
    # A `]#` does not close a `##[` documentation block comment in Nim
    # (only `]##` does): treating the closers as interchangeable would
    # leave the mention below scanned as code.
    ("doc-comment-plain-close-entry",
      "##[\n]#\nmapThenLength\n]##\nimport eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n"),
    # A raw long string is still a string: stopping the raw-string scan
    # at the first quote of the opening triple would leave the mention
    # below scanned as code.
    ("raw-long-string-entry",
      "let mention = r\"\"\"\nmapThenLength\n\"\"\"\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n"),
    # A member, qualified, field-name, or named-argument mention spells
    # the entry name without referencing the accepted implementation:
    # `box.mapThenLength` is the box's field, `Box(mapThenLength: 1)`
    # names a field, and `show(mapThenLength = 1)` names a parameter.
    # None of them touches the in-scope binding, so a document whose
    # only mention is one of those is a mismatched runtime entry too.
    ("member-entry",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n" &
      "type Box = object\n  mapThenLength: int\n" &
      "echo Box(mapThenLength: 1).mapThenLength\n"),
    ("field-entry",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n" &
      "type Box = object\n  mapThenLength: int\n" &
      "echo 1\n"),
    ("named-arg-entry",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n" &
      "proc show(x: int): int = x\n" &
      "echo show(mapThenLength = 1)\n"),
    ("qualified-entry",
      "import std/strutils\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc unrelated (n: Nat) : Nat = suc n\n" &
      "echo strutils.mapThenLength\n")]:
  var mismatched = parseJson($bundle)
  mismatched["document"]["source"] = %doc
  mismatched["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(doc)
  let mismatchedPath = producerDir / ("bundle-" & label & ".json")
  writeFile(mismatchedPath, $mismatched)
  let (mismatchedOk, mismatchedReport) = acceptBundle(mismatchedPath,
    scratch / ("consumer-" & label), FoldPolicyDigest)
  check(not mismatchedOk and
      mismatchedReport.contains("does not reference") and
      mismatchedReport.contains("mapThenLength") and
      not dirExists(scratch / ("consumer-" & label)),
    "consumer rejects a " & label &
      " document with a refreshed receipt: " & mismatchedReport)

# Referencing the entry name is not enough if the document binds that
# name itself: the reference then resolves to the document's own
# unchecked definition, not the policy-pinned accepted implementation,
# and acceptance would ride on code the proof never covered. Nim
# identifiers are style-insensitive apart from the first letter, so a
# `map_then_length` binding shadows `mapThenLength` just the same.
for (label, doc) in [
    ("nim-let-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "let mapThenLength = 0\n" &
      "echo mapThenLength\n"),
    ("nim-style-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "let map_then_length = 0\n" &
      "echo mapThenLength\n"),
    ("nim-proc-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "proc mapThenLength(x: int): int = x + 1\n" &
      "echo mapThenLength(1)\n"),
    ("block-proc-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc mapThenLength (n : Nat) : Nat = suc n\n"),
    # A parameter binder shadows just as a declaration does: the
    # reference in the body resolves to the caller's argument, not the
    # accepted implementation.
    ("nim-param-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "proc run(mapThenLength: int): int = mapThenLength\n" &
      "echo run(0)\n"),
    ("nim-param-style-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "proc run(map_then_length: int): int = mapThenLength\n" &
      "echo run(0)\n"),
    ("nim-param-shared-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "proc run(a, mapThenLength: int): int = mapThenLength\n" &
      "echo run(0, 1)\n"),
    ("nim-param-second-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "proc run(a: int; mapThenLength: int): int = mapThenLength\n" &
      "echo run(0, 1)\n"),
    ("nim-anon-proc-param-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "let run = proc(mapThenLength: int): int = mapThenLength\n" &
      "echo run(0)\n"),
    ("block-param-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc useIt (mapThenLength : Nat) : Nat = mapThenLength\n"),
    ("block-lam-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "  proc useIt (n : Nat) : Nat =\n" &
      "    (lam(mapThenLength: Nat) => mapThenLength) n\n"),
    # An `as` binder shadows too: `except E as name` binds the
    # exception, and an import alias binds the module, under the
    # entry name.
    ("nim-except-as-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "try:\n  raise newException(ValueError, \"x\")\n" &
      "except ValueError as mapThenLength:\n" &
      "  echo mapThenLength.msg\n"),
    ("nim-except-as-style-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "try:\n  raise newException(ValueError, \"x\")\n" &
      "except ValueError as map_then_length:\n" &
      "  echo mapThenLength.msg\n"),
    ("nim-import-alias-shadow",
      "import std/strutils as mapThenLength\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.contains(\"abc\", \"b\")\n"),
    ("nim-import-alias-style-shadow",
      "import std/strutils as map_then_length\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.contains(\"abc\", \"b\")\n"),
    # A section-style declaration binds on its indented entry lines,
    # not only on the keyword's line: the second entry shadows just
    # as a same-line `let` does.
    ("nim-let-section-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "let\n  a = 1\n  mapThenLength = 0\n" &
      "echo mapThenLength\n"),
    ("nim-var-section-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "var\n  a = 1\n  map_then_length: int\n" &
      "echo mapThenLength\n"),
    ("nim-const-section-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "const\n  a = 1\n  mapThenLength = 2\n" &
      "echo mapThenLength\n"),
    ("nim-type-section-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "type\n  Foo = int\n  mapThenLength = int\n" &
      "echo mapThenLength(3)\n"),
    # An enum member is a binding in the enclosing scope too.
    ("nim-enum-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "type E = enum other, map_then_length\n" &
      "echo mapThenLength\n"),
    ("nim-enum-section-shadow",
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "type E = enum\n  other = 5,\n  mapThenLength = 9\n" &
      "echo mapThenLength\n"),
    # An import binds names too: a module whose name is the entry
    # name (plain, path-qualified, in a bracket list, or in a
    # section-style import list), a symbol brought in by
    # `from module import name`, and the module name bound by
    # `from name import nil` all shadow the accepted
    # implementation just as an import alias does.
    ("nim-import-module-shadow",
      "import mapThenLength\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.helper()\n"),
    ("nim-import-path-shadow",
      "import sub/map_then_length\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.helper()\n"),
    ("nim-import-bracket-shadow",
      "import sub/[other, mapThenLength]\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.helper()\n"),
    ("nim-import-section-shadow",
      "import\n  mapThenLength,\n  std/strutils\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.helper()\n"),
    ("nim-from-import-shadow",
      "from evil import other, mapThenLength\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength(1)\n"),
    ("nim-from-import-style-shadow",
      "from evil import map_then_length\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength(1)\n"),
    ("nim-from-import-section-shadow",
      "from evil import\n  other,\n  mapThenLength\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength(1)\n"),
    ("nim-from-import-nil-shadow",
      "from mapThenLength import nil\n" &
      "import eponym_mac\n\neponymBlock:\n" &
      "  import \"examples/refinement-fold-fusion.ep\"\n" &
      "echo mapThenLength.helper()\n")]:
  var shadowed = parseJson($bundle)
  shadowed["document"]["source"] = %doc
  shadowed["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(doc)
  let shadowedPath = producerDir / ("bundle-" & label & ".json")
  writeFile(shadowedPath, $shadowed)
  let (shadowedOk, shadowedReport) = acceptBundle(shadowedPath,
    scratch / ("consumer-" & label), FoldPolicyDigest)
  check(not shadowedOk and
      shadowedReport.contains("shadows") and
      shadowedReport.contains("mapThenLength") and
      not dirExists(scratch / ("consumer-" & label)),
    "consumer rejects a " & label &
      " document with a refreshed receipt: " & shadowedReport)

# Renaming on import does not bind the entry name: the alias is the
# only new binding, so a document that imports the entry name under
# another name still references the accepted implementation.
for (label, line) in [
    ("nim-import-renamed", "import mapThenLength as mtl\n"),
    ("nim-from-import-renamed",
      "from evil import mapThenLength as other\n")]:
  var renamed = parseJson($bundle)
  let renamedDoc = line & proposedSource
  renamed["document"]["source"] = %renamedDoc
  renamed["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(renamedDoc)
  let renamedPath = producerDir / ("bundle-" & label & ".json")
  writeFile(renamedPath, $renamed)
  let (renamedOk, renamedReport) = acceptBundle(renamedPath,
    scratch / ("consumer-" & label), FoldPolicyDigest)
  check(renamedOk,
    "consumer accepts a " & label &
      " document: " & renamedReport)

# A member/field mention alongside a real bare reference is fine: the
# field named like the entry does not shadow it, and the document
# still references the accepted implementation.
var memberMention = parseJson($bundle)
let memberMentionDoc = proposedSource &
  "\ntype Box = object\n  mapThenLength: int\n" &
  "echo Box(mapThenLength: 1).mapThenLength\n"
memberMention["document"]["source"] = %memberMentionDoc
memberMention["producerReceipt"]["sourceDigests"][0]["sha256"] =
  %sha256Hex(memberMentionDoc)
let memberMentionPath = producerDir / "bundle-member-mention.json"
writeFile(memberMentionPath, $memberMention)
let (memberMentionOk, memberMentionReport) = acceptBundle(
  memberMentionPath, scratch / "consumer-member-mention",
  FoldPolicyDigest)
check(memberMentionOk,
  "consumer accepts a member-mention document: " & memberMentionReport)

# An `include` splices a file that is never in the bundle into the
# document, so its definitions — including one binding the entry
# name — are unchecked, and in the consumer root the include resolves
# against whatever the environment provides. Every spelling is
# rejected, even with a refreshed receipt digest.
for (label, line) in [
    ("nim-include", "include evil\n"),
    ("nim-include-string", "include \"evil\"\n"),
    ("nim-include-section", "include\n  evil\n"),
    ("nim-include-when", "when true: include evil\n"),
    ("nim-include-semicolon", "echo 1; include evil\n")]:
  var included = parseJson($bundle)
  let includedDoc = line & proposedSource
  included["document"]["source"] = %includedDoc
  included["producerReceipt"]["sourceDigests"][0]["sha256"] =
    %sha256Hex(includedDoc)
  let includedPath = producerDir / ("bundle-" & label & ".json")
  writeFile(includedPath, $included)
  let (includedOk, includedReport) = acceptBundle(includedPath,
    scratch / ("consumer-" & label), FoldPolicyDigest)
  check(not includedOk and
      includedReport.contains("includes a file outside") and
      not dirExists(scratch / ("consumer-" & label)),
    "consumer rejects a " & label &
      " document with a refreshed receipt: " & includedReport)

# A mention of `include` in a comment or string is not a statement:
# the document still references the accepted implementation.
var mention = parseJson($bundle)
let mentionDoc = "# include evil\nlet mention = \"include evil\"\n" &
  proposedSource
mention["document"]["source"] = %mentionDoc
mention["producerReceipt"]["sourceDigests"][0]["sha256"] =
  %sha256Hex(mentionDoc)
let mentionPath = producerDir / "bundle-nim-include-mention.json"
writeFile(mentionPath, $mention)
let (mentionOk, mentionReport) = acceptBundle(mentionPath,
  scratch / "consumer-nim-include-mention", FoldPolicyDigest)
check(mentionOk,
  "consumer accepts a nim-include-mention document: " & mentionReport)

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
let directMutant = compileFixture(directPath, consumerDir,
  sourceRoot = RepoRoot)
check(not directMutant.ok and
    directMutant.output.contains("eponymBlock elaboration error"),
  "strict direct codegen rejects the behavior mutant that no longer proves the checked claim: " &
    directMutant.output)

# Second profile: the same exporter/consumer pair accepts a reversal-v1
# bundle, so acceptance is not fold-fusion-shaped. The document is a
# strict direct-codegen consumer of the pinned proof source
# (`lib/reverse.ep`): `revNat` is the accepted implementation, checked
# against the `reverse` specification by `revAccNil` in the document
# itself. The producer receipt comes from the same LSP commit path as
# above (no open goals); it stays producer evidence only.
let revProducerDir = scratch / "producer-reversal"
let revConsumerDir = scratch / "consumer-reversal"
createDir(revProducerDir / "lib")
createDir(revProducerDir / "examples" / "trust-policies")
for lib in ["calc", "eq", "list", "nat", "reverse"]:
  copyFile(RepoRoot / "lib" / (lib & ".ep"),
    revProducerDir / "lib" / (lib & ".ep"))
copyFile(RepoRoot / "examples" / "refinement-reversal.json",
  revProducerDir / "examples" / "refinement-reversal.json")
copyFile(RepoRoot / "examples" / "trust-policies" / "reversal-v1.json",
  revProducerDir / "examples" / "trust-policies" / "reversal-v1.json")
let revDocPath = revProducerDir / "agent_reversal.nim"
let revDocSource = "import eponym_mac\n\n" &
  "eponymBlock:\n" &
  "  import \"lib/reverse.ep\"\n" &
  "  runtimeType(Nat, int)\n" &
  "  runtimeList(List)\n" &
  "  requireCompiled()\n" &
  "  proc revNat (xs: List Nat) : List Nat = " &
    "revAcc Nat xs (vecnil[Nat]())\n" &
  "  proc revSpecNat (xs: List Nat) : List Nat = reverse Nat xs\n" &
  "  compileTimeOnly(revNatCorrect)\n" &
  "  proc revNatCorrect (xs: List Nat) : " &
    "Eq (List Nat) (revNat xs) (revSpecNat xs) = revAccNil Nat xs\n\n" &
  "when isMainModule:\n" &
  "  doAssert revNat(@[1, 2, 3]) == @[3, 2, 1]\n" &
  "  doAssert revSpecNat(@[1, 2, 3]) == @[3, 2, 1]\n" &
  "  doAssert revNat(@[]) == @[]\n" &
  "  echo \"ok: accepted reversal implementation runs through " &
    "strict direct codegen\"\n"
writeFile(revDocPath, revDocSource)
let revCompiled = compileFixture(revDocPath, revProducerDir, run = true,
  workingDir = revProducerDir)
check(revCompiled.ok and revCompiled.output.contains(
    "ok: accepted reversal implementation runs through strict direct codegen"),
  "producer reversal document compiles and runs through strict direct codegen: " &
    revCompiled.output)
let revUri = "file://" & revDocPath
var revProducer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
revProducer.documents[revUri] = revDocSource
let revBootResponse = handleMessage(revProducer, %*{"jsonrpc": "2.0",
  "id": 10, "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": revUri}}})
check("result" in revBootResponse and
    revBootResponse["result"]["goals"].len == 0,
  "reversal document has no remaining goals")
let revCommitted = handleMessage(revProducer, %*{"jsonrpc": "2.0",
  "id": 11, "method": "eponym/commit", "params": {
    "textDocument": {"uri": revUri},
    "stateId": revBootResponse["result"]["stateId"].getStr(),
    "nodes": revBootResponse["result"]["nodes"]}})
check("result" in revCommitted, "producer commits the checked reversal state")
writeFile(revProducerDir / "producer-receipt.json",
  $revCommitted["result"]["receipt"])
let revBundlePath = revProducerDir / "agent-reversal-bundle.json"
let (revExported, revExportReport) = exportBundle(revProducerDir,
  revBundlePath, document = "agent_reversal.nim",
  proofSource = "lib/reverse.ep",
  artifact = "examples/refinement-reversal.json",
  policy = "examples/trust-policies/reversal-v1.json",
  sources = @["lib/calc.ep", "lib/eq.ep", "lib/list.ep", "lib/nat.ep"])
check(revExported and revExportReport.contains("\"status\":\"exported\"") and
    revExportReport.contains(
      "\"policySha256\":\"" & ReversalPolicyDigest & "\""),
  "producer exporter writes the reversal bundle: " & revExportReport)
# The fold-fusion policy pin does not authorize the reversal bundle:
# caller authorization is per-policy, from outside the bundle.
let (revWrongPinOk, revWrongPinReport) = acceptBundle(revBundlePath,
  scratch / "consumer-reversal-wrong-pin", FoldPolicyDigest)
check(not revWrongPinOk and revWrongPinReport.contains(
    "does not match caller-pinned digest") and
    not dirExists(scratch / "consumer-reversal-wrong-pin"),
  "consumer rejects the reversal bundle under the fold-fusion policy pin: " &
    revWrongPinReport)
let (revAccepted, revReport) = acceptBundle(revBundlePath, revConsumerDir,
  ReversalPolicyDigest)
check(revAccepted and revReport.contains("\"status\":\"accepted\"") and
    revReport.contains("\"profile\":\"reversal-v1\"") and
    revReport.contains("\"trustedForAcceptance\":false"),
  "fresh consumer independently accepts the reversal bundle: " & revReport)
let revRuntime = compileFixture(revConsumerDir / "agent_reversal.nim",
  revConsumerDir, run = true, workingDir = revConsumerDir)
check(revRuntime.ok and revRuntime.output.contains(
    "ok: accepted reversal implementation runs through strict direct codegen"),
  "fresh consumer compiles and runs the accepted reversal implementation " &
    "through strict direct Nim codegen: " & revRuntime.output)
# Behavior mutant on the materialized proof source: `revAcc` drops the
# head instead of accumulating it, so the pinned proof no longer checks
# and recompiling the materialized document fails.
let revMutantEp = revConsumerDir / "lib" / "reverse.ep"
writeFile(revMutantEp, readFile(revMutantEp).replace(
  "ih (cons A x a)", "ih a"))
let revMutant = compileFixture(revConsumerDir / "agent_reversal.nim",
  revConsumerDir, workingDir = revConsumerDir)
check(not revMutant.ok and
    revMutant.output.contains("eponymBlock elaboration error"),
  "strict direct codegen rejects the reversal behavior mutant: " &
    revMutant.output)

# Third profile: reversal-v1.2-generalize, the strict verifier's remaining
# profile. The claim is general in the element type and accumulator, so
# the document instantiates the accepted implementation at two element
# types (`List Nat` and `List (List Nat)`), each checked against the
# `reverse` specification by `revAccNil`. Neither earlier policy pin
# authorizes this bundle.
let genProducerDir = scratch / "producer-reversal-generalized"
let genConsumerDir = scratch / "consumer-reversal-generalized"
createDir(genProducerDir / "lib")
createDir(genProducerDir / "examples" / "trust-policies")
for lib in ["calc", "eq", "list", "nat", "reverse"]:
  copyFile(RepoRoot / "lib" / (lib & ".ep"),
    genProducerDir / "lib" / (lib & ".ep"))
copyFile(RepoRoot / "examples" / "refinement-reversal-v1.2.json",
  genProducerDir / "examples" / "refinement-reversal-v1.2.json")
copyFile(RepoRoot / "examples" / "trust-policies" /
    "reversal-v1.2-generalize.json",
  genProducerDir / "examples" / "trust-policies" /
    "reversal-v1.2-generalize.json")
let genDocPath = genProducerDir / "agent_reversal_generalized.nim"
let genDocSource = "import eponym_mac\n\n" &
  "eponymBlock:\n" &
  "  import \"lib/reverse.ep\"\n" &
  "  runtimeType(Nat, int)\n" &
  "  runtimeList(List)\n" &
  "  requireCompiled()\n" &
  "  proc revNat (xs: List Nat) : List Nat = " &
    "revAcc Nat xs (vecnil[Nat]())\n" &
  "  proc revNested (xs: List (List Nat)) : List (List Nat) = " &
    "revAcc (List Nat) xs (vecnil[List Nat]())\n" &
  "  compileTimeOnly(revNatCorrect)\n" &
  "  proc revNatCorrect (xs: List Nat) : " &
    "Eq (List Nat) (revNat xs) (reverse Nat xs) = revAccNil Nat xs\n" &
  "  compileTimeOnly(revNestedCorrect)\n" &
  "  proc revNestedCorrect (xs: List (List Nat)) : " &
    "Eq (List (List Nat)) (revNested xs) (reverse (List Nat) xs) = " &
    "revAccNil (List Nat) xs\n\n" &
  "when isMainModule:\n" &
  "  doAssert revNat(@[1, 2, 3]) == @[3, 2, 1]\n" &
  "  doAssert revNested(@[@[1], @[2, 3]]) == @[@[2, 3], @[1]]\n" &
  "  doAssert revNested(@[]) == @[]\n" &
  "  var invalidNestedNatRejected = false\n" &
  "  try:\n" &
  "    discard revNested(@[@[-1]])\n" &
  "  except ValueError:\n" &
  "    invalidNestedNatRejected = true\n" &
  "  doAssert invalidNestedNatRejected\n" &
  "  echo \"ok: accepted generalized reversal runs through " &
    "strict direct codegen and rejects invalid nested Nat\"\n"
writeFile(genDocPath, genDocSource)
let genCompiled = compileFixture(genDocPath, genProducerDir, run = true,
  workingDir = genProducerDir)
check(genCompiled.ok and genCompiled.output.contains(
    "ok: accepted generalized reversal runs through strict direct codegen " &
      "and rejects invalid nested Nat"),
  "producer generalized reversal document compiles and runs through " &
    "strict direct codegen: " & genCompiled.output)
let genUri = "file://" & genDocPath
var genProducer = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
genProducer.documents[genUri] = genDocSource
let genBootResponse = handleMessage(genProducer, %*{"jsonrpc": "2.0",
  "id": 12, "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": genUri}}})
check("result" in genBootResponse and
    genBootResponse["result"]["goals"].len == 0,
  "generalized reversal document has no remaining goals")
let genCommitted = handleMessage(genProducer, %*{"jsonrpc": "2.0",
  "id": 13, "method": "eponym/commit", "params": {
    "textDocument": {"uri": genUri},
    "stateId": genBootResponse["result"]["stateId"].getStr(),
    "nodes": genBootResponse["result"]["nodes"]}})
check("result" in genCommitted,
  "producer commits the checked generalized reversal state")
writeFile(genProducerDir / "producer-receipt.json",
  $genCommitted["result"]["receipt"])
let genBundlePath = genProducerDir / "agent-reversal-generalized-bundle.json"
let (genExported, genExportReport) = exportBundle(genProducerDir,
  genBundlePath, document = "agent_reversal_generalized.nim",
  proofSource = "lib/reverse.ep",
  artifact = "examples/refinement-reversal-v1.2.json",
  policy = "examples/trust-policies/reversal-v1.2-generalize.json",
  sources = @["lib/calc.ep", "lib/eq.ep", "lib/list.ep", "lib/nat.ep"])
check(genExported and genExportReport.contains("\"status\":\"exported\"") and
    genExportReport.contains(
      "\"policySha256\":\"" & GeneralizedReversalPolicyDigest & "\""),
  "producer exporter writes the generalized reversal bundle: " &
    genExportReport)
# The reversal-v1 pin does not authorize the generalized bundle either:
# each profile's authorization is its own caller-pinned policy digest.
let (genWrongPinOk, genWrongPinReport) = acceptBundle(genBundlePath,
  scratch / "consumer-reversal-generalized-wrong-pin", ReversalPolicyDigest)
check(not genWrongPinOk and genWrongPinReport.contains(
    "does not match caller-pinned digest") and
    not dirExists(scratch / "consumer-reversal-generalized-wrong-pin"),
  "consumer rejects the generalized bundle under the reversal-v1 pin: " &
    genWrongPinReport)
let (genAccepted, genReport) = acceptBundle(genBundlePath, genConsumerDir,
  GeneralizedReversalPolicyDigest)
check(genAccepted and genReport.contains("\"status\":\"accepted\"") and
    genReport.contains("\"profile\":\"reversal-v1.2-generalize\"") and
    genReport.contains("\"trustedForAcceptance\":false"),
  "fresh consumer independently accepts the generalized reversal bundle: " &
    genReport)
let genRuntime = compileFixture(
  genConsumerDir / "agent_reversal_generalized.nim",
  genConsumerDir, run = true, workingDir = genConsumerDir)
check(genRuntime.ok and genRuntime.output.contains(
    "ok: accepted generalized reversal runs through strict direct codegen " &
      "and rejects invalid nested Nat"),
  "fresh consumer compiles and runs the accepted generalized reversal " &
    "through strict direct Nim codegen: " & genRuntime.output)
# Same behavior mutant as the reversal-v1 cycle, on this bundle's
# materialized proof source: `revAcc` drops the head.
let genMutantEp = genConsumerDir / "lib" / "reverse.ep"
writeFile(genMutantEp, readFile(genMutantEp).replace(
  "ih (cons A x a)", "ih a"))
let genMutant = compileFixture(
  genConsumerDir / "agent_reversal_generalized.nim",
  genConsumerDir, workingDir = genConsumerDir)
check(not genMutant.ok and
    genMutant.output.contains("eponymBlock elaboration error"),
  "strict direct codegen rejects the generalized reversal mutant: " &
    genMutant.output)

echo "ok: agent-produced fold-fusion result reached a fresh strict consumer and ran in Nim"
