## Agent demo (issue #585): an agent alternates inspection and proof
## construction through the headless protocol, with no graphical UI.
##
##   createShedState -> queryShedStateActions -> applyLemmaShed -> adopt -> commit
##
## The fixture proves a Nat goal by applying a lemma proc already checked
## in the same block. A rejected application is a proposal failure: it
## changes no source, sidecar, accepted state, or DAG root, and the parent
## state stays actionable afterwards. Adopting the successor text and
## recompiling closes the shed.
##
## Run: nim c -r --hints:off --path:src --path:src/eponym \
##   tests/test_agent_protocol_demo.nim
import json
import os
import osproc
import strutils
import tables
import lsp
import shed_state_dag
import sha256

const RepoRoot = parentDir(parentDir(currentSourcePath()))

proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    echo "FAIL: ", label
    quit(1)

proc payloadFields(payload: string): seq[string] =
  var offset = 0
  while offset < payload.len:
    var size = 0'u64
    for _ in 0 ..< 8:
      size = (size shl 8) or uint64(ord(payload[offset]))
      inc offset
    let count = int(size)
    result.add(payload[offset ..< offset + count])
    offset += count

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

let scratch = getTempDir() / "eponym_agent_protocol_demo"
removeDir(scratch)
createDir(scratch)
let nimFile = scratch / "demo_agent.nim"
let source = "import eponym_mac\n\neponymRuntimeBridgeTestBlock:\n" &
  "  import \"" & RepoRoot / "lib/nat.ep" & "\"\n\n" &
  "  proc zeroLemma(): Nat = 0\n" &
  "  proc demoTarget(): Nat = ![lemmaGoal]\n"
writeFile(nimFile, source)
let uri = "file://" & nimFile

let compiled = compileFixture(nimFile, scratch)
check(compiled.ok, "demo fixture compiles and writes a sidecar: " & compiled.output)

var server = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
server.documents[uri] = source

# Inspect: bootstrap the state-addressed proof state for the document.
let bootResponse = handleMessage(server, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/createShedState",
  "params": {"textDocument": {"uri": uri}}})
check("result" in bootResponse, "createShedState succeeds")
let boot = bootResponse["result"]
let root = boot["stateId"].getStr()
check(root.len > 0, "createShedState returns a content-addressed stateId")
var goalId = ""
for goal in boot["goals"]:
  if goal["name"].getStr() == "lemmaGoal": goalId = goal["goalId"].getStr()
check(goalId.len > 0, "createShedState exposes the lemmaGoal goal")
check(boot["goals"][0]["goal"].getStr() == "Nat", "goal is Nat")

# Discover: the refine affordance is available for the goal.
let queried = handleMessage(server, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/queryShedStateActions",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
             "goalId": goalId, "nodes": boot["nodes"]}})
check("result" in queried, "queryShedStateActions succeeds")
var refineAvailable = false
for action in queried["result"]["actions"]:
  if action["id"].getStr() == "refine": refineAvailable = true
check(refineAvailable, "refine is an affordance of the lemma goal")
check(not queried["result"]["committed"].getBool(),
      "new proof-state roots are proposals until explicitly committed")

let prematureCommit = handleMessage(server, %*{"jsonrpc": "2.0", "id": 20,
  "method": "eponym/commit",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
              "nodes": boot["nodes"]}})
check("error" in prematureCommit and
      prematureCommit["error"]["data"]["code"].getStr() == "commit-open-goals",
  "commit refuses a proof state with unresolved goals")
check(server.committedShedStates.len == 0,
      "rejected open-goal commit does not establish an accepted root")

# Act: apply the named lemma proc as the goal's term.
let applied = handleMessage(server, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/applyLemmaShed",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
             "goalId": goalId,
             "lemma": {"file": nimFile, "proc": "zeroLemma"},
             "nodes": boot["nodes"]}})
check("result" in applied, "applyLemmaShed succeeds")
let successor = applied["result"]
let successorRoot = successor["successorStateId"].getStr()
check(successorRoot.len > 0 and successorRoot != root,
      "applying the lemma yields a distinct successor root")
check(successor["documentText"].getStr().find("zeroLemma") >= 0,
      "successor document text applies the lemma")
check(successor["validation"]["accepted"].getBool(),
      "successor validates as accepted")
let transitionId = NodeId(successor["transitionId"].getStr())
check(server.stateNodeCache.contains(transitionId),
      "lemma transition is retained in the DAG")
let transitionNode = server.stateNodeCache.get(transitionId)
let transitionFields = payloadFields(transitionNode.payload)
check(transitionFields.len == 4 and transitionFields[0] == "refine",
      "lemma citation belongs to the refine transition")
check(transitionFields[2].contains(nimFile) and
      transitionFields[2].contains("zeroLemma") and
      transitionFields[2].contains("lemma"),
      "transition records the caller-supplied file and proc citation")
var goalStillOpen = false
for goal in successor["goals"]:
  if goal["goalId"].getStr() == goalId: goalStillOpen = true
check(not goalStillOpen, "the lemma goal leaves the successor open-goal set")

# Reject: an unknown lemma is a proposal failure, not a state change.
let rejected = handleMessage(server, %*{"jsonrpc": "2.0", "id": 4,
  "method": "eponym/applyLemmaShed",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
             "goalId": goalId,
             "lemma": {"file": nimFile, "proc": "noSuchLemma"},
             "nodes": boot["nodes"]}})
check("error" in rejected, "unknown lemma is rejected")
check(rejected["error"]["data"]["code"].getStr() == "elab-failed",
      "unknown lemma uses elab-failed, got: " & $rejected)
let parentStillOpen = handleMessage(server, %*{"jsonrpc": "2.0", "id": 5,
  "method": "eponym/queryShedStateActions",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
             "goalId": goalId, "nodes": boot["nodes"]}})
check("result" in parentStillOpen and
      parentStillOpen["result"]["goalId"].getStr() == goalId,
      "rejection leaves the parent state actionable")

# Adopt: the successor text recompiles with the shed closed. A fully
# refined source writes no sidecar at all; a sidecar with no yellow shed
# is the same closed state.
let notAdopted = handleMessage(server, %*{"jsonrpc": "2.0", "id": 21,
  "method": "eponym/commit",
  "params": {"textDocument": {"uri": uri}, "stateId": successorRoot,
              "nodes": successor["nodes"]}})
check("error" in notAdopted and
      notAdopted["error"]["data"]["code"].getStr() == "commit-not-adopted",
  "commit requires the client to adopt the successor document first")
check(server.committedShedStates.len == 0,
      "rejected non-adopted commit leaves the accepted-root record unchanged")

server.documents[uri] = successor["documentText"].getStr()
writeFile(nimFile, successor["documentText"].getStr())
let adopted = compileFixture(nimFile, scratch)
check(adopted.ok, "adopted successor text recompiles: " & adopted.output)
let sidecarFile = nimFile & ".sheds.json"
check(not fileExists(sidecarFile) or
      not ("\"status\": \"yellow\"" in readFile(sidecarFile)),
      "adopted source no longer emits an open shed")

let noLongerOpen = handleMessage(server, %*{"jsonrpc": "2.0", "id": 22,
  "method": "eponym/queryShedStateActions",
  "params": {"textDocument": {"uri": uri}, "stateId": successorRoot,
              "goalId": goalId, "nodes": successor["nodes"]}})
check("error" in noLongerOpen and
      noLongerOpen["error"]["data"]["code"].getStr() == "unknown-goal",
  "closed successor remains a valid state rather than a stale environment")

let committed = handleMessage(server, %*{"jsonrpc": "2.0", "id": 23,
  "method": "eponym/commit",
  "params": {"textDocument": {"uri": uri}, "stateId": successorRoot,
              "nodes": successor["nodes"]}})
check("result" in committed and committed["result"]["committed"].getBool(),
  "fully checked, adopted successor can be committed")
check(committed["result"]["documentText"].getStr() == successor["documentText"].getStr(),
  "commit acknowledges the exact adopted source text without writing it")
let receipt = committed["result"]["receipt"]
check(receipt["schema"].getStr() == "eponym.checked-state-receipt/v1" and
      receipt["stateId"].getStr() == successorRoot,
  "commit receipt identifies the committed root")
check(receipt["assurance"].getStr() == "server-checked-state-only" and
      not receipt["strictArtifactVerified"].getBool(),
  "commit receipt does not claim independent artifact verification")
var documentDigestMatches = false
var generatedSourceDigests = 0
for source in receipt["sourceDigests"]:
  if source["role"].getStr() == "document":
    documentDigestMatches = source["uri"].getStr() == uri and
      source["sha256"].getStr() == sha256Hex(successor["documentText"].getStr())
  elif source["role"].getStr() == "generated-eponym-source":
    inc generatedSourceDigests
    check(source["sha256"].getStr().len == 64,
      "generated source receipt uses SHA-256")
check(documentDigestMatches,
  "commit receipt hashes the exact adopted document")
check(generatedSourceDigests > 0,
  "commit receipt includes checked generated Eponym sources")
check(server.committedShedStates.len == 1 and
      server.committedShedStates[0].stateId == successorRoot,
  "server records the accepted root for this document")

let rejectedOldRoot = handleMessage(server, %*{"jsonrpc": "2.0", "id": 24,
  "method": "eponym/commit",
  "params": {"textDocument": {"uri": uri}, "stateId": root,
              "nodes": boot["nodes"]}})
check("error" in rejectedOldRoot and
      rejectedOldRoot["error"]["data"]["code"].getStr() == "commit-not-adopted",
  "a rejected branch cannot replace the accepted root")
check(server.committedShedStates.len == 1 and
      server.committedShedStates[0].stateId == successorRoot,
  "failed commit preserves the previously accepted root")

echo "ok: agent protocol demo (inspect, discover, apply, adopt, commit)"
