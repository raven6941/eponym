## In-process protocol coverage: structured failures use the stable taxonomy,
## and an unknown state root follows the needsNodes rehydration path.
import json
import tables
import lsp
import shed_state
import shed_state_dag

proc check(ok: bool, msg: string) =
  if not ok:
    echo "FAIL: ", msg
    quit(1)

proc codeOf(response: JsonNode): string =
  check("error" in response, "failure response carries error")
  check("data" in response["error"], "failure carries structured data")
  check("code" in response["error"]["data"], "data carries code")
  check("message" in response["error"]["data"], "data carries message")
  # Optional fields are omitted, never empty, when unavailable.
  for key in ["location", "expected", "hint"]:
    if key in response["error"]["data"]:
      check(response["error"]["data"][key].getStr().len > 0,
            "optional field " & key & " is non-empty when present")
  response["error"]["data"]["code"].getStr()

var server = LspServer(documents: initTable[string, string](),
  stateNodeCache: initNodeCache(4096))
let uri = "file:///tmp/agent-protocol-missing.nim"

# Unknown state root with no nodes supplied: a success result asking the
# client to supply the missing nodes, not an error.
let unknown = handleMessage(server, %*{"jsonrpc":"2.0","id":1,
  "method":"eponym/applyLemmaShed","params":{"textDocument":{"uri":uri},
  "stateId":"missing","goalId":"missing","lemma":{"file":"lib/list.ep","proc":"appendNilR"}}})
check("result" in unknown and "needsNodes" in unknown["result"],
      "unknown state asks for nodes, got: " & $unknown)
check(unknown["result"]["needsNodes"][0].getStr() == "missing",
      "needsNodes names the requested root")

# A leaf node supplied as the state root cannot restore: unknown-state.
let badLeaf = leaf("not-a-proof-state")
let badRoot = nodeId(badLeaf)
let unrestorable = handleMessage(server, %*{"jsonrpc":"2.0","id":2,
  "method":"eponym/applyLemmaShed","params":{"textDocument":{"uri":uri},
  "stateId": idText(badRoot), "goalId":"missing",
  "lemma":{"file":"lib/list.ep","proc":"appendNilR"},
  "nodes": [nodeToJson(badRoot, badLeaf)]}})
check(codeOf(unrestorable) == "unknown-state",
      "unrestorable state uses unknown-state, got: " & codeOf(unrestorable))
check(unrestorable["error"]["code"].getInt() == -32602, "rpc code stays -32602")

# Missing lemma params: action-arguments.
let noLemma = handleMessage(server, %*{"jsonrpc":"2.0","id":3,
  "method":"eponym/applyLemmaShed","params":{"textDocument":{"uri":uri},
  "stateId":"missing","goalId":"missing"}})
check(codeOf(noLemma) == "action-arguments",
      "missing lemma uses action-arguments, got: " & codeOf(noLemma))

# Optional application arguments have a stable shape and must be term strings.
let malformedLemmaArguments = handleMessage(server, %*{"jsonrpc":"2.0","id":5,
  "method":"eponym/applyLemmaShed","params":{"textDocument":{"uri":uri},
  "stateId":"missing","goalId":"missing",
  "lemma":{"file":"lib/list.ep","proc":"appendNilR",
           "arguments":[42]}}})
check(codeOf(malformedLemmaArguments) == "action-arguments",
      "non-string lemma arguments use action-arguments")

# The state-transition envelope is validated before any proof-state access,
# and malformed input uses the same structured diagnostic as other agent calls.
let badTransitionParams = handleMessage(server, %*{"jsonrpc":"2.0","id":7,
  "method":"eponym/transitionShedState","params":[]})
check(codeOf(badTransitionParams) == "action-arguments",
      "non-object transition params use action-arguments")
let badTransitionUri = handleMessage(server, %*{"jsonrpc":"2.0","id":8,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":42}, "stateId":"missing", "goalId":"missing",
    "action":{"id":"intro", "arguments":{}}}})
check(codeOf(badTransitionUri) == "action-arguments",
      "non-string transition URI uses action-arguments")
let badTransitionState = handleMessage(server, %*{"jsonrpc":"2.0","id":9,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":uri}, "stateId":42, "goalId":"missing",
    "action":{"id":"intro", "arguments":{}}}})
check(codeOf(badTransitionState) == "action-arguments",
      "non-string transition state ID uses action-arguments")
let badTransitionAction = handleMessage(server, %*{"jsonrpc":"2.0","id":10,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "goalId":"missing",
    "action":42}})
check(codeOf(badTransitionAction) == "action-arguments",
      "non-object transition action uses action-arguments")
let badTransitionGoal = handleMessage(server, %*{"jsonrpc":"2.0","id":12,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "goalId":42,
    "action":{"id":"intro", "arguments":{}}}})
check(codeOf(badTransitionGoal) == "action-arguments",
      "non-string transition goal ID uses action-arguments")
let badActionId = handleMessage(server, %*{"jsonrpc":"2.0","id":11,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "goalId":"missing",
    "action":{"id":42, "arguments":{}}}})
check(codeOf(badActionId) == "action-arguments",
      "non-string transition action ID uses action-arguments")
let badActionArguments = handleMessage(server, %*{"jsonrpc":"2.0","id":13,
  "method":"eponym/transitionShedState","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "goalId":"missing",
    "action":{"id":"intro", "arguments":[]}}})
check(codeOf(badActionArguments) == "action-arguments",
      "non-object transition arguments use action-arguments")

# The read-only action-discovery method validates the same routing envelope.
let badQueryParams = handleMessage(server, %*{"jsonrpc":"2.0","id":14,
  "method":"eponym/queryShedStateActions","params":[]})
check(codeOf(badQueryParams) == "action-arguments",
      "non-object query params use action-arguments")
let badQueryUri = handleMessage(server, %*{"jsonrpc":"2.0","id":15,
  "method":"eponym/queryShedStateActions","params":{
    "textDocument":{"uri":42}, "stateId":"missing", "goalId":"missing"}})
check(codeOf(badQueryUri) == "action-arguments",
      "non-string query URI uses action-arguments")
let badQueryState = handleMessage(server, %*{"jsonrpc":"2.0","id":16,
  "method":"eponym/queryShedStateActions","params":{
    "textDocument":{"uri":uri}, "stateId":42, "goalId":"missing"}})
check(codeOf(badQueryState) == "action-arguments",
      "non-string query state ID uses action-arguments")
let badQueryGoal = handleMessage(server, %*{"jsonrpc":"2.0","id":17,
  "method":"eponym/queryShedStateActions","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "goalId":42}})
check(codeOf(badQueryGoal) == "action-arguments",
      "non-string query goal ID uses action-arguments")

# Commit and transcript replay are acceptance boundaries too: reject malformed
# JSON envelopes before attempting document lookup or restoring proof states.
let badCommitParams = handleMessage(server, %*{"jsonrpc":"2.0","id":18,
  "method":"eponym/commit","params":[]})
check(codeOf(badCommitParams) == "action-arguments",
      "non-object commit params use action-arguments")
let missingCommitParams = handleMessage(server, %*{"jsonrpc":"2.0","id":23,
  "method":"eponym/commit"})
check(codeOf(missingCommitParams) == "action-arguments",
      "missing commit params use action-arguments")
let badCommitNodes = handleMessage(server, %*{"jsonrpc":"2.0","id":19,
  "method":"eponym/commit","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "nodes":{}}})
check(codeOf(badCommitNodes) == "action-arguments",
      "non-array commit nodes use action-arguments")
let badReplayParams = handleMessage(server, %*{"jsonrpc":"2.0","id":20,
  "method":"eponym/replayShedTransitions","params":[]})
check(codeOf(badReplayParams) == "action-arguments",
      "non-object replay params use action-arguments")
let missingReplayParams = handleMessage(server, %*{"jsonrpc":"2.0","id":24,
  "method":"eponym/replayShedTransitions"})
check(codeOf(missingReplayParams) == "action-arguments",
      "missing replay params use action-arguments")
let badReplaySteps = handleMessage(server, %*{"jsonrpc":"2.0","id":21,
  "method":"eponym/replayShedTransitions","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "steps":{}}})
check(codeOf(badReplaySteps) == "action-arguments",
      "non-array replay steps use action-arguments")
let badReplayNodes = handleMessage(server, %*{"jsonrpc":"2.0","id":22,
  "method":"eponym/replayShedTransitions","params":{
    "textDocument":{"uri":uri}, "stateId":"missing", "steps":[],
    "nodes":{}}})
check(codeOf(badReplayNodes) == "action-arguments",
      "non-array replay nodes use action-arguments")
check(not server.stateNodeCache.contains(NodeId("missing")),
      "malformed state-addressed envelopes do not touch the proof-state cache")

# Unknown method keeps its existing contract.
let noMethod = handleMessage(server, %*{"jsonrpc":"2.0","id":6,
  "method":"eponym/noSuchMethod","params":{}})
check(noMethod["error"]["code"].getInt() == -32601, "unknown method stays -32601")

echo "ok: agent protocol structured rejection"
