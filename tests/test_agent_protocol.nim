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

# Unknown method keeps its existing contract.
let noMethod = handleMessage(server, %*{"jsonrpc":"2.0","id":6,
  "method":"eponym/noSuchMethod","params":{}})
check(noMethod["error"]["code"].getInt() == -32601, "unknown method stays -32601")

echo "ok: agent protocol structured rejection"
