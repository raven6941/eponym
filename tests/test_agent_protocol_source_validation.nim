## #585: define and artifact replay reject malformed JSON before dispatch.
import json
import lsp

proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    echo "FAIL: ", label
    quit(1)

var server = LspServer()

proc rejected(server: var LspServer, id: int, methodName: string,
    params: JsonNode): JsonNode =
  handleMessage(server, %*{"jsonrpc": "2.0", "id": id,
    "method": methodName, "params": params})

proc hasArgumentError(response: JsonNode): bool =
  "error" in response and response["error"]["code"].getInt() == -32602 and
    "data" in response["error"] and
    response["error"]["data"].getOrDefault("code").getStr() == "action-arguments"

let validDefine = %*{"file": "/not-read/untrusted.ep", "name": "helper",
  "type": "Nat", "term": "zero", "kind": "lemma"}
check(hasArgumentError(rejected(server, 1, "eponym/define", newJNull())),
  "define rejects null params with structured diagnostics")
check(hasArgumentError(rejected(server, 2, "eponym/define", newJArray())),
  "define rejects non-object params")
for key in ["file", "name", "type", "kind"]:
  var params = parseJson($validDefine)
  params[key] = %true
  check(hasArgumentError(rejected(server, 3, "eponym/define", params)),
    "define rejects non-string " & key)
var badTerm = parseJson($validDefine)
badTerm["term"] = %1
check(hasArgumentError(rejected(server, 4, "eponym/define", badTerm)),
  "define rejects a non-string optional term")
var badKind = parseJson($validDefine)
badKind["kind"] = %"proof"
check(hasArgumentError(rejected(server, 5, "eponym/define", badKind)),
  "define rejects unsupported kinds as action arguments")
let missingParams = handleMessage(server, %*{"jsonrpc": "2.0", "id": 6,
  "method": "eponym/define"})
check(hasArgumentError(missingParams),
  "define rejects a missing params envelope without raising")

check(hasArgumentError(rejected(server, 7, "eponym/replay", newJNull())),
  "replay rejects null params with structured diagnostics")
check(hasArgumentError(rejected(server, 8, "eponym/replay", newJArray())),
  "replay rejects non-object params")
check(hasArgumentError(rejected(server, 9, "eponym/replay", %*{})),
  "replay requires an artifact")
check(hasArgumentError(rejected(server, 10, "eponym/replay",
    %*{"artifact": "not-an-object"})),
  "replay rejects non-object artifacts before inspecting them")
check(hasArgumentError(rejected(server, 11, "eponym/replay",
    %*{"artifact": {}, "baseDir": false})),
  "replay rejects a non-string baseDir")
let missingReplayParams = handleMessage(server, %*{"jsonrpc": "2.0", "id": 12,
  "method": "eponym/replay"})
check(hasArgumentError(missingReplayParams),
  "replay rejects a missing params envelope without raising")

echo "test_agent_protocol_source_validation: passed"
