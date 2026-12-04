## Issue #585 round 3: in-memory definition proposals and replay checking.
import json
import os
import strutils
import lsp

proc check(cond: bool, message: string) =
  if not cond:
    echo "FAIL: ", message
    quit(1)
  echo "ok: ", message

let scratch = getTempDir() / "eponym_agent_protocol_round3"
removeDir(scratch)
createDir(scratch)
let natSource = parentDir(parentDir(currentSourcePath())) / "lib" / "nat.ep"
copyFile(natSource, scratch / "nat.ep")
let file = scratch / "agent.ep"
writeFile(file, "import \"nat.ep\"\nproc seed : Nat = zero\n")
var server = LspServer()

let defined = handleMessage(server, %*{"jsonrpc": "2.0", "id": 1,
  "method": "eponym/define", "params": {"file": file, "name": "newZero",
  "type": "Nat", "term": "zero", "kind": "lemma"}})
check("result" in defined, "define accepts a checked lemma proposal: " & $defined)
check(defined["result"]["checked"].getBool(), "define reports checked=true")
check(defined["result"]["documentText"].getStr().contains("proc newZero"),
  "define returns proposed text without saving")
check(not readFile(file).contains("newZero"), "define leaves the source file unchanged")

let artifact = %*{"schema": "eponym.refinement/v1", "spec": {"file": "nat.ep"},
  "nodes": [{"id": "root", "kind": "spec"}],
  "projection": {"file": "nat.ep"}}
let replayed = handleMessage(server, %*{"jsonrpc": "2.0", "id": 2,
  "method": "eponym/replay", "params": {"artifact": artifact,
  "baseDir": scratch}})
check("result" in replayed, "replay re-elaborates cited files: " & $replayed)
check(replayed["result"]["files"].len == 1,
  "replay checks each distinct cited file once")

let missing = handleMessage(server, %*{"jsonrpc": "2.0", "id": 3,
  "method": "eponym/define", "params": {"file": file, "name": "bad",
  "type": "Nat", "term": "notDeclared", "kind": "proc"}})
check("error" in missing, "define rejects an ill-typed proposal")
check(not readFile(file).contains("bad"), "rejected define leaves source unchanged")
