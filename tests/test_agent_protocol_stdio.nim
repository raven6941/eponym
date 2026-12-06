## Issue #585: a real stdio client defines a checked lemma, then uses it in a
## Nim-embedded proof goal and commits the adopted result.
##
## Run: nim c -r --hints:off --path:src --path:src/eponym \
##   tests/test_agent_protocol_stdio.nim
import json
import os
import osproc
import streams
import strutils
import lsp

const RepoRoot = parentDir(parentDir(currentSourcePath()))

proc check(cond: bool, message: string) =
  if not cond:
    echo "FAIL: ", message
    quit(1)
  echo "ok: ", message

proc request(input, output: Stream, id: int, methodName: string,
             params: JsonNode): JsonNode =
  writeMessage(input, %*{"jsonrpc": "2.0", "id": id,
    "method": methodName, "params": params})
  result = readMessage(output)
  if result.isNil or result.getOrDefault("id").getInt(-1) != id:
    raise newException(IOError,
      "stdio server returned the wrong response for " & methodName & ": " & $result)

proc compileFixture(nimFile, outputFile, scratch: string): tuple[ok: bool, output: string] =
  let nim = findExe("nim")
  if nim.len == 0: return (false, "nim not on PATH")
  let cmd = quoteShell(nim) & " c --hints:off -d:eponymRuntimeBridgeTests" &
    " --nimcache:" & quoteShell(scratch / "nimcache") &
    " --path:" & quoteShell(RepoRoot / "src") &
    " --path:" & quoteShell(RepoRoot / "src" / "eponym") &
    " -o:" & quoteShell(outputFile) & " " & quoteShell(nimFile)
  let (output, code) = execCmdEx(cmd)
  (code == 0, output & "\n[nim exit code: " & $code & "]")

let nim = findExe("nim")
if nim.len == 0:
  echo "SKIP: nim not on PATH (agent protocol stdio test)"
  quit(0)

let scratch = getTempDir() / "eponym_agent_protocol_stdio"
if dirExists(scratch): removeDir(scratch)
createDir(scratch)
let serverPath = scratch / "lsp"
let serverBuild = quoteShell(nim) & " c --hints:off --path:" &
  quoteShell(RepoRoot / "src") & " --path:" &
  quoteShell(RepoRoot / "src" / "eponym") &
  " --nimcache:" & quoteShell(scratch / "nimcache-server") &
  " -o:" & quoteShell(serverPath) & " " &
  quoteShell(RepoRoot / "src" / "eponym" / "lsp.nim")
let (serverBuildOutput, serverBuildCode) = execCmdEx(serverBuild)
check(serverBuildCode == 0, "build stdio LSP server: " & serverBuildOutput)

# A fresh client starts with a small imported module. The server proposes a
# lemma and checks it; the client adopts the returned text before the Nim
# proof document imports it.
let natFile = scratch / "nat.ep"
copyFile(RepoRoot / "lib" / "nat.ep", natFile)
let helperFile = scratch / "agent.ep"
writeFile(helperFile, "import \"nat.ep\"\n")
let nimFile = scratch / "agent_demo.nim"
let source = "import eponym_mac\n\n" &
  "eponymRuntimeBridgeTestBlock:\n" &
  "  import \"agent.ep\"\n" &
  "  proc demoTarget(): Nat = ![lemmaGoal]\n"
writeFile(nimFile, source)
let compiled = compileFixture(nimFile, scratch / "fixture", scratch / "nimcache-initial")
check(compiled.ok, "open proof document compiles with a checked hole: " & compiled.output)

var child = startProcess(serverPath, options = {poUsePath})
let input = child.inputStream
let output = child.outputStream

let initialized = request(input, output, 1, "initialize", %*{"capabilities": {}})
check("result" in initialized, "stdio initialize succeeds")

let defined = request(input, output, 2, "eponym/define", %*{
  "file": helperFile, "name": "zeroLemma", "type": "Nat",
  "term": "zero", "kind": "lemma"})
check("result" in defined and defined["result"]["checked"].getBool(),
  "define returns a checked lemma proposal")
let proposedHelper = defined["result"]["documentText"].getStr()
check(proposedHelper.contains("proc zeroLemma"),
  "defined lemma is present in returned text")
check(not readFile(helperFile).contains("zeroLemma"),
  "define leaves file writes to the client")
writeFile(helperFile, proposedHelper)

let uri = "file://" & nimFile
writeMessage(input, %*{"jsonrpc": "2.0", "method": "textDocument/didOpen",
  "params": {"textDocument": {"uri": uri, "languageId": "nim",
    "version": 1, "text": source}}})
discard readMessage(output) # publishDiagnostics notification

let boot = request(input, output, 3, "eponym/createShedState",
  %*{"textDocument": {"uri": uri}})
check("result" in boot, "createShedState discovers the open goal")
let bootResult = boot["result"]
let root = bootResult["stateId"].getStr()
var goalId = ""
for goal in bootResult["goals"]:
  if goal["name"].getStr() == "lemmaGoal": goalId = goal["goalId"].getStr()
check(goalId.len > 0, "proof state names lemmaGoal")

let applied = request(input, output, 4, "eponym/applyLemmaShed", %*{
  "textDocument": {"uri": uri}, "stateId": root, "goalId": goalId,
  "lemma": {"file": helperFile, "proc": "zeroLemma"},
  "nodes": bootResult["nodes"]})
check("result" in applied, "applyLemmaShed uses the newly defined lemma")
let successor = applied["result"]
let successorRoot = successor["successorStateId"].getStr()
let adoptedText = successor["documentText"].getStr()
check(successor["validation"]["accepted"].getBool(),
  "proof transition validates")
writeFile(nimFile, adoptedText)
let recompiled = compileFixture(nimFile, scratch / "fixture-adopted",
  scratch / "nimcache-adopted")
check(recompiled.ok, "client-adopted proof document recompiles: " & recompiled.output)

writeMessage(input, %*{"jsonrpc": "2.0", "method": "textDocument/didChange",
  "params": {"textDocument": {"uri": uri, "version": 2},
    "contentChanges": [{"text": adoptedText}]}})
discard readMessage(output) # publishDiagnostics notification

let committed = request(input, output, 5, "eponym/commit", %*{
  "textDocument": {"uri": uri}, "stateId": successorRoot,
  "nodes": successor["nodes"]})
check("result" in committed and committed["result"]["committed"].getBool(),
  "server commits the client-adopted checked state")
check(committed["result"]["documentText"].getStr() == adoptedText,
  "commit acknowledges the adopted source exactly")

writeMessage(input, %*{"jsonrpc": "2.0", "method": "exit"})
check(child.waitForExit(5000) == 0, "stdio server exits cleanly")
close(child)
echo "ok: stdio agent flow (define, prove, adopt, commit)"
