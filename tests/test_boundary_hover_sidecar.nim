## Issue #579: the macro's actual runtime mappings reach Nim definition hovers.
import json
import os
import strutils
import tables
import eponym_mac
import lsp
import sheds

proc unsafeHost(x: int): int = x

eponymBlock:
  postulate(Int, Univ)
  postulate(unsafe, Pi(x: Int, Int))
  runtimeType(Int, int)
  bindPostulate(unsafe, unsafeHost, Int, Int)
  proc identity (x : Int) : Int = unsafe x

var failures = 0
proc check(cond: bool, label: string) =
  if cond: echo "ok: ", label
  else:
    inc failures
    echo "FAIL: ", label

let nimFile = absolutePath(currentSourcePath())
let src = readFile(nimFile)
let sidecar = sidecarPath(nimFile)
let reports = readDefinitionHoverSidecar(sidecar)
check(reports.len == 1, "macro sidecar records one checked definition")
if reports.len == 1:
  check(reports[0].name == "identity", "sidecar names the checked definition")
  check(reports[0].report.contains("proc identity(x: int): int"),
    "sidecar uses the eponymBlock's actual Nim representation")
  check(reports[0].report.contains("runtimeType(Int, int)"),
    "sidecar includes the mapping trust statement")
  check(reports[0].report.contains("bindPostulate(unsafe, unsafeHost)"),
    "sidecar includes the reachable host postulate binding")

var server = LspServer(documents: initTable[string, string]())
let uri = "file://" & nimFile
discard server.handleMessage(%*{
  "jsonrpc": "2.0", "method": "textDocument/didOpen",
  "params": {"textDocument": {"uri": uri, "text": src}}})
var identityLine = -1
let sourceLines = src.splitLines()
for i in 0 ..< sourceLines.len:
  let line = sourceLines[i]
  if line.contains("proc identity"):
    identityLine = i
    break
check(identityLine >= 0, "fixture source contains its checked definition")
if identityLine >= 0:
  let response = server.handleMessage(%*{
    "jsonrpc": "2.0", "id": 1, "method": "textDocument/hover",
    "params": {"textDocument": {"uri": uri},
               "position": {"line": identityLine, "character": 8}}})
  let markdown = response["result"]["contents"]["value"].getStr()
  check(markdown.contains("proc identity(x: int): int"),
    "Nim hover returns the macro-derived generated signature")
  check(markdown.contains("runtimeType(Int, int)"),
    "Nim hover returns the trust boundary")
  check(markdown.contains("bindPostulate(unsafe, unsafeHost)"),
    "Nim hover returns the reachable postulate binding")
  let outside = server.handleMessage(%*{
    "jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
    "params": {"textDocument": {"uri": uri},
               "position": {"line": identityLine, "character": 2}}})
  check(outside["result"].kind == JNull,
    "Nim hover is limited to the checked declaration name")

let changed = src.replace("proc identity", "proc identity2")
discard server.handleMessage(%*{
  "jsonrpc": "2.0", "method": "textDocument/didChange",
  "params": {"textDocument": {"uri": uri},
    "contentChanges": [%*{"text": changed}]}})
let stale = server.handleMessage(%*{
  "jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
  "params": {"textDocument": {"uri": uri},
             "position": {"line": 0, "character": 8}}})
check(stale["result"].kind == JNull,
  "Nim hover suppresses a sidecar report for changed buffer text")

if failures > 0: quit(1)
echo "all boundary hover sidecar tests passed"
