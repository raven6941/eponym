## Headless JSON-RPC session driver.
## Usage: eponym_agent --server PATH session-file.json
import json
import os
import osproc
import streams
import strutils
import lsp

proc usage() =
  stderr.writeLine("usage: eponym_agent --server <compiled-lsp> <session-file.json>")
  quit(2)

proc main() =
  if paramCount() != 3 or paramStr(1) != "--server": usage()
  let serverPath = paramStr(2)
  let sessionPath = paramStr(3)
  if not fileExists(serverPath):
    stderr.writeLine("eponym_agent: server binary not found: " & serverPath)
    quit(1)
  if not fileExists(sessionPath):
    stderr.writeLine("eponym_agent: session file not found: " & sessionPath)
    quit(1)

  let session = parseJson(readFile(sessionPath))
  if session.kind != JArray:
    stderr.writeLine("eponym_agent: session must be a JSON array")
    quit(1)

  var child: Process
  try:
    child = startProcess(serverPath, options = {poUsePath})
  except OSError as e:
    stderr.writeLine("eponym_agent: cannot start server: " & e.msg)
    quit(1)
  defer:
    if child != nil: close(child)

  let input = child.inputStream
  let output = child.outputStream
  for request in session:
    writeMessage(input, request)
    # Notifications carry no "id" and get no response; waiting for one
    # would block until the server closes. Only requests await a reply.
    if "id" notin request: continue
    let response = readMessage(output)
    if response.isNil:
      stderr.writeLine("eponym_agent: server closed before responding")
      quit(1)
    echo $response

main()
