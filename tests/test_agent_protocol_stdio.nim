## Real-stdio smoke: both the driver and server are separately compiled
## processes. The stateful agent session (inspect, discover, apply, adopt)
## is demonstrated in tests/test_agent_protocol_demo.nim.
import os
import osproc
import strutils

let root = parentDir(parentDir(currentSourcePath()))
let nim = findExe("nim")
if nim.len == 0:
  echo "SKIP: nim not on PATH (stdio protocol test)"
  quit(0)
let scratch = getTempDir() / "eponym_agent_protocol_stdio"
createDir(scratch)
let cacheRoot = getEnv("EPONYM_NIMCACHE")
let lspCache = if cacheRoot.len > 0: " --nimcache:" & quoteShell(cacheRoot / "agent-lsp") else: ""
let driverCache = if cacheRoot.len > 0: " --nimcache:" & quoteShell(cacheRoot / "agent-driver") else: ""
let server = scratch / "lsp"
let cmd = quoteShell(nim) & " c --hints:off" & lspCache & " --path:" & quoteShell(root / "src") &
  " --path:" & quoteShell(root / "src" / "eponym") & " -o:" & quoteShell(server) &
  " " & quoteShell(root / "src" / "eponym" / "lsp.nim")
let (buildOutput, buildCode) = execCmdEx(cmd)
if buildCode != 0:
  echo buildOutput
  quit(1)
let driver = scratch / "eponym_agent"
let driverCmd = quoteShell(nim) & " c --hints:off" & driverCache & " --path:" & quoteShell(root / "src") &
  " --path:" & quoteShell(root / "src" / "eponym") & " -o:" & quoteShell(driver) &
  " " & quoteShell(root / "tools" / "eponym_agent.nim")
let (driverBuild, driverCode) = execCmdEx(driverCmd)
if driverCode != 0:
  echo driverBuild
  quit(1)
let session = scratch / "session.json"
writeFile(session, "[{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}},{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":{}}]")
let (output, code) = execCmdEx(quoteShell(driver) & " --server " & quoteShell(server) & " " & quoteShell(session))
if code != 0:
  echo output
  quit(1)
if output.find("\"id\":1") < 0 or output.find("\"id\":2") < 0:
  echo output
  quit(1)
echo "ok: real stdio driver/server session"
