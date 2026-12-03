## Issue #596: profile elaboration of a dumped .ep fixture at runtime.
##
## The fixtures elaborate at compile time via eponymBlock, but the phase
## timers in elab_prof cannot run in the compiler VM (Nim 2.4.0 VM rejects
## the `seq` phase-stack globals: "cannot evaluate at compile time").
## Workaround: dump the block to .ep with blockToEponym (see
## hidden_files/gen_dump.py) and elaborate it here, natively, with
## -d:elabProfile. The dumped source is the exact text the macro parses
## (bindPostulate/runtimeType/compileTimeOnly are macro-consumed and never
## reach the source), and the driver runs the same elaboration
## (elabDeclsDir) as the macro path. Caveat: this measures elaboration
## only — no kernel re-check (the normal macro path does none either),
## no codegen, no VM overhead — so compare SHARES against the macro
## path, not absolute seconds.
##
## Run from the repository root:
##   nim c -r -d:elabProfile --hints:off --path:src --path:src/eponym \
##     --maxCallDepthVM:30000 --maxLoopIterationsVM:1000000000 \
##     tools/profile_596.nim tests/596-profile/q3.ep

import std/[os, monotimes, times]
import elab
import elab_prof

when not ElabProfile:
  {.error: "compile this profiler with -d:elabProfile".}

let path = paramStr(1)
let started = getMonoTime()
var driver = initModuleDriver()
let defs = driver.elabFile(path)
let elapsedNs = (getMonoTime() - started).inNanoseconds
echo "596 driver: ", path, " defs=", defs.len,
  " wall=", elapsedNs.float / 1e9, " s"
echo reportPhases()
