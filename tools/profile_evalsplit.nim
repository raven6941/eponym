## Eval-split spike: substEnv vs evalWhnf share of epEval.
##
## Same native dumped-fixture method as #596/#599: the fixtures elaborate
## at compile time via eponymBlock, but the phase timers cannot run in the
## compiler VM, so dump the block to .ep and elaborate it here natively
## with -d:elabProfile. Elaboration only — no codegen, no VM overhead —
## so compare SHARES, not absolute seconds. Each fixture is run twice;
## quote the share spread, not single samples.
##
## Run from the repository root:
##   nim c -r -d:elabProfile --hints:off --path:src --path:src/eponym \
##     --maxCallDepthVM:30000 --maxLoopIterationsVM:1000000000 \
##     tools/profile_evalsplit.nim tests/596-profile/q3.ep

import std/[os, monotimes, times, hashes]
import elab
import elab_prof
import eponym_init

when not ElabProfile:
  {.error: "compile this profiler with -d:elabProfile".}

let path = paramStr(1)
let started = getMonoTime()
var driver = initModuleDriver()
let defs = driver.elabFile(path)
let elapsedNs = (getMonoTime() - started).inNanoseconds
echo "evalsplit driver: ", path, " defs=", defs.len,
  " wall=", elapsedNs.float / 1e9, " s"
echo reportPhases()
echo report599Eval()
echo reportSubst()
# Output hash (as in #601): structural hash of every returned def's type
# and body. The wall timer already stopped, so hashing cannot pollute
# the phase shares. The short-circuit A/B must reproduce this hash.
var h: Hash = 0
for d in defs:
  h = h !& hash(d.name) !& hashTerm(d.tyTm) !& hashTerm(d.tmTm)
echo "output hash: ", h
