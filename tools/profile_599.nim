## Issue #599: measurement-only reuse/re-evaluation profile.
##
## This uses the same native dumped-fixture path as profile_596.nim.  The
## pointer walk is intentionally observational: it does not hash-cons,
## rewrite, or otherwise alter any elaborated term.

import std/[os, monotimes, times, tables]
import elab
import eponym_init
import elab_prof

when not ElabProfile:
  {.error: "compile this profiler with -d:elabProfile".}

type ShareStats = object
  total: int
  unique: int
  repeated: int
  maxCount: int

proc countTerm(t: Term, seen: var Table[uint, int], s: var ShareStats) =
  if t.isNil: return
  let key = cast[uint](t)
  let prior = seen.getOrDefault(key, 0)
  seen[key] = prior + 1
  inc s.total
  if prior == 0: inc s.unique
  else: inc s.repeated
  if prior + 1 > s.maxCount: s.maxCount = prior + 1
  case t.kind
  of tPi, tSi, tLam:
    countTerm(t.dom, seen, s)
    countTerm(t.scope.bdy, seen, s)
  of tMeta:
    for x in t.metaSpine: countTerm(x, seen, s)
  of tPair:
    countTerm(t.pFst, seen, s)
    countTerm(t.pSnd, seen, s)
    countTerm(t.pScope.bdy, seen, s)
  of tApp: countTerm(t.fn, seen, s); countTerm(t.arg, seen, s)
  of tFst, tSnd, tAbsurd: countTerm(t.sub, seen, s)
  of tLet:
    countTerm(t.letVal, seen, s)
    countTerm(t.letTy, seen, s)
    countTerm(t.letScope.bdy, seen, s)
  of tPrim: countTerm(t.primTy, seen, s)
  else: discard

proc main() =
  let path = paramStr(1)
  reset599()
  let started = getMonoTime()
  var driver = initModuleDriver()
  let defs = driver.elabFile(path)
  let elapsedNs = (getMonoTime() - started).inNanoseconds
  var seen = initTable[uint, int]()
  var sharing = ShareStats()
  for d in defs:
    countTerm(d.tyTm, seen, sharing)
    countTerm(d.tmTm, seen, sharing)
  let sharePct = if sharing.total > 0:
                   100.0 * sharing.repeated.float / sharing.total.float
                 else: 0.0
  echo "599 driver: ", path, " defs=", defs.len,
    " wall=", elapsedNs.float / 1e9, " s"
  echo "subterm identity: total=", sharing.total,
    " distinct=", sharing.unique, " duplicate-occurrences=", sharing.repeated,
    " duplicate-share=", sharePct, "% max-occurrences=", sharing.maxCount
  echo report599Eval()
  echo report599Conv()
  echo reportPhases()

main()
