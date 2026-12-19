## Issue #55: lightweight cumulative per-phase elaboration timers.
##
## Phases: parse, checkTm, inferTm, unifyElab, zonk, convElab, plus
## `other` (driver-level work: elabDecl clause machinery, checkUsage,
## motive building — everything not charged to a nested phase).
##
## Zero overhead when disabled: everything is gated on the
## `-d:elabProfile` compile flag via `when ElabProfile`, so
## `profilePhase` compiles to exactly `body` in a normal build
## (verified: no timer code in the disabled build).
##
## Timing is *exclusive*: a stack tracks nested phases, and time spent
## in a child phase is subtracted from the enclosing phase. Recursive
## entries (checkTm calling checkTm, zonk calling zonk) are handled
## the same way — inner time is charged to the inner frame.

type ElabPhase* = enum
  epParse   ## parse_surf.parseProgram
  epCheck   ## elab.checkTm
  epInfer   ## elab.inferTm
  epUnify   ## elab.unifyElab
  epZonk    ## unify.zonk
  epConv    ## elab.convElab (handler-raised conversion)
  epClause  ## elab.elabClausesDecl (clause-matrix compilation, motives)
  epData    ## elab.elabDataDecl (data desugaring, eliminator generation)
  epUsage   ## usage_check.checkUsage (linear/erased usage verification)
  epKernel  ## eponym_init.check (Andromeda-style core re-check of each def)
  epEval    ## eponym_init.eval (kernel evaluation)
  epOther   ## driver-level remainder minus nested phases

type ElabProfileDetail* = enum
  epdArithNormalize ## proof-carrying Nat normalization in normEvArith
  epdArithBuild     ## evidence-chain construction, excluding normalization
  epdEvidenceCheck  ## bare-core check of handler-provided evidence

const ElabProfile* {.booldefine.} = false
  ## Compile with `-d:elabProfile` to enable.
const ProfileArithEvidenceCacheCandidates* {.booldefine.} = true
  ## With profiling enabled, count repeated goal/proof shapes without reusing
  ## any cached result. Disable with `-d:profileArithEvidenceCacheCandidates=false`.
const ProfileNatArithTrustedPath* {.booldefine.} = false
  ## Profile the legacy trusted natConv path instead of evidence generation.
  ## Only affects `-d:elabProfile` builds; never changes normal builds.

{.push warning[UnusedImport]: off.}
import std/monotimes  # MonoTime, getMonoTime
import std/times      # inNanoseconds on Duration
import std/strformat  # &"" in reportPhases
import std/strutils   # join in reportPhases
import std/tables
{.pop.}

when ElabProfile:
  type PhaseFrame = object
    phase: ElabPhase
    t0: MonoTime
    childNanos: int64

  type DetailFrame = object
    detail: ElabProfileDetail
    t0: MonoTime
    childNanos: int64

  var phaseNanos: array[ElabPhase, int64]
  var phaseStack: seq[PhaseFrame]
  var detailNanos: array[ElabProfileDetail, int64]
  var detailStack: seq[DetailFrame]

  # Issue #599: measurement-only counters.  These tables are deliberately
  # keyed by the Term object's address; they do not participate in any
  # elaboration decision or cache a result.
  var evalSeen: Table[uint, int]
  var evalCalls*: int
  var evalRepeats*: int
  var evalNanos*: int64
  var evalRepeatNanos*: int64
  var convEvalDepth: int
  var convDefinedUnfolds*: int
  var convHeadMismatchUnfolds*: int
  var convAscribedUnfolds*: int

  type EvalToken = object
    started: MonoTime
    repeated: bool

  proc termIdentity(t: pointer): uint = cast[uint](t)

  var evalByParent*: array[ElabPhase, int]
  var kernCheck*, kernInfer*, kernSynth*, kernSubsumes*, kernSubsumesFail*, univLvlCalls*: int
  proc profileEvalEnter*(t: pointer): EvalToken =
    for i in countdown(phaseStack.high, 0):
      if phaseStack[i].phase != epEval:
        inc evalByParent[phaseStack[i].phase]
        break
    let key = termIdentity(t)
    let prior = evalSeen.getOrDefault(key, 0)
    evalSeen[key] = prior + 1
    inc evalCalls
    if prior > 0: inc evalRepeats
    EvalToken(started: getMonoTime(), repeated: prior > 0)

  proc profileEvalLeave*(t: pointer, token: EvalToken) =
    discard t
    let elapsed = (getMonoTime() - token.started).inNanoseconds
    evalNanos += elapsed
    if token.repeated:
      evalRepeatNanos += elapsed

  proc profileConvEnter*() = inc convEvalDepth
  proc profileConvLeave*() = dec convEvalDepth
  proc profileDefinedUnfold*(ascribed: bool) =
    if convEvalDepth > 0:
      inc convDefinedUnfolds
      if ascribed: inc convAscribedUnfolds

  # Eval-split spike: time in substEnv (the glued-syntax walk) versus the
  # whnf recursion. substEnv is directly recursive, so only outermost
  # entries read the clock; nested calls only bump the depth and node count.
  # All substEnv call sites are inside eval/evalScope (epEval phase), so
  # epEval minus substNanos is the whnf recursion plus eval overhead.
  var substNanos*: int64
  var substCalls*: int
  var substEmptyCalls*: int
  var substNodes*: int
  var substDepth: int

  proc profileSubstEnter*(emptyEnv: bool): MonoTime =
    inc substNodes
    inc substDepth
    if substDepth == 1:
      inc substCalls
      if emptyEnv: inc substEmptyCalls
      getMonoTime()
    else:
      MonoTime()

  proc profileSubstLeave*(t0: MonoTime) =
    dec substDepth
    if substDepth == 0:
      substNanos += (getMonoTime() - t0).inNanoseconds

  proc reportSubst*(): string =
    let emptyPct = if substCalls > 0: 100.0 * substEmptyCalls.float / substCalls.float else: 0.0
    "substEnv: " & $substCalls & " outermost calls (" & $substEmptyCalls &
      " empty-env, " & $emptyPct & "%), " & $substNodes &
      " nodes visited, " & $(substNanos.float / 1e6) & " ms"

  proc report599Eval*(): string =
    let repeatPct = if evalCalls > 0: 100.0 * evalRepeats.float / evalCalls.float else: 0.0
    let timePct = if evalNanos > 0: 100.0 * evalRepeatNanos.float / evalNanos.float else: 0.0
    "eval identity: " & $evalCalls & " calls, " & $evalRepeats &
      " repeats (" & $repeatPct & "%), repeat time " & $timePct & "%\n" &
      "eval by parent: " & $evalByParent & "\n" &
      "kernel: check=" & $kernCheck & " infer=" & $kernInfer &
      " synth=" & $kernSynth & " subsumes=" & $kernSubsumes &
      " subsumesFail=" & $kernSubsumesFail & " univLvl=" & $univLvlCalls

  proc report599Conv*(): string =
    "conversion defined-constant unfolds: " & $convDefinedUnfolds &
      " eager/on-entry, " & $convHeadMismatchUnfolds &
      " head-mismatch, " & $convAscribedUnfolds & " ascribed-abbreviation"

  proc reset599*() =
    evalSeen = initTable[uint, int]()
    evalCalls = 0
    evalRepeats = 0
    evalNanos = 0
    evalRepeatNanos = 0
    convEvalDepth = 0
    convDefinedUnfolds = 0
    convHeadMismatchUnfolds = 0
    convAscribedUnfolds = 0

  proc pushPhase(ph: ElabPhase) =
    phaseStack.add(PhaseFrame(phase: ph, t0: getMonoTime()))

  proc popPhase() =
    let f = phaseStack.pop()
    let total = (getMonoTime() - f.t0).inNanoseconds
    phaseNanos[f.phase] += total - f.childNanos
    if phaseStack.len > 0:
      phaseStack[^1].childNanos += total

  proc pushDetail(detail: ElabProfileDetail) =
    detailStack.add(DetailFrame(detail: detail, t0: getMonoTime()))

  proc popDetail() =
    let frame = detailStack.pop()
    let total = (getMonoTime() - frame.t0).inNanoseconds
    detailNanos[frame.detail] += total - frame.childNanos
    if detailStack.len > 0:
      detailStack[^1].childNanos += total

  proc resetPhases*() =
    ## Zero all accumulators (call between benchmark rounds).
    for ph in ElabPhase: phaseNanos[ph] = 0
    phaseStack.setLen(0)
    for detail in ElabProfileDetail: detailNanos[detail] = 0
    detailStack.setLen(0)

  proc reportPhases*(): string =
    ## Multi-line breakdown: exclusive ms and % of tracked total per phase.
    var lines: seq[string] = @[]
    var total: int64 = 0
    for ph in ElabPhase: total += phaseNanos[ph]
    lines.add(&"elaboration phase breakdown (exclusive, total {total.float/1e6:.1f} ms):")
    for ph in ElabPhase:
      let ms = phaseNanos[ph].float / 1e6
      let pct = if total > 0: 100.0 * phaseNanos[ph].float / total.float
                else: 0.0
      lines.add(&"  {$ph:<9} {ms:10.1f} ms  {pct:5.1f}%")
    var detailTotal: int64 = 0
    for detail in ElabProfileDetail: detailTotal += detailNanos[detail]
    lines.add(&"evidence-path detail (exclusive spans, {detailTotal.float/1e6:.1f} ms; separate from phase total):")
    for detail in ElabProfileDetail:
      let ms = detailNanos[detail].float / 1e6
      let pct = if detailTotal > 0:
                  100.0 * detailNanos[detail].float / detailTotal.float
                else: 0.0
      lines.add(&"  {$detail:<20} {ms:10.1f} ms  {pct:5.1f}%")
    lines.join("\n")

template profilePhase*(ph: ElabPhase, body: untyped): untyped =
  ## Wrap a phase body. Disabled build: expands to exactly `body`.
  ## `defer` (rather than try/finally-as-expression) so the template works
  ## for both expression bodies (inferTm's case) and statement bodies that
  ## assign `result` (parseProgram): the block evaluates to the body's value
  ## and popPhase runs at block exit on all paths (return, raise, fallthrough).
  when ElabProfile:
    block:
      pushPhase(ph)
      defer: popPhase()
      body
  else:
    body

template profileDetail*(detail: ElabProfileDetail, body: untyped): untyped =
  ## Time a focused evidence-path span separately from the top-level phase
  ## totals. Nested detail spans are exclusive with each other, so the
  ## evidence report can compare normalization, construction, and checking
  ## without double-counting nested work or changing existing phase totals.
  when ElabProfile:
    block:
      pushDetail(detail)
      defer: popDetail()
      body
  else:
    body
