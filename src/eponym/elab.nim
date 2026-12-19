## Experiment 3: bidirectional elaborator with metavariables, Miller pattern
## unification, and implicit-argument insertion.
##
## Two modes, following Dunfield & Krishnaswami, extended à la
## Kovács's elaboration-zoo / Norell:
##   inferTm -- synthesis mode; produces (Term, Term), the type possibly
##              containing metavariables.
##   checkTm -- checking mode against an expected *Term*; lambdas and pairs
##              elaborate against it, everything else infers then unifies.
##
## Metavariables (unify.nim) are created for implicit arguments, holes `?`,
## unannotated lambda domains, and unknown function/pair types. They are
## solved by pattern unification during elaboration; elabCheck zonks
## (substitutes all solutions) before the core's check/infer ever runs, so
## the core never sees a metavariable in the success path. Leftover unsolved
## metas are elaboration errors carrying the creation location.
##
## Implicit arguments: Pi/lambda binders written `{A : Type 0}` elaborate to
## core binders flagged `impl`; using a variable whose type has implicit
## leading Pis inserts fresh metas for them (insertImplicits), which
## unification solves from later explicit arguments. There is no surface
## syntax for explicit implicit application in Experiment 3.

import tables
import sequtils
import strutils
import sets
import algorithm  # Issue #519: sorted() for deterministic warning text
import os        # issue #49: module file loading
import hashes    # issue #49: content-hash module cache
import preterm
import parse_surf
import abilities   # Issue #177: ambient abilities (Frank-style)
import eponym_init
import unify
import egraph
import usage_check  # Issue #64: linear usage verification
import mutual_termination  # Issue #42: mutual-block call-graph termination check
import elab_prof      # Issue #55: phase timers (zero-cost when -d:elabProfile off)
import elab_trace     # Issue #83: structured elaboration trace (runtime flag)

# In a checkout this module lives under `src/eponym/`; Nimble installs it
# flat beside the package's `lib/`. Try both roots so prelude lookup has the
# same behavior before and after installation.
proc packagePreludeTargets(importPath: string): seq[string] =
  let moduleDir = parentDir(currentSourcePath())
  let checkoutRoot = parentDir(parentDir(moduleDir))
  for root in [moduleDir, checkoutRoot]:
    result.add(root / importPath)
    result.add(root / "lib" / importPath)

proc resolveImportTarget*(importPath, baseDir: string): string =
  if isAbsolute(importPath):
    if fileExists(importPath): return importPath
    return ""
  let sourceRelative = baseDir / importPath
  if fileExists(sourceRelative): return sourceRelative
  for candidate in packagePreludeTargets(importPath):
    if fileExists(candidate): return candidate

type
  ElabError* = object of CatchableError
    loc*: Loc

proc elabErr(loc: Loc, msg: string): ref ElabError =
  let prefix = if loc.source.len > 0: loc.source & ":" else: ""
  let e = newException(ElabError, prefix & "line " & $loc.line &
    ", col " & $loc.col & ": " & msg)
  e.loc = loc
  e

proc unsolvedMetaHint(): string =
  ## Issue #186: actionable hint appended to every unsolved-metavariable
  ## error. The hole's site is reported by the caller; the hint tells the
  ## user what to do about it.
  "; nothing in the program determines this hole's value — " &
    "add a type annotation or fill in the hole explicitly"

proc sanitizeKernelMsg*(msg: string): string =
  ## Issue #34: the kernel evaluator's conversion errors embed raw
  ## `$`-rendered terms (R123 refIds, `:$` application syntax, de Bruijn
  ## V-indices) that leak elaborator internals to users. The elaborator
  ## already reports the name-aware pretty-printed types alongside these
  ## messages, so drop the raw dump and keep the failure kind. Apply at
  ## every site where a kernel ValueError message reaches a user-facing
  ## ElabError.
  if msg.startsWith("neutral mismatch: "): "neutral mismatch"
  elif msg.startsWith("mismatch: "): "mismatch"
  else: msg

proc unifyElab(ms: var MetaStore, a, b: Term, loc: Loc) =
  profilePhase(epUnify):
      ## unify, translating UnifyError into ElabError (adds the source location).
      traceGuard(tcUnify, "unify", trunc($a) & "  ~  " & trunc($b))
      try:
        unify(ms, a, b, loc)
      except UnifyError as e:
        traceEvt(tcUnify, "unify.fail", e.msg)
        raise elabErr(loc, e.msg)

proc flushDeferredElab(ms: var MetaStore, loc: Loc) =
  ## Issue #56: declaration-final pre-unification pass. Suspended goals
  ## are retried once more; leftovers become an ambiguity error showing
  ## the stuck constraint. Hole-tolerant tooling mode leaves them
  ## pending (flushDeferred checks allowHoles itself).
  try:
    flushDeferred(ms, loc)
  except UnifyError as e:
    traceEvt(tcUnify, "unify.flush-fail", e.msg)
    raise elabErr(loc, e.msg)

type
  CtxEntry* = object
    name*: string
    ty*: Term
    qty*: Qty  # Issue #66: binder quantity (concrete or variable)
  Ctx* = seq[CtxEntry]            # innermost-first
  GEntry* = object
    tm*: Term                     # the R node, for building terms
    ty*: Term                     # elaborated + zonked type, for implicits
    loc*: Loc                     # declaration source position when known
    isElim*: bool                 # Experiment 4: declared with 'elim'
    elimNargs*: int               # Experiment 4: eliminator arity (incl. scrutinee)
    isDataConstructor*: bool     # constructed data values are valid runtime results
    isPostulate*: bool            # Issue #544: declared with 'postulate'
                                 # (not 'elim'); used by definitionTrustLines
                                 # to spot cross-block trust boundaries
    peg*: Ability                # Issue #177: the signature's peg ([?aN]
                                 # freshened per signature, generalized;
                                 # nil for interface markers)
    cmdIface*: string            # Issue #177: interface name if a command
    isIface*: bool               # Issue #177: `interface` declaration marker
  Globals* = Table[string, GEntry]

# Forward declaration for use in tactics. Returns the validated evidence
# Term when an evidence-returning handler (issue #45) discharged the goal,
# nil otherwise.
proc couldBeUniverse(t: Term): bool =
  ## Conservative syntactic test: can `t` evaluate to a universe value
  ## (`Type l` / legacy `?`)? Rigid heads (postulate/constructor/type
  ## former applications like `Vec[Float, n]`, Pi/Sigma/lambda/pair
  ## formers, bound variables) never do, so the cumulativity fast path
  ## in convElab can skip evaluating both sides of most goals — it
  ## previously ran full NbE on every goal and defaultConv then
  ## evaluated the same terms again. Defined heads and eliminators
  ## can compute a universe, so they (and projections/lets, whose
  ## value is not head-visible) stay on the evaluating path.
  var cur = t
  while cur.kind == tApp: cur = cur.fn
  case cur.kind
  of tType: true
  of tC: cur.c == cStar
  of tR:
    cur.refIsDefn or
      (not cur.refVal.isNil and cur.refVal.whnf.kind == wRed)
  of tFst, tSnd, tLet, tMeta: true
  else: false

proc convElab(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
              ctx: Ctx, globals: Globals, goalTy: Term = nil,
              expLoc: Loc = noLoc): Term

# --- Issue #177: ambient abilities (Frank-style) ---------------------------
#
# The ambient ability is threaded through checkTm/inferTm as `ab`
# (nil = [] = pure). Every operator (tPi) the elaborator builds is stamped
# with the ambient at its construction site — Frank's "the peg is a
# checking-mode input". Signatures freshen one implicit effect variable
# ?aN per signature (omitted brackets mean [?aN]); `[]` is closed/pure.
#
# Design note: the discipline is a pure *predicate* (pegCompatible).
# Ability variables are never solved during elaboration — an earlier
# revision freshened ?aN per use and instantiated the copy to the ambient
# (Frank-literal), but measurement showed ~1.2x pure-code overhead for an
# instantiation no elaborator rule ever observed (pegs gate checks; they
# never flow into terms). The Command rule is a membership test of the
# command's interface in the ambient.

type AbMember* = enum amYes, amNo, amStuck

proc abMemberAb(iface: string, ab: Ability): AbMember =
  ## Frank's Command rule premise: is `iface` in the ambient ability?
  ## amStuck when the ambient ends in an ability variable — terminal,
  ## since ability variables are never solved (cf. Klister's resumable
  ## stuck tasks: there is nothing here to resume on).
  if ab.isNil: return amNo
  if iface in ab.ifaces: return amYes
  if ab.tailOpen: return amStuck
  amNo

proc checkPeg(opPeg, ambient: Ability, loc: Loc) =
  ## Frank's App rule as a predicate: the operator's peg must be
  ## compatible with the ambient (pegCompatible). Never mutates.
  if opPeg == ambient: return  # same object: all Pis built under one
                               # ambient share its Ability (common case)
  if not pegCompatible(opPeg, ambient):
    raise elabErr(loc, "ability mismatch: operator requires peg " & $opPeg &
      " but the ambient ability is " & $ambient)

proc setPeg(t: Term, peg: Ability): Term =
  ## Re-stamp the peg of a tPi (the Command rule pegs the operator type
  ## at the ambient ability).
  assert t.kind == tPi
  tmPi(t.dom, t.scope.adv, t.scope.bdy, t.impl, t.erased, t.qty, peg)

proc sigAmbient(d: SurfDef, globals: Globals, ms: var MetaStore): Ability =
  ## Issue #177: the ambient ability for elaborating a `proc` signature
  ## and body: the annotated peg, or a fresh ?aN (Frank's implicit effect
  ## polymorphism: omitted brackets mean [ε]).
  if d.hasPeg:
    for n in d.pegNames:
      if n notin globals or not globals[n].isIface:
        raise elabErr(d.loc, "unknown interface '" & n & "' in peg")
    return abClosed(d.pegNames)
  freshAbMeta(ms)

# --- Basic tactics (Experiment 6) ------------------------------------

# Forward declaration (issue #186): defined below; used by tactic-failure
# messages to render the goal the tactic was run against.
proc prettyTerm*(t: Term, ctx: Ctx, refNames: Table[int, string],
                records: Table[string, seq[string]] =
                  initTable[string, seq[string]]()): string

proc tacAssumption(goal: Term, ctx: Ctx, globals: Globals,
                   ms: var MetaStore, supply: var Supply,
                   loc: Loc): Term =
  ## Find a hypothesis in ctx whose type matches the goal (up to conversion).
  for i, e in ctx:
    try:
      # Use conversion check: elaborate e.ty and goal, compare via convElab
      # For now, simple syntactic check via unification
      var msCopy = ms  # don't pollute the real store on failure
      unify(msCopy, e.ty, goal, loc)
      return vv(i)
    except:
      continue
  # Issue #186: name the goal so the user can compare it against the
  # hypotheses actually in scope.
  var refNames = initTable[int, string]()
  for name, g in globals:
    if g.tm.kind == tR: refNames[g.tm.refId] = name
  raise elabErr(loc, "assumption: no hypothesis matches the goal " &
    prettyTerm(goal, ctx, refNames))

proc tacRefl(goal: Term, ctx: Ctx, globals: Globals,
             ms: var MetaStore, supply: var Supply,
             loc: Loc): Term =
  ## For Eq A x y goals where x and y are convertible, return refl.
  # Goal should be ((Eq A) x) y — an application spine of length 3
  # (head Eq applied to A, x, y)
  var spine: seq[Term] = @[]
  var cur = goal
  while cur.kind == tApp:
    spine.add(cur.arg)
    cur = cur.fn
  spine.add(cur)
  # spine is now [y, x, A, Eq] (reversed); we need 4 elements
  if spine.len != 4:
    var refNames = initTable[int, string]()
    for name, g in globals:
      if g.tm.kind == tR: refNames[g.tm.refId] = name
    raise elabErr(loc, "refl: goal is not an equality (got " &
      prettyTerm(goal, ctx, refNames) & ")")
  let eqHead = spine[3]
  let aTy = spine[2]
  let x = spine[1]
  let y = spine[0]
  # Check head is Eq (a tR node)
  if eqHead.kind != tR:
    raise elabErr(loc, "refl: goal head is not Eq")
  # Check x and y are convertible via full conversion (Experiment 5b)
  let ev =
    try:
      convElab(ms, supply, x, y, loc, ctx, globals, aTy)
    except ElabError as e:
      raise elabErr(loc, "refl: sides are not convertible: " & e.msg)
  if not ev.isNil:
    # Issue #45: an evidence-returning handler discharged the goal — splice
    # its bare-core-validated proof as the tactic's result. The old `refl`
    # below would not survive elabDefDecl's bare-core re-check for
    # non-definitional goals (that is exactly what the evidence is for).
    return ev
  # Build refl A x : Eq A x x
  if "refl" notin globals:
    raise elabErr(loc, "refl: 'refl' not in scope")
  let reflTm = globals["refl"].tm
  tmApp(tmApp(reflTm, aTy), x)

# (initTactics removed: built-ins are dispatched directly in pkBy case)

proc recordSkeletonName(t: Term, records: Table[string, seq[string]]): string =
  ## Issue #37, step 4: if `t` is an iterated Sigma whose binder names end
  ## in the unit type and match a registered record declaration's field
  ## list, return the record name; else "". Lets the pretty-printer render
  ## record types with field names instead of raw `Si` nesting. (Records
  ## are transparent iterated Sigmas by design, so only the skeleton —
  ## binder names plus the `1` tail — identifies them. Two records sharing
  ## an identical field-name list are pathological; the first registered
  ## wins.)
  if t.isNil or t.kind != tSi or records.len == 0: return ""
  var names: seq[string] = @[]
  var cur = t
  while not cur.isNil and cur.kind == tSi:
    names.add(cur.scope.adv)
    cur = cur.scope.bdy
  if cur.isNil or cur.kind != tC or cur.c != cOne: return ""
  for rname, fields in records:
    if fields == names: return rname
  ""

proc prettyTerm*(t: Term, ctx: Ctx, refNames: Table[int, string],
                records: Table[string, seq[string]] =
                  initTable[string, seq[string]]()): string =
  ## User-facing pretty-printer: uses names from the context and globals
  ## instead of internal IDs (R1, V6, ?m3). `records` maps record names to
  ## field names (MetaStore.recordFields); an iterated Sigma matching a
  ## record skeleton prints as `R{f: T, ...}` rather than raw `Si`.
  if t == nil: return "<nil>"
  case t.kind
  of tR:
    if t.refId in refNames: refNames[t.refId] else: "R" & $t.refId
  of tV:
    if t.idx < ctx.len and ctx[t.idx].name != "_": ctx[t.idx].name
    else: "V" & $t.idx
  of tC: $t.c
  of tType: (if t.lvl == 0: "Univ" else: "Type " & $t.lvl)  # Single syntax: level 0 is Univ
  of tInt: $t.intVal
  of tNatLit: $t.natLitVal
  of tNatSing: $t.natSingVal  # Issue #74
  of tPrim: $t.primOp
  of tSi:
    # Issue #37, step 4: a Sigma matching a registered record skeleton
    # prints with field names (`Point{x: Nat, y: Nat}`), never as raw `Si`.
    let rname = recordSkeletonName(t, records)
    if rname != "":
      var parts: seq[string] = @[]
      var cur = t
      var ctx2 = ctx
      while cur.kind == tSi:
        let adv = if cur.scope.adv != "_": cur.scope.adv else: "_"
        parts.add(adv & ": " &
          prettyTerm(cur.dom, ctx2, refNames, records))
        ctx2 = @[CtxEntry(name: adv, ty: cur.dom, qty: cur.qty)] & ctx2
        cur = cur.scope.bdy
      rname & "{" & parts.join(", ") & "}"
    else:
      let adv = if t.scope.adv != "_": t.scope.adv else: "_"
      let kindStr =
        if t.erased: "Si(0 "
        elif t.impl: "Si{"
        else: "Si("
      let ctx2 = @[CtxEntry(name: adv, ty: t.dom, qty: t.qty)] & ctx
      kindStr & prettyTerm(t.dom, ctx, refNames, records) & ", " & adv & ". " &
        prettyTerm(t.scope.bdy, ctx2, refNames, records) & ")"
  of tPi, tLam:
    let adv = if t.scope.adv != "_": t.scope.adv else: "_"
    let kindStr =
      if t.kind == tPi:
        if t.erased: "Pi(0 "
        elif t.impl: "Pi{"
        else: "Pi("
      else:
        if t.erased: "L(0 "
        elif t.impl: "L{"
        else: "L("
    let ctx2 = @[CtxEntry(name: adv, ty: t.dom, qty: t.qty)] & ctx
    kindStr & prettyTerm(t.dom, ctx, refNames, records) & ", " & adv & ". " &
      prettyTerm(t.scope.bdy, ctx2, refNames, records) & ")"
  of tMeta: "?_"
  of tPair:
    "P(" & prettyTerm(t.pFst, ctx, refNames, records) & ", " &
      prettyTerm(t.pSnd, ctx, refNames, records) & ")"
  of tApp:
    # Issue #186: flatten application spines so types read like the surface
    # syntax (`(Vec Nat (suc zero))`) instead of nested binary applications
    # (`(((Vec Nat) (suc zero)))`). A lone tApp still parenthesizes once.
    var args: seq[Term] = @[]
    var head = t
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    var parts: seq[string] = @[prettyTerm(head, ctx, refNames, records)]
    for i in countdown(args.high, 0):
      parts.add(prettyTerm(args[i], ctx, refNames, records))
    "(" & parts.join(" ") & ")"
  of tFst: "(" & prettyTerm(t.sub, ctx, refNames, records) & ".1)"
  of tSnd: "(" & prettyTerm(t.sub, ctx, refNames, records) & ".2)"
  of tAbsurd: "(absurd " & prettyTerm(t.sub, ctx, refNames, records) & ")"
  of tLet:
    "let " & prettyTerm(t.letVal, ctx, refNames, records) & " in " &
      prettyTerm(t.letScope.bdy, @[CtxEntry(name: "_", ty: t.letTy, qty: qOmega)] & ctx, refNames, records)

template withConvHandler*(ms: var MetaStore, h: ConvHandler,
                          body: untyped): untyped =
  ## Experiment 41: install a conversion handler for the dynamic extent of
  ## `body`. The handler applies to every conversion goal raised (via
  ## convElab) while `body` runs — including in nested calls — and is
  ## removed afterwards even if `body` raises. This is the dynamic scoping
  ## of Andromeda-style handlers, realized without algebraic effects.
  ms.convHandlers.add(h)
  try:
    body
  finally:
    discard ms.convHandlers.pop()

proc containsNatLit(t: Term): bool =
  ## Issue #93: does t mention a primitive Nat literal anywhere?
  if t.isNil: return false
  case t.kind
  of tNatLit: true
  of tR, tV, tC, tType, tInt, tPrim, tMeta, tNatSing: false
  of tPi, tSi, tLam: containsNatLit(t.dom) or containsNatLit(t.scope.bdy)
  of tPair: containsNatLit(t.pFst) or containsNatLit(t.pSnd) or
              containsNatLit(t.pScope.bdy)
  of tApp: containsNatLit(t.fn) or containsNatLit(t.arg)
  of tFst, tSnd, tAbsurd: containsNatLit(t.sub)
  of tLet: containsNatLit(t.letVal) or containsNatLit(t.letTy) or
             containsNatLit(t.letScope.bdy)

proc findNatLit(t: Term): tuple[found: bool, val: int] =
  ## Return the first primitive Nat literal mentioned by t, if any.
  if t.isNil: return (false, 0)
  case t.kind
  of tNatLit: (true, t.natLitVal)
  of tR, tV, tC, tType, tInt, tPrim, tMeta, tNatSing: (false, 0)
  of tPi, tSi, tLam:
    let inDom = findNatLit(t.dom)
    if inDom.found: inDom else: findNatLit(t.scope.bdy)
  of tPair:
    let inFst = findNatLit(t.pFst)
    if inFst.found: inFst
    else:
      let inSnd = findNatLit(t.pSnd)
      if inSnd.found: inSnd else: findNatLit(t.pScope.bdy)
  of tApp:
    let inFn = findNatLit(t.fn)
    if inFn.found: inFn else: findNatLit(t.arg)
  of tFst, tSnd, tAbsurd: findNatLit(t.sub)
  of tLet:
    let inVal = findNatLit(t.letVal)
    if inVal.found: inVal
    else:
      let inTy = findNatLit(t.letTy)
      if inTy.found: inTy else: findNatLit(t.letScope.bdy)

proc litNatVsIntNote(ms: var MetaStore, globals: Globals, t, infTy,
                     expTy: Term): string =
  if "Int" notin globals or "Nat" notin globals: return ""
  if globals["Int"].tm.kind != tR or globals["Nat"].tm.kind != tR:
    return ""
  let expZ = zonk(ms, expTy)
  let infZ = zonk(ms, infTy)
  if expZ.kind != tR or expZ.refId != globals["Int"].tm.refId:
    return ""
  if infZ.kind != tR or infZ.refId != globals["Nat"].tm.refId:
    return ""
  let lit = findNatLit(t)
  if not lit.found: return ""
  " (note: `" & $lit.val & "` inferred as `Nat`; expected `Int`. Use " &
    "natToInt(" & $lit.val & ") (import `lib/nat_to_int.ep`) or provide " &
    "an `Int` context)"

proc expandNatLit(t: Term, zeroTm, sucTm: Term): Term =
  ## Issue #93: rewrite every tNatLit(k) to the suc^k(zero) chain.
  ## Used only as a conversion fallback (see defaultConv): the elaborator's
  ## canonical numeral form is the O(1) literal, but hand-written
  ## suc-chains must stay definitionally equal to it.
  if t.isNil: return nil
  case t.kind
  of tNatLit:
    var res = zeroTm
    for _ in 1 .. t.natLitVal: res = tmApp(sucTm, res)
    res
  of tR, tV, tC, tType, tInt, tPrim, tMeta, tNatSing: t
  of tPi, tSi, tLam:
    mkBinder(t.kind, expandNatLit(t.dom, zeroTm, sucTm),
             Scope(adv: t.scope.adv,
                   bdy: expandNatLit(t.scope.bdy, zeroTm, sucTm)),
             t.impl, t.qty, t.peg)
  of tPair:
    tmPair(expandNatLit(t.pFst, zeroTm, sucTm),
           expandNatLit(t.pSnd, zeroTm, sucTm), t.pScope.adv,
           expandNatLit(t.pScope.bdy, zeroTm, sucTm))
  of tApp:
    tmApp(expandNatLit(t.fn, zeroTm, sucTm), expandNatLit(t.arg, zeroTm, sucTm))
  of tFst: tmFst(expandNatLit(t.sub, zeroTm, sucTm))
  of tSnd: tmSnd(expandNatLit(t.sub, zeroTm, sucTm))
  of tAbsurd: tmAbsurd(expandNatLit(t.sub, zeroTm, sucTm))
  of tLet:
    tmLet(expandNatLit(t.letVal, zeroTm, sucTm),
          expandNatLit(t.letTy, zeroTm, sucTm), t.letScope.adv,
          expandNatLit(t.letScope.bdy, zeroTm, sucTm))

proc expLocSuffix(expLoc: Loc): string =
  ## Issue #46: when the call site knows where the expected type was
  ## written, name that program point in the conversion-failure message,
  ## so the error carries two source locations (the inferred term's site
  ## is the ElabError's own loc). noLoc = unknown: suffix omitted and
  ## the message is byte-identical to before.
  if expLoc == noLoc: ""
  else: " (expected type written at line " & $expLoc.line &
    ", col " & $expLoc.col & ")"

proc defaultConv(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
                 ctx: Ctx, globals: Globals, expLoc: Loc = noLoc) =
  when ElabProfile:
    profileConvEnter()
    defer: profileConvLeave()
  ## Experiment 41: the bottom of the handler stack — the Experiment 5b
  ## conversion (full reduction via the core evaluator, then the core's
  ## type-directed conversion areEqual). Raises ElabError("not
  ## convertible") on failure, exactly as convElab did before handlers
  ## existed, so behavior with an empty stack is bit-for-bit unchanged.
  ## Successes are recorded in ms.convCache, which the scoped
  ## cacheConvHandler below probes.
  ##
  ## Issue #80: rigid noConfusion pre-check — a forced constructor
  ## conflict fails fast with a named reason instead of running NbE
  ## only to report a generic mismatch. Sound: the check fires only on
  ## positive rigid evidence (distinct constructors of one datatype at
  ## some position, reached through non-unfolding heads), which no
  ## conversion could equate.
  # Syntactically identical sides convert by reflexivity; the cached
  # structural hash gates the walk so distinct goals pay O(1). This
  # skips NbE on first-time identical goals (the conversion cache
  # only catches repeats).
  if hashTerm(a) == hashTerm(b) and eqTermSyn(a, b):
    merge(ms.convCache, convKey(ctx.len, a, b))
    return
  let nc = noConfusionConflict(ms, a, b)
  if nc.bad:
    var refNames = initTable[int, string]()
    for name, g in globals:
      if g.tm.kind == tR: refNames[g.tm.refId] = name
    let reason = noConfusionMsg(ms, nc.c1, nc.c2)
    traceEvt(tcConv, "conv.noconfusion", reason)  # Issue #83: the fast-fail point
    raise elabErr(loc, "inferred type " & prettyTerm(a, ctx, refNames, ms.recordFields) &
      " does not match expected type " & prettyTerm(b, ctx, refNames, ms.recordFields) &
      expLocSuffix(expLoc) & ": " & reason)
  var env = newSeq[Value](ctx.len)
  for i in 0 ..< ctx.len:
    env[i] = freshPara(s, nil)  # types unused by conversion; identity suffices
  let va = eval(a, env)
  let vb = eval(b, env)
  # Issue #74/#223: singleton subsumption — the elaborator's only
  # subtyping, and it is directional (inferred <: expected), so it lives
  # here, not in the kernel's symmetric conversion. tNatSing(k) widens
  # to Nat, covariant through Pi codomains and Sigma components
  # (mirroring the singleton part of `subsumes`), and is equal only to
  # tNatSing(k). When no singleton rule fires, fall through to the
  # areEqual below, which fails with the standard "not convertible"
  # message.
  let natVal = if "Nat" in globals: eval(globals["Nat"].tm, env)
               else: nil
  if subsumeSing(s, va, vb, natVal):
    merge(ms.convCache, convKey(ctx.len, a, b))
    return
  try:
    # Issue #84: the inferred-vs-expected check uses the directional q0
    # ≤ ω subsumption (an inferred-erased binder is usable where an
    # unrestricted one is expected), so inferred-precise types
    # interoperate with ω-annotated code. The def-declaration re-check
    # (elabDefDecl step 3) passes the same flag — it audits this check,
    # so it must implement the same relation.
    areEqual(s, vStar(), va, vb, qtySubsumption = true)
    # Success: record in the cache for scoped cache handlers to probe.
    merge(ms.convCache, convKey(ctx.len, a, b))
  except ValueError as e:
    # Issue #93: tNatLit(k) is definitionally suc^k(zero). The core
    # compares literals only to literals (O(1) fast path above), so a
    # mixed goal — literal vs hand-written suc-chain — fails there.
    # Retry with literals expanded on both sides: this keeps
    # `refl : 2 = suc (suc zero)` and old unary artifacts convertible.
    # The expansion runs only after a genuine mismatch, never on the
    # hot path.
    if "zero" in globals and "suc" in globals and
        (containsNatLit(a) or containsNatLit(b)):
      let a2 = expandNatLit(a, globals["zero"].tm, globals["suc"].tm)
      let b2 = expandNatLit(b, globals["zero"].tm, globals["suc"].tm)
      try:
        areEqual(s, vStar(), eval(a2, env), eval(b2, env),
                 qtySubsumption = true)
        merge(ms.convCache, convKey(ctx.len, a2, b2))
        return
      except ValueError:
        discard
    var refNames = initTable[int, string]()
    for name, g in globals:
      if g.tm.kind == tR: refNames[g.tm.refId] = name
    traceEvt(tcConv, "conv.fail", sanitizeKernelMsg(e.msg))  # Issue #83
    raise elabErr(loc, "inferred type " & prettyTerm(a, ctx, refNames, ms.recordFields) &
      " does not match expected type " & prettyTerm(b, ctx, refNames, ms.recordFields) &
      expLocSuffix(expLoc) & ": not convertible (" & sanitizeKernelMsg(e.msg) & ")")

proc closeParams*(s: var Supply, ctx: Ctx): seq[Term] =
  ## Issue #45: the fresh rigid postulate refs closing a context. The goal
  ## and the evidence must be closed over the *same* refs — closing them
  ## with two independent sets makes the core's check fail with a neutral
  ## mismatch between the two sets — so this is computed once and shared
  ## (see validateEvidence).
  result = newSeq[Term](ctx.len)
  var i = ctx.len - 1
  while i >= 0:
    var ty = ctx[i].ty
    var j = ctx.len - 1
    while j > i:
      ty = subst(ty, j, result[j])
      dec j
    result[i] = newPostulateRef(s, eval(ty, @[]))
    dec i

proc closeOverCtx*(t: Term, ctx: Ctx, params: seq[Term]): Term =
  ## Issue #45: replace every free `tV(i)` (i < ctx.len) by the
  ## corresponding rigid ref from `params` (computed once by closeParams
  ## and shared between the goal and the evidence being validated).
  ## Descending substitution: replacing V_j for j from high to low never
  ## disturbs the not-yet-replaced lower indices.
  result = t
  var i = ctx.len - 1
  while i >= 0:
    result = subst(result, i, params[i])
    dec i

proc addEvidenceTermKey(dst: var string, t: Term,
                        localRefs: Table[int, int]): bool
proc addEvidenceText(dst: var string, value: string) =
  ## Length-prefix every text field so concatenated term keys are unambiguous.
  dst.add($value.len)
  dst.add(':')
  dst.add(value)
  dst.add(';')

proc addEvidenceTermKey(dst: var string, t: Term,
                        localRefs: Table[int, int]): bool =
  ## A collision-free structural key for the #241 cache-opportunity profile.
  ## Local rigid refs are named by their context slot; other refs retain the
  ## globally unique supply ID. Include checking-relevant binder metadata,
  ## unlike Term's user-facing `$` rendering.
  if t.isNil:
    dst.add("nil;")
    return true
  dst.add('t')
  dst.add($ord(t.kind))
  dst.add(';')
  template child(term: Term): untyped =
    if not addEvidenceTermKey(dst, term, localRefs): return false
  template txt(value: string) = addEvidenceText(dst, value)
  template num(value: untyped) = txt($value)
  case t.kind
  of tR:
    if t.refId in localRefs:
      dst.add("local;")
      num(localRefs[t.refId])
    else:
      dst.add(if t.refIsDefn: "global-def;" else: "global-param;")
      num(t.refId)
  of tV: num(t.idx)
  of tC: num(ord(t.c))
  of tType: num(t.lvl)
  of tInt: num(t.intVal)
  of tNatLit: num(t.natLitVal)
  of tNatSing: num(t.natSingVal)
  of tPrim:
    num(ord(t.primOp))
    child(t.primTy)
  of tPi, tSi, tLam:
    num(t.impl)
    num(t.erased)
    num(ord(t.qty))
    txt(if t.peg.isNil: "<nil-ability>" else: $t.peg)
    txt(t.scope.adv)
    child(t.dom)
    child(t.scope.bdy)
  of tMeta:
    # validateEvidence rejects unsolved metas before building this key.
    # Keep the guard here so a future caller cannot cache an open term.
    return false
  of tPair:
    child(t.pFst)
    child(t.pSnd)
    txt(t.pScope.adv)
    child(t.pScope.bdy)
  of tApp:
    child(t.fn)
    child(t.arg)
  of tFst, tSnd, tAbsurd: child(t.sub)
  of tLet:
    child(t.letVal)
    child(t.letTy)
    txt(t.letScope.adv)
    child(t.letScope.bdy)
  true

proc evidenceCheckCandidateKey(params: seq[Term], goal: Term,
                               evidence: Term = nil): string =
  ## Candidate keys include rigid parameter types. Pair keys also include the
  ## exact evidence term: a goal-only hit cannot skip checking a different
  ## proof while preserving the proof term returned by the handler.
  var localRefs = initTable[int, int]()
  for i, p in params:
    if p.isNil or p.kind != tR or p.refTyp.isNil or p.refTyp.syn.isNil:
      return ""
    localRefs[p.refId] = i
  result = "evidence-check-v1;"
  addEvidenceText(result, $params.len)
  for p in params:
    if not addEvidenceTermKey(result, p.refTyp.syn, localRefs):
      return ""
  if not addEvidenceTermKey(result, goal, localRefs): return ""
  if not evidence.isNil and
      not addEvidenceTermKey(result, evidence, localRefs): return ""

proc univLevelSyn(t: Term, ctx: Ctx, binders: seq[int]): int =
  ## Syntactic universe level of a type term, or -1 when not decidable
  ## from the head shape alone. Mirrors the kernel's formation rule
  ## (max of domain/codomain levels) and head-reference classifiers;
  ## anything else falls back to the kernel path in univLevelOfTy.
  ## `binders` holds the levels of enclosing Pi/Sigma domain
  ## *variables*, innermost first: a variable `x : D` is classified by
  ## `D` itself, one level below the level classifying `D`
  ## (`A : Univ` has level 0; `Univ` has level 1).
  case t.kind
  of tType: t.lvl + 1
  of tC:
    if t.c == cStar or t.c == cOne: 0 else: -1
  of tV:
    if t.idx < binders.len: binders[t.idx]
    elif t.idx - binders.len < ctx.len:
      let lty = univLevelSyn(ctx[t.idx - binders.len].ty, ctx, @[])
      if lty < 0: -1 else: max(lty - 1, 0)
    else: -1
  of tPi, tSi:
    let ld = univLevelSyn(t.dom, ctx, binders)
    if ld < 0: return -1
    let lc = univLevelSyn(t.scope.bdy, ctx, @[max(ld - 1, 0)] & binders)
    if lc < 0: -1 else: max(ld, lc)
  of tR:
    if t.refTyp.isNil: -1
    elif t.refTyp.whnf.kind == wType: t.refTyp.whnf.lvl
    elif t.refTyp.whnf.kind == wConst and t.refTyp.whnf.c == cStar: 0
    else: -1
  of tApp:
    var head = t
    var nargs = 0
    while head.kind == tApp:
      head = head.fn
      inc nargs
    if head.kind != tR or head.refTyp.isNil: return -1
    var cod = head.refTyp.syn
    for i in 0 ..< nargs:
      if cod.isNil or cod.kind != tPi: return -1
      cod = cod.scope.bdy
    if cod.kind == tType: cod.lvl
    elif cod.kind == tC and cod.c == cStar: 0
    else: -1
  else: -1

proc univLevelOfTy(s: var Supply, ms: var MetaStore, t: Term, ctx: Ctx): int =
  when ElabProfile: inc univLvlCalls
  # Fast path: most elaborated types (rigid family applications, Pi/Sigma
  # formers, bound type variables) classify syntactically. The kernel
  # path below closes over the whole context and re-infers, per Pi/Sigma
  # formation; it remains the fallback for shapes the head does not
  # decide (defined type functions, projections, holes).
  let synLvl = univLevelSyn(zonk(ms, t), ctx, @[])
  if synLvl >= 0: return synLvl
  ## Issue #52: the universe level classifying the elaborated type-term `t`
  ## (a term whose type is definitionally a universe). Closes `t` over the
  ## context with fresh rigid refs and asks the core for its type —
  ## mirroring the core's own Pi/Sigma formation rule
  ## (`max(univIdx(infer dom), univIdx(infer cod))`). Legacy `?`-classified
  ## types stay at level 0, as do terms the core cannot classify (an
  ## unsolved hole under allowHoles, or a non-universe): the elaborator
  ## never invents levels.
  try:
    # Issues #84/#371: `t` is elaborator output; classify with the same
    # conversion relation the elaborator used, so a
    # nested inferred-q0/expected-qOmega application does not spuriously
    # fall back to level 0.
    univIdx(infer(s, closeOverCtx(zonk(ms, t), ctx, closeParams(s, ctx)),
                 qtySubsumption = true))
  except ValueError:
    0

proc ensureIsUniverse(ms: var MetaStore, s: var Supply, tyTy: Term, loc: Loc,
                      what: string) =
  ## Issue #52: the classifier of an ascribed type must be a universe —
  ## `?` or any `Type l`. (The old `unifyElab(tyTy, ?)` only admitted
  ## level 0, so `Type l` — whose classifier is `Type (l+1)` — would be
  ## wrongly rejected.) A classifier with unsolved metas keeps the legacy
  ## unify path: a hole there is solved to `?` exactly as before.
  let tyTyZ = zonk(ms, tyTy)
  if findUnsolved(ms, tyTyZ).found:
    unifyElab(ms, tyTyZ, tmC(cStar), loc)
    return
  let v =
    try: eval(tyTyZ, @[])
    except ValueError as e:
      raise elabErr(loc, what & " is not a type (" & sanitizeKernelMsg(e.msg) & ")")
  if v.whnf.kind == wType or (v.whnf.kind == wConst and v.whnf.c == cStar):
    return
  raise elabErr(loc, what & " is not a type")

proc validateEvidence(ms: var MetaStore, s: var Supply, a, b, goalTy,
                      ev: Term, loc: Loc, ctx: Ctx, globals: Globals,
                      normalizedShape: Term = nil): Term =
  ## Issue #45: validate a handler's evidence with the bare core.
  ## The handler claims `ev : Eq goalTy a b`. Handlers are popped for the
  ## validation (bare-core conversion only), the goal and evidence are
  ## closed over the context with fresh rigid refs, and the core's own
  ## `check` verifies the claim. Failure raises a located ElabError —
  ## bogus evidence is rejected, never silently trusted.
  ## Returns the zonked (open) evidence for splicing into the elaborated
  ## term (e.g. by tacRefl); the closed copy is check-only.
  if ev.isNil:
    raise elabErr(loc, "conversion handler returned cvDischargedEv with nil evidence")
  if goalTy.isNil:
    raise elabErr(loc, "conversion handler returned evidence but the goal " &
      "type is unknown (internal error: convElab call site did not pass goalTy)")
  if "Eq" notin globals:
    raise elabErr(loc, "conversion handler returned evidence but 'Eq' is not in scope")
  let ev1 = zonk(ms, ev)
  let ru = findUnsolved(ms, ev1)
  if ru.found:
    raise elabErr(loc, "conversion handler evidence mentions unsolved metavariable")
  let eqTm = globals["Eq"].tm
  let goal = tmApp(tmApp(tmApp(eqTm, goalTy), a), b)
  # The goal and the evidence are closed over the *same* fresh rigid refs
  # (closeParams computes the set once); two independent closings would
  # give the evidence's type different refIds than the goal's.
  let params = closeParams(s, ctx)
  let closedGoal = closeOverCtx(goal, ctx, params)
  let closedEv = closeOverCtx(ev1, ctx, params)
  when ElabProfile and ProfileArithEvidenceCacheCandidates:
    let normalizedGoal =
      if normalizedShape.isNil: nil
      else: tmApp(tmApp(tmApp(eqTm, goalTy), normalizedShape), normalizedShape)
    let closedNormalizedGoal =
      if normalizedGoal.isNil: nil
      else: closeOverCtx(normalizedGoal, ctx, params)
    let normalizedKey =
      if closedNormalizedGoal.isNil: ""
      else: evidenceCheckCandidateKey(params, closedNormalizedGoal)
    if normalizedKey.len > 0:
      inc ms.arithEvidenceNormalizedProbes
      if normalizedKey in ms.arithEvidenceNormalizedKeys:
        inc ms.arithEvidenceNormalizedHits
      else:
        ms.arithEvidenceNormalizedKeys.incl(normalizedKey)
    let goalShapeKey = evidenceCheckCandidateKey(params, closedGoal)
    if goalShapeKey.len > 0:
      inc ms.arithEvidenceGoalProbes
      if goalShapeKey in ms.arithEvidenceGoalKeys:
        inc ms.arithEvidenceGoalHits
      else:
        ms.arithEvidenceGoalKeys.incl(goalShapeKey)
    let pairKey = evidenceCheckCandidateKey(params, closedGoal, closedEv)
    if pairKey.len > 0:
      inc ms.arithEvidencePairProbes
      if pairKey in ms.arithEvidencePairKeys:
        inc ms.arithEvidencePairHits
      else:
        ms.arithEvidencePairKeys.incl(pairKey)
  let saved = ms.convHandlers
  ms.convHandlers = @[]
  try:
    profileDetail(epdEvidenceCheck):
      discard check(s, eval(closedGoal, @[]), closedEv)
  except ValueError as e:
    raise elabErr(loc, "conversion handler evidence rejected by the core: " &
      sanitizeKernelMsg(e.msg))
  finally:
    ms.convHandlers = saved
  ev1

proc convElab(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
              ctx: Ctx, globals: Globals, goalTy: Term = nil,
              expLoc: Loc = noLoc): Term =
  profilePhase(epConv):
      ## Conversion for the inferred-vs-expected check (Experiment 5b):
      ## compare up to full reduction — delta-unfolding of
      ## definitions, beta, and the registered wRed rules — via the core
      ## evaluator, then the core's type-directed conversion (areEqual).
      ## Free variables become fresh neutral parameters, so open terms
      ## evaluate soundly; both sides share one environment, so the same
      ## variable is the same parameter on each side.
      ## While unsolved metavariables remain, fall back to pattern
      ## unification instead: evaluation cannot solve flex constraints,
      ## and unify is the only thing that can.
      ##
      ## Issue #46: `expLoc` is the source location where the expected
      ## type was written, when the call site knows it (noLoc = unknown).
      ## It flows only to defaultConv's failure message; the handler
      ## protocol is unchanged, and unknown origins keep the old message
      ## byte-identical.
      ##
      ## Experiment 41: the equality effect. Instead of running conversion
      ## directly, convElab raises the goal `a === b` to the handler stack in
      ## ms.convHandlers (top = most recently installed). Each handler either
      ## discharges the goal (cvDischarged) or declines (cvDeclined) to the
      ## next one down. The bottom of the stack is defaultConv above. The
      ## choke points that raise the effect are exactly the old failure sites:
      ## the infer-then-check boundary in checkTm and the `refl` tactic.
      ##
      ## Issue #93: reflexivity fast path. Pointer-identical terms are
      ## trivially convertible (reflexivity holds in every handler extension),
      ## so skip zonking, unification, handlers, and cache bookkeeping.
      ## This fires e.g. when the elaborator checks a literal against the
      ## canonical globals["Nat"].tm object it also used to build the type.
      if a == b: return nil
      traceEvt(tcConv, "conv.goal", trunc($a) & "  ~  " & trunc($b))
      let a1 = zonk(ms, a)
      let b1 = zonk(ms, b)
      if a1 == b1: return nil  # zonk sharing: same node, reflexivity
      if findUnsolved(ms, a1).found or findUnsolved(ms, b1).found:
        traceEvt(tcConv, "conv.unify", "unsolved metas: unify instead of convert")
        unifyElab(ms, a1, b1, loc)
        return nil
      # Issue #595: conversion goals at application sites often repeat the
      # same normalized endpoint terms.  The default handler records only
      # successful core conversions below; replay those proofs before doing
      # any evaluator work.  This is the same soundness boundary as
      # cacheConvHandler: the core-valid bit is implicit because this path
      # replays only defaultConv successes, and definition re-checks still
      # run through the bare core.
      let (cached, _) = areEqualCached(ms.convCache, convKey(ctx.len, a1, b1))
      inc ms.convCacheProbes
      if cached:
        inc ms.convCacheHits
        traceEvt(tcConv, "conv.cache", "default conversion cache hit")
        return nil
      # Issue #52: cumulativity fast path (subtyping, not equality). A term
      # whose type is `Type i` checks against an expected `Type j` when
      # i <= j; `Type 0` is the bottom universe on the inferred side
      # and the top sort on the expected side ("is a type" positions admit
      # any universe) — mirroring the core's directional rule in `check`.
      # Handlers never see these goals, exactly as the core's `check`
      # applies cumulativity without consulting them.
      block cumul:
        if not couldBeUniverse(a1): break cumul
        var env = newSeq[Value](ctx.len)
        for i in 0 ..< ctx.len: env[i] = freshPara(s, nil)
        let va = eval(a1, env)
        let vb = eval(b1, env)
        let aLvl =
          try: univIdx(va)
          except ValueError: -1  # inferred side is not a universe: not ours
        if aLvl < 0: break cumul
        let bIsStar = vb.whnf.kind == wConst and vb.whnf.c == cStar
        if bIsStar:
          # the internal top sort stays available for "is a type" positions: any universe checks.
          traceEvt(tcConv, "conv.cumul", "Type " & $aLvl & " <= Type 0")
          return nil
        let bLvl =
          try: univIdx(vb)
          except ValueError: -1
        if bLvl >= 0 and aLvl <= bLvl:
          traceEvt(tcConv, "conv.cumul", "Type " & $aLvl & " <= Type " & $bLvl)
          return nil
        # Level violation (aLvl > bLvl): fall through to the handler
        # stack and defaultConv for the standard "not convertible" error.
      var i = ms.convHandlers.high
      while i >= 0:
        let h = ms.convHandlers[i]
        let r = h.decide(ms, s, a1, b1, loc, ctx.len, goalTy)
        case r.verdict
        of cvDischarged:
          traceEvt(tcConv, "conv.handler",
                   "convHandlers[" & $i & "] discharged")
          if not h.coreValid:
            # A domain handler extended conversion beyond the core: record it
            # so elabDefDecl can relax the core re-check for this definition.
            inc ms.extDischarges
          return nil
        of cvDischargedEv:
          # Issue #45: evidence-returning discharge. The core revalidates the
          # evidence with no handlers installed; trust is NOT extended, so
          # extDischarges is untouched and elabDefDecl's bare-core re-check
          # stays in force for this definition. The validated evidence is
          # returned for splicing (tacRefl uses it as the tactic's proof term).
          traceEvt(tcConv, "conv.handler",
                   "convHandlers[" & $i & "] discharged-with-evidence")
          return validateEvidence(ms, s, a1, b1, goalTy, r.evidence, loc, ctx,
                                  globals, r.normalizedShape)
        of cvDeclined:
          discard
        dec i
      traceEvt(tcConv, "conv.default", "no handler discharged")
      defaultConv(ms, s, a1, b1, loc, ctx, globals, expLoc)
      nil

proc cacheConvHandler*(): ConvHandler =
  ## Experiment 41: the Experiment 10 conversion cache as a scoped,
  ## composable decision procedure. Probes the memo table; on a hit the
  ## goal is discharged without running NbE. On a miss it declines, and
  ## the default handler below records its success in the cache — so the
  ## cache only ever contains goals the stack actually proved.
  ## coreValid=true: cache hits replay goals the default handler proved,
  ## so the core's re-check backstop stays in force.
  let decide: ConvDecide =
    proc(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
         ctxLen: int, goalTy: Term): ConvResult {.closure.} =
      # Issue #4: count every probe and every hit (never affects verdicts).
      ms.convCacheProbes.inc
      let (hit, _) = areEqualCached(ms.convCache,
                                    convKey(ctxLen, a, b))
      if hit:
        ms.convCacheHits.inc
        ConvResult(verdict: cvDischarged)
      else: ConvResult(verdict: cvDeclined)
  ConvHandler(decide: decide, coreValid: true)

type NatPoly = object
  cst*: int
  coeff*: Table[string, int]  # atom key -> coefficient

proc polyAdd(a, b: NatPoly): NatPoly =
  result.cst = a.cst + b.cst
  result.coeff = a.coeff
  for k, v in b.coeff:
    result.coeff.mgetOrPut(k, 0) += v

proc spineOf*(t: Term): tuple[head: Term, args: seq[Term]] =
  ## Destructure an application spine; args are innermost-first.
  var args: seq[Term] = @[]
  var cur = t
  while cur.kind == tApp:
    args.add(cur.arg)
    cur = cur.fn
  (cur, args)

proc normNat(t: Term, zeroId, sucId, addId: int): NatPoly =
  ## Normalize a Nat term to the linear polynomial c + Σ kᵢ·xᵢ over
  ## {zero, suc, add}. Variables and non-Nat subterms become opaque atoms
  ## keyed by their exact term rendering, so two terms share an atom only
  ## if they are syntactically identical.
  let (head, args) = spineOf(t)
  # args is innermost-first: args[0] is the last argument
  if head.kind == tR and head.refId == zeroId and args.len == 0:
    return NatPoly(cst: 0, coeff: initTable[string, int]())
  if head.kind == tR and head.refId == sucId and args.len >= 1:
    let r = normNat(args[0], zeroId, sucId, addId)
    return NatPoly(cst: r.cst + 1, coeff: r.coeff)
  if head.kind == tR and head.refId == addId and args.len >= 2:
    return polyAdd(normNat(args[1], zeroId, sucId, addId),
                   normNat(args[0], zeroId, sucId, addId))
  if t.kind == tV:
    var co = initTable[string, int]()
    co["v" & $t.idx] = 1
    return NatPoly(cst: 0, coeff: co)
  var co = initTable[string, int]()
  co["t:" & $t] = 1
  NatPoly(cst: 0, coeff: co)

proc natConv(a, b: Term, zeroId, sucId, addId, eqId: int): bool =
  ## Decide `a === b` in the linear-Nat fragment, with congruence under
  ## the Eq type former (needed because the inferred-vs-expected check
  ## compares `Eq Nat x x` against `Eq Nat x y`, not just the sides).
  let ra = normNat(a, zeroId, sucId, addId)
  let rb = normNat(b, zeroId, sucId, addId)
  if ra.cst == rb.cst and ra.coeff == rb.coeff:
    return true
  if eqId >= 0:
    let (ha, aa) = spineOf(a)
    let (hb, bb) = spineOf(b)
    if ha.kind == tR and hb.kind == tR and ha.refId == eqId and
       hb.refId == eqId and aa.len == bb.len and aa.len >= 3:
      for i in 0 ..< aa.len:
        if not natConv(aa[i], bb[i], zeroId, sucId, addId, eqId):
          return false
      return true
  false

# --- Issue #45: evidence synthesis for natArithHandler -------------------
#
# The Andromeda endgame for the Nat decision procedure: instead of trusting
# it, the handler returns a proof Term the bare core revalidates. The four
# linear-arithmetic lemmas (addZeroR/addSucR/addComm/addAssoc) are
# synthesized once per handler construction as closed Terms via Nat's
# eliminator and Eq's eliminator (J), each verified with the bare core
# with no handlers installed — so there is no circularity with the
# `by arith` corpus. Per-goal evidence is a transitivity chain of
# congruence + lemma steps over a proof-carrying normalization to a
# canonical form (sorted summand list).
#
# All terms below are built with de Bruijn indices (vv(i), innermost-first);
# shiftN re-weakens an embedded term under additional binders.

proc appN*(f: Term, args: seq[Term]): Term =
  result = f
  for a in args: result = tmApp(result, a)

proc shiftN*(t: Term, n: int): Term =
  ## Weaken t under n additional binders.
  result = t
  for _ in 0 ..< n: result = weaken(result)

type ExoticArithShape* = object of CatchableError
  ## normEvArith's escape hatch: a zero/suc/add-headed term in a shape the
  ## proof-carrying normalizer does not cover (e.g. add applied to more
  ## than 2 arguments — a leniency of normNat). The handler falls back to
  ## the trusted discharge for these.

type ArithLemmas* = object
  ok*: bool           # false: synthesis failed; use the trusted path
  failReason*: string # why, for diagnostics
  natT*, zeroT*, sucT*, addT*: Term
  eqT*, reflT*, natElimT*, eqElimT*: Term
  addZeroR*, addSucR*, addComm*, addAssoc*: Term  # closed proof terms

proc eqNatAt*(L: ArithLemmas, x, y: Term): Term =
  appN(L.eqT, @[L.natT, x, y])

proc reflAtN*(L: ArithLemmas, x: Term): Term =
  appN(L.reflT, @[L.natT, x])

proc addAt*(L: ArithLemmas, x, y: Term): Term = appN(L.addT, @[x, y])
proc sucAt*(L: ArithLemmas, x: Term): Term = tmApp(L.sucT, x)

proc congAt*(L: ArithLemmas, f, x, y, p: Term): Term =
  ## J-based congruence: from p : Eq Nat x y derive Eq Nat (f x) (f y).
  ## motive = lam (z:Nat). lam (q : Eq Nat x z). Eq Nat (f x) (f z).
  let x1 = shiftN(x, 1)
  let x2 = shiftN(x, 2)
  let f2 = shiftN(f, 2)
  let motive = tmLam(L.natT, "z",
    tmLam(L.eqNatAt(x1, vv(0)), "q",
      L.eqNatAt(tmApp(f2, x2), tmApp(f2, vv(1)))))
  let base = L.reflAtN(tmApp(f, x))
  appN(L.eqElimT, @[L.natT, x, motive, base, y, p])

proc symAt*(L: ArithLemmas, x, y, p: Term): Term =
  ## From p : Eq Nat x y derive Eq Nat y x.
  ## motive = lam (z:Nat). lam (q : Eq Nat x z). Eq Nat z x.
  ## NB: the domain of q is under (ctx, z) — one binder — so x needs
  ## shiftN(x, 1) there (x1); the body under (ctx, z, q) needs shiftN(x, 2).
  let x1 = shiftN(x, 1)
  let x2 = shiftN(x, 2)
  let motive = tmLam(L.natT, "z",
    tmLam(L.eqNatAt(x1, vv(0)), "q",
      L.eqNatAt(vv(1), x2)))
  let base = L.reflAtN(x)
  appN(L.eqElimT, @[L.natT, x, motive, base, y, p])

proc transAt*(L: ArithLemmas, x, y, z, p, q: Term): Term =
  ## From p : Eq Nat x y and q : Eq Nat y z derive Eq Nat x z.
  ## motive = lam (w:Nat). lam (r : Eq Nat x w). Eq Nat w z -> Eq Nat x z.
  ## NB: the domain of r is under (ctx, w) — one binder — so x needs
  ## shiftN(x, 1) there (x1); the r-body under (ctx, w, r) needs shiftN(x, 2)
  ## (x2, z2); and the inner Pi's body under (ctx, w, r, _) needs
  ## shiftN(x, 3) (x3, z3).
  let x1 = shiftN(x, 1)
  let x2 = shiftN(x, 2)
  let z2 = shiftN(z, 2)
  let x3 = shiftN(x, 3)
  let z3 = shiftN(z, 3)
  let motive = tmLam(L.natT, "w",
    tmLam(L.eqNatAt(x1, vv(0)), "r",
      tmPi(L.eqNatAt(vv(1), z2), "_", L.eqNatAt(x3, z3))))
  let base = tmLam(L.eqNatAt(x, z), "s", vv(0))
  appN(L.eqElimT, @[L.natT, x, motive, base, y, p, q])

proc addHeadLam*(L: ArithLemmas, fixed: Term): Term =
  ## lam (w:Nat). add fixed w
  tmLam(L.natT, "w", L.addAt(shiftN(fixed, 1), vv(0)))

proc addArgLam*(L: ArithLemmas, fixed: Term): Term =
  ## lam (w:Nat). add w fixed
  tmLam(L.natT, "w", L.addAt(vv(0), shiftN(fixed, 1)))

proc sucLamOf*(L: ArithLemmas): Term =
  tmLam(L.natT, "v", L.sucAt(vv(0)))

proc buildAddZeroR*(L: ArithLemmas): tuple[ty, tm: Term] =
  ## addZeroR : Pi (n:Nat). Eq Nat (add n zero) n, by induction on n.
  ## Step: C (suc k) needs Eq Nat (suc (add k zero)) (suc k) — cong suc ih,
  ## since add (suc k) zero unfolds definitionally to suc (add k zero).
  let C = tmLam(L.natT, "m", L.eqNatAt(L.addAt(vv(0), L.zeroT), vv(0)))
  let mz = L.reflAtN(L.zeroT)  # add zero zero ≡ zero
  let ihTy = L.eqNatAt(L.addAt(vv(0), L.zeroT), vv(0))  # C k, under (k)
  let msBody = L.congAt(L.sucLamOf(), L.addAt(vv(1), L.zeroT), vv(1), vv(0))
  let ms = tmLam(L.natT, "k", tmLam(ihTy, "ih", msBody))
  let tm = tmLam(L.natT, "n", appN(L.natElimT, @[C, mz, ms, vv(0)]))
  let ty = tmPi(L.natT, "n", L.eqNatAt(L.addAt(vv(0), L.zeroT), vv(0)))
  (ty, tm)

proc buildAddSucR*(L: ArithLemmas): tuple[ty, tm: Term] =
  ## addSucR : Pi (m:Nat)(n:Nat). Eq Nat (add n (suc m)) (suc (add n m)),
  ## by induction on n with m as an outer parameter.
  # Positions: under (m, n): m = vv(1), n = vv(0);
  # C's body under (m, n, k): m = vv(2); ms body under (m, n, k, ih): m = vv(3).
  let C = tmLam(L.natT, "k",
    L.eqNatAt(L.addAt(vv(0), L.sucAt(vv(2))), L.sucAt(L.addAt(vv(0), vv(2)))))
  let mz = L.reflAtN(L.sucAt(vv(1)))  # add zero (suc m) ≡ suc m ≡ suc (add zero m)
  # ihTy is the domain of the ih binder: under (m, n, k), so m = vv(2)
  # (not vv(3) — that is the body depth under (m, n, k, ih)).
  let ihTy = L.eqNatAt(L.addAt(vv(0), L.sucAt(vv(2))),
                       L.sucAt(L.addAt(vv(0), vv(2))))
  let msBody = L.congAt(L.sucLamOf(),
    L.addAt(vv(1), L.sucAt(vv(3))), L.sucAt(L.addAt(vv(1), vv(3))), vv(0))
  let ms = tmLam(L.natT, "k", tmLam(ihTy, "ih", msBody))
  let tm = tmLam(L.natT, "m",
    tmLam(L.natT, "n", appN(L.natElimT, @[C, mz, ms, vv(0)])))
  let ty = tmPi(L.natT, "m", tmPi(L.natT, "n",
    L.eqNatAt(L.addAt(vv(0), L.sucAt(vv(1))), L.sucAt(L.addAt(vv(0), vv(1))))))
  (ty, tm)

proc buildAddComm*(L: ArithLemmas): tuple[ty, tm: Term] =
  ## addComm : Pi (m:Nat)(n:Nat). Eq Nat (add n m) (add m n),
  ## by induction on n with m outer.
  # Base: C zero = Eq Nat (add zero m) (add m zero):
  #   trans (refl m) (sym (addZeroR m)).
  # Step: C (suc k) via trans (cong suc ih) (sym (addSucR k m)).
  let C = tmLam(L.natT, "k",
    L.eqNatAt(L.addAt(vv(0), vv(2)), L.addAt(vv(2), vv(0))))
  let m1 = vv(1)  # under (m, n)
  let mz = L.transAt(L.addAt(L.zeroT, m1), m1, L.addAt(m1, L.zeroT),
    L.reflAtN(m1),
    L.symAt(L.addAt(m1, L.zeroT), m1, appN(L.addZeroR, @[m1])))
  let m3 = vv(3); let k1 = vv(1)  # under (m, n, k, ih)
  # ihTy is the domain of ih: under (m, n, k), so k = vv(0), m = vv(2).
  let ihTy = L.eqNatAt(L.addAt(vv(0), vv(2)), L.addAt(vv(2), vv(0)))
  let step1 = L.congAt(L.sucLamOf(), L.addAt(k1, m3), L.addAt(m3, k1), vv(0))
  let step2 = L.symAt(L.addAt(m3, L.sucAt(k1)), L.sucAt(L.addAt(m3, k1)),
    appN(L.addSucR, @[k1, m3]))  # addSucR k m : Eq (add m (suc k)) (suc (add m k))
  let msBody = L.transAt(L.sucAt(L.addAt(k1, m3)), L.sucAt(L.addAt(m3, k1)),
    L.addAt(m3, L.sucAt(k1)), step1, step2)
  let ms = tmLam(L.natT, "k", tmLam(ihTy, "ih", msBody))
  let tm = tmLam(L.natT, "m",
    tmLam(L.natT, "n", appN(L.natElimT, @[C, mz, ms, vv(0)])))
  let ty = tmPi(L.natT, "m", tmPi(L.natT, "n",
    L.eqNatAt(L.addAt(vv(0), vv(1)), L.addAt(vv(1), vv(0)))))
  (ty, tm)

proc buildAddAssoc*(L: ArithLemmas): tuple[ty, tm: Term] =
  ## addAssoc : Pi (b:Nat)(c:Nat)(a:Nat).
  ##   Eq Nat (add a (add b c)) (add (add a b) c), by induction on a.
  # Base: both sides unfold to add b c. Step: cong suc ih.
  # C's body under (b, c, a, k): k = vv(0), a = vv(1), c = vv(2), b = vv(3).
  let C = tmLam(L.natT, "k",
    L.eqNatAt(L.addAt(vv(0), L.addAt(vv(3), vv(2))),
              L.addAt(L.addAt(vv(0), vv(3)), vv(2))))
  let mz = L.reflAtN(L.addAt(vv(2), vv(1)))  # under (b, c, a)
  let b4 = vv(4); let c3 = vv(3); let k1 = vv(1)  # under (b, c, a, k, ih)
  # ihTy is the domain of ih: under (b, c, a, k), so k = vv(0), b = vv(3),
  # c = vv(2) (not the body-depth indices b4/c3/k1).
  let ihTy = L.eqNatAt(L.addAt(vv(0), L.addAt(vv(3), vv(2))),
                       L.addAt(L.addAt(vv(0), vv(3)), vv(2)))
  let msBody = L.congAt(L.sucLamOf(),
    L.addAt(k1, L.addAt(b4, c3)), L.addAt(L.addAt(k1, b4), c3), vv(0))
  let ms = tmLam(L.natT, "k", tmLam(ihTy, "ih", msBody))
  let tm = tmLam(L.natT, "b", tmLam(L.natT, "c", tmLam(L.natT, "a",
    appN(L.natElimT, @[C, mz, ms, vv(0)]))))
  let ty = tmPi(L.natT, "b", tmPi(L.natT, "c", tmPi(L.natT, "a",
    L.eqNatAt(L.addAt(vv(0), L.addAt(vv(2), vv(1))),
              L.addAt(L.addAt(vv(0), vv(2)), vv(1))))))
  (ty, tm)

proc checkLemma(s: var Supply, ty, tm: Term, name: string) =
  ## Verify a synthesized lemma with the bare core (no handlers installed):
  ## the handler's evidence is only as trustworthy as these proofs.
  try:
    discard check(s, eval(ty, @[]), tm)
  except ValueError as e:
    when defined(arithDebug):
      echo "LEMMA ", name, " FAILED"
      echo "  ty: ", $ty
      echo "  tm: ", $tm
    raise newException(ValueError, "lemma '" & name &
      "' rejected by the bare core: " & sanitizeKernelMsg(e.msg))

proc needRef(globals: Globals, name: string): Term =
  if name notin globals:
    raise newException(ValueError, "'" & name & "' not in scope")
  let t = globals[name].tm
  if t.kind != tR:
    raise newException(ValueError, "'" & name & "' is not a reference")
  t

proc buildArithLemmas*(globals: Globals, s: var Supply): ArithLemmas =
  ## Synthesize the four linear-arithmetic lemmas as closed Terms and
  ## verify each with the bare core. ok=false (with failReason) when a
  ## prerequisite is missing or a proof does not check — the handler then
  ## keeps the trusted discharge path.
  try:
    result.natT = needRef(globals, "Nat")
    result.zeroT = needRef(globals, "zero")
    result.sucT = needRef(globals, "suc")
    result.addT = needRef(globals, "add")
    result.natElimT = needRef(globals, "natElim")
    result.eqT = needRef(globals, "Eq")
    result.reflT = needRef(globals, "refl")
    result.eqElimT = needRef(globals, "eqElim")
    let zr = buildAddZeroR(result)
    checkLemma(s, zr.ty, zr.tm, "addZeroR")
    result.addZeroR = zr.tm
    let sr = buildAddSucR(result)
    checkLemma(s, sr.ty, sr.tm, "addSucR")
    result.addSucR = sr.tm
    let cm = buildAddComm(result)
    checkLemma(s, cm.ty, cm.tm, "addComm")
    result.addComm = cm.tm
    let asc = buildAddAssoc(result)
    checkLemma(s, asc.ty, asc.tm, "addAssoc")
    result.addAssoc = asc.tm
    result.ok = true
  except CatchableError as e:
    result.ok = false
    result.failReason = e.msg

type
  ArithUnit = tuple[key: string, tm: Term, isOne: bool]
    ## One summand of the canonical form: an atom (variable or opaque
    ## subterm, keyed exactly like normNat's polynomial atoms) or a unit
    ## of the constant part (`suc zero`, sorted last).
  ArithNorm* = object
    poly*: NatPoly
    units*: seq[ArithUnit]  # canonical (sorted) order
    canon*: Term            # right-nested adds of the units
    proof*: Term            # Eq Nat t canon

proc canonArith*(L: ArithLemmas, units: seq[ArithUnit]): Term =
  result = L.zeroT
  for i in countdown(units.high, 0):
    result = L.addAt(units[i].tm, result)

proc oneUnit*(L: ArithLemmas): ArithUnit =
  (key: "", tm: L.sucAt(L.zeroT), isOne: true)

proc sucPushArith*(L: ArithLemmas, us: seq[ArithUnit]): Term =
  ## Eq Nat (suc (canon us)) (canon (us ++ [1])): push the suc rightward
  ## through the adds with addSucR. Base case is definitional
  ## (add (suc zero) zero unfolds to suc zero).
  if us.len == 0:
    return L.reflAtN(L.sucAt(L.zeroT))
  let u = us[0]
  let rest = us[1 .. ^1]
  let cRest = canonArith(L, rest)
  let step = L.symAt(L.addAt(u.tm, L.sucAt(cRest)),
                     L.sucAt(L.addAt(u.tm, cRest)),
                     appN(L.addSucR, @[cRest, u.tm]))
  let rec = sucPushArith(L, rest)
  let tailCanon = canonArith(L, rest & oneUnit(L))
  let congRec = L.congAt(L.addHeadLam(u.tm), L.sucAt(cRest), tailCanon, rec)
  L.transAt(L.sucAt(L.addAt(u.tm, cRest)), L.addAt(u.tm, L.sucAt(cRest)),
            L.addAt(u.tm, tailCanon), step, congRec)

proc peelArith*(L: ArithLemmas, us1, us2: seq[ArithUnit]):
    tuple[units: seq[ArithUnit], proof: Term] =
  ## Eq Nat (add (canon us1) (canon us2)) (canon (us1 ++ us2)): reassociate
  ## with addAssoc, peeling us1's summands one at a time.
  if us1.len == 0:
    let c2 = canonArith(L, us2)
    return (us2, L.reflAtN(c2))  # add zero c2 ≡ c2, definitionally
  let u = us1[0]
  let rest1 = us1[1 .. ^1]
  let c1r = canonArith(L, rest1)
  let c2 = canonArith(L, us2)
  let assoc = L.symAt(L.addAt(u.tm, L.addAt(c1r, c2)),
                      L.addAt(L.addAt(u.tm, c1r), c2),
                      appN(L.addAssoc, @[c1r, c2, u.tm]))
  let (catR, pRec) = peelArith(L, rest1, us2)
  let pRecC = L.congAt(L.addHeadLam(u.tm), L.addAt(c1r, c2),
                       canonArith(L, catR), pRec)
  let cat = us1 & us2
  (cat, L.transAt(L.addAt(L.addAt(u.tm, c1r), c2),
                  L.addAt(u.tm, L.addAt(c1r, c2)),
                  canonArith(L, cat), assoc, pRecC))

proc unitLess(a, b: ArithUnit): bool =
  ## Canonical order: atoms by key first, constant ones last.
  if a.isOne != b.isOne: return b.isOne
  a.key < b.key

proc swapAtArith*(L: ArithLemmas, prefix: seq[ArithUnit], x, y: ArithUnit,
                 rest: seq[ArithUnit]): Term =
  ## Eq Nat (canon (prefix++[x,y]++rest)) (canon (prefix++[y,x]++rest)):
  ## one adjacent swap, via addAssoc + addComm + addAssoc under the prefix.
  let R = canonArith(L, rest)
  let s1 = appN(L.addAssoc, @[y.tm, R, x.tm])
  let s2 = L.congAt(L.addArgLam(R), L.addAt(x.tm, y.tm), L.addAt(y.tm, x.tm),
                    appN(L.addComm, @[y.tm, x.tm]))
  let s3 = L.symAt(L.addAt(y.tm, L.addAt(x.tm, R)),
                   L.addAt(L.addAt(y.tm, x.tm), R),
                   appN(L.addAssoc, @[x.tm, R, y.tm]))
  let core = L.transAt(L.addAt(x.tm, L.addAt(y.tm, R)),
                       L.addAt(L.addAt(y.tm, x.tm), R),
                       L.addAt(y.tm, L.addAt(x.tm, R)),
                       L.transAt(L.addAt(x.tm, L.addAt(y.tm, R)),
                                 L.addAt(L.addAt(x.tm, y.tm), R),
                                 L.addAt(L.addAt(y.tm, x.tm), R), s1, s2), s3)
  var fbody = vv(0)
  for i in countdown(prefix.high, 0):
    fbody = L.addAt(shiftN(prefix[i].tm, 1), fbody)
  let f = tmLam(L.natT, "w", fbody)
  let X = L.addAt(x.tm, L.addAt(y.tm, R))
  let Y = L.addAt(y.tm, L.addAt(x.tm, R))
  L.congAt(f, X, Y, core)

proc sortArith*(L: ArithLemmas, units: seq[ArithUnit]):
    tuple[units: seq[ArithUnit], proof: Term] =
  ## Insertion sort into canonical order; each adjacent swap contributes
  ## its proof, chained with transitivity.
  var us = units
  var pf = L.reflAtN(canonArith(L, units))
  for i in 1 ..< us.len:
    var j = i
    while j > 0 and unitLess(us[j], us[j-1]):
      let sw = swapAtArith(L, us[0 ..< j-1], us[j-1], us[j], us[j+1 .. ^1])
      var us2 = us
      let tmp = us2[j-1]; us2[j-1] = us2[j]; us2[j] = tmp
      pf = L.transAt(canonArith(L, units), canonArith(L, us),
                     canonArith(L, us2), pf, sw)
      us = us2
      dec j
  (us, pf)

proc mergeArith*(L: ArithLemmas, us1, us2: seq[ArithUnit]):
    tuple[units: seq[ArithUnit], proof: Term] =
  ## Eq Nat (add (canon us1) (canon us2)) (canon (sorted (us1 ++ us2))).
  let (cat, pcat) = peelArith(L, us1, us2)
  let (srt, psrt) = sortArith(L, cat)
  (srt, L.transAt(L.addAt(canonArith(L, us1), canonArith(L, us2)),
                  canonArith(L, cat), canonArith(L, srt), pcat, psrt))

proc normEvArith*(L: ArithLemmas, t: Term): ArithNorm =
  profileDetail(epdArithNormalize):
    ## Proof-carrying Nat normalization: the polynomial (computed exactly as
    ## normNat computes it), the canonical term, and a proof
    ## `Eq Nat t canon`. Raises ExoticArithShape for zero/suc/add-headed
    ## terms in shapes the prover does not cover (the caller then falls back
    ## to the trusted discharge, preserving the old behavior).
    let (head, args) = spineOf(t)
    if head.kind == tR and head.refId == L.zeroT.refId:
      if args.len != 0: raise newException(ExoticArithShape, "zero with args")
      let c = canonArith(L, @[])
      return ArithNorm(poly: NatPoly(cst: 0, coeff: initTable[string, int]()),
                       units: @[], canon: c, proof: L.reflAtN(c))
    if head.kind == tR and head.refId == L.sucT.refId:
      if args.len != 1: raise newException(ExoticArithShape, "suc arity")
      let r = normEvArith(L, args[0])
      let units = r.units & oneUnit(L)
      let c = canonArith(L, units)
      let p1 = L.congAt(L.sucLamOf(), args[0], r.canon, r.proof)
      let push = sucPushArith(L, r.units)
      let proof = L.transAt(L.sucAt(args[0]), L.sucAt(r.canon), c, p1, push)
      var poly = r.poly
      poly.cst += 1
      return ArithNorm(poly: poly, units: units, canon: c, proof: proof)
    if head.kind == tR and head.refId == L.addT.refId:
      if args.len > 2: raise newException(ExoticArithShape, "add arity")
      if args.len == 2:
        # args is innermost-first: args[1] is the first argument.
        let x = args[1]; let y = args[0]
        let r1 = normEvArith(L, x)
        let r2 = normEvArith(L, y)
        let c1 = r1.canon; let c2 = r2.canon
        let s1 = L.congAt(L.addArgLam(y), x, c1, r1.proof)
        let s2 = L.congAt(L.addHeadLam(c1), y, c2, r2.proof)
        let q12 = L.transAt(L.addAt(x, y), L.addAt(c1, y), L.addAt(c1, c2),
                            s1, s2)
        let (mus, mpf) = mergeArith(L, r1.units, r2.units)
        let c = canonArith(L, mus)
        let proof = L.transAt(L.addAt(x, y), L.addAt(c1, c2), c, q12, mpf)
        return ArithNorm(poly: polyAdd(r1.poly, r2.poly), units: mus,
                         canon: c, proof: proof)
      # else: partial application — an opaque atom, exactly like normNat.
    # Opaque atom (variables and non-Nat subterms), keyed like normNat.
    # The canonical form is `add t zero`, so the proof is not reflexivity:
    # sym (addZeroR t) : Eq t (add t zero).
    var co = initTable[string, int]()
    let k = if t.kind == tV: "v" & $t.idx else: "t:" & $t
    co[k] = 1
    let u: ArithUnit = (key: k, tm: t, isOne: false)
    let c = canonArith(L, @[u])
    ArithNorm(poly: NatPoly(cst: 0, coeff: co), units: @[u],
              canon: c, proof: L.symAt(c, t, appN(L.addZeroR, @[t])))

proc buildArithEvidence*(L: ArithLemmas, a, b: Term):
    tuple[found: bool, evidence: Term, normalizedShape: Term] =
  profileDetail(epdArithBuild):
    ## Prove `Eq Nat a b` for Nat-fragment sides with equal normal forms:
    ## a ≡ canon(a) ≡ canon(b) ≡ b. The middle step is reflexivity — both
    ## canonical terms are built deterministically from the same sorted
    ## summand multiset, so they are structurally identical (checked via
    ## the rendering; the bare core revalidates the whole chain anyway).
    ## Raises ExoticArithShape when a side is outside the covered fragment.
    let ra = normEvArith(L, a)
    let rb = normEvArith(L, b)
    if ra.poly.cst != rb.poly.cst or ra.poly.coeff != rb.poly.coeff:
      return (false, nil, nil)
    let ca = ra.canon
    let cb = rb.canon
    if $ca != $cb:
      raise newException(ExoticArithShape, "canonical forms differ")
    let cab = L.reflAtN(ca)  # : Eq Nat ca cb, by structural identity
    let ev = L.transAt(a, ca, b, ra.proof,
                       L.transAt(ca, cb, b, cab, L.symAt(b, cb, rb.proof)))
    (true, ev, ca)

proc isEqSpineGoal(a, b: Term, eqId: int): bool =
  ## Shape check mirroring natConv's Eq-congruence case (type-vs-type
  ## goals like `Eq Nat x x` vs `Eq Nat x y`): those stay on the trusted
  ## path — evidence for Eq-of-Eq needs double-J congruence (future work).
  if eqId < 0: return false
  let (ha, aa) = spineOf(a)
  let (hb, bb) = spineOf(b)
  ha.kind == tR and hb.kind == tR and ha.refId == eqId and
    hb.refId == eqId and aa.len == bb.len and aa.len >= 3

proc natArithHandler*(globals: Globals, s: var Supply): ConvHandler =
  ## Experiment 41: a tiny domain-specific decision procedure for linear
  ## Nat equations over {zero, suc, add}, installed with dynamic scope
  ## (see the `arith` tactic). It discharges goals the default conversion
  ## cannot — e.g. `add n (suc m) === suc (add n m)` with neutral n, m,
  ## where the core's NbE gets stuck on the neutral first argument — by
  ## normalizing both sides to c + Σ kᵢ·xᵢ and comparing.
  ##
  ## Issue #45: evidence-returning discharge. At construction the four
  ## linear-arithmetic lemmas (addZeroR/addSucR/addComm/addAssoc) are
  ## synthesized as closed Terms via Nat's eliminator and verified with
  ## the bare core (no handlers installed — no circularity with the
  ## `by arith` corpus). Each goal's evidence is a transitivity chain of
  ## congruence + lemma steps over a proof-carrying normalization; the
  ## bare core revalidates it (see validateEvidence), so installing the
  ## handler extends automation, not trust. Goals outside the evidence
  ## path's reach (Eq-congruence type goals, exotic add/suc shapes, or a
  ## failed lemma synthesis) keep the old trusted cvDischarged behavior.
  var zeroId = -1
  var sucId = -1
  var addId = -1
  var eqId = -1
  if "zero" in globals and globals["zero"].tm.kind == tR:
    zeroId = globals["zero"].tm.refId
  if "suc" in globals and globals["suc"].tm.kind == tR:
    sucId = globals["suc"].tm.refId
  if "add" in globals and globals["add"].tm.kind == tR:
    addId = globals["add"].tm.refId
  if "Eq" in globals and globals["Eq"].tm.kind == tR:
    eqId = globals["Eq"].tm.refId
  var lemmas: ArithLemmas
  when ElabProfile and ProfileNatArithTrustedPath:
    # Benchmark-only switch for issue #242. Normal builds always retain the
    # evidence path; the trusted baseline skips proof synthesis entirely.
    lemmas = ArithLemmas(ok: false, failReason: "trusted-path profile")
  else:
    lemmas = buildArithLemmas(globals, s)
  result.coreValid = false
  result.decide =
    proc(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
         ctxLen: int, goalTy: Term): ConvResult {.closure.} =
      if addId < 0 or zeroId < 0 or sucId < 0:
        return ConvResult(verdict: cvDeclined)  # no Nat/add in scope: nothing to decide
      when not (ElabProfile and ProfileNatArithTrustedPath):
        if lemmas.ok and not goalTy.isNil and not isEqSpineGoal(a, b, eqId):
          try:
            let r = buildArithEvidence(lemmas, a, b)
            if r.found:
              return ConvResult(verdict: cvDischargedEv, evidence: r.evidence,
                                normalizedShape: r.normalizedShape)
            return ConvResult(verdict: cvDeclined)
          except ExoticArithShape:
            discard  # fall through to the trusted path below
      # Trusted fast path (Experiment 41): normalization decides, and the
      # core re-check is relaxed via extDischarges. Reached when lemma
      # synthesis failed, the goal type is unknown, for Eq-congruence
      # type goals, and for exotic shapes the evidence builder skips.
      if natConv(a, b, zeroId, sucId, addId, eqId):
        ConvResult(verdict: cvDischarged)
      else: ConvResult(verdict: cvDeclined)

proc ext(ctx: Ctx, name: string, ty: Term, qty: Qty = qOmega): Ctx =
  ## Extend the context: every stored type is weakened into the new frame.
  ## (Types are Terms in the frame of the context that stores them; going
  ## under a binder shifts all of them, including the new entry.)
  let w = ctx.mapIt(CtxEntry(name: it.name, ty: weaken(it.ty), qty: it.qty))
  @[CtxEntry(name: name, ty: weaken(ty), qty: qty)] & w

# --- quantity variables (Issue #66) --------------------------------------
#
# Surface `(q x : A)` binds a quantity variable `q`, declaration-scoped
# (first occurrence binds; later occurrences in the same declaration share
# it). Elaboration solves each variable from the use count at its binding
# lambda (see enforceBinderQty); zonkQty substitutes the solution when
# building core terms. A variable never solved (e.g. occurring only in a
# postulate's type) defaults to qOmega.

proc resetQVars(ms: var MetaStore) =
  ## Fresh quantity-variable scope for a top-level declaration.
  ms.qvarNames.clear()
  ms.qvarSols = @[]
  ms.qvarPending.clear()

proc qvarId(ms: var MetaStore, vname: string): int =
  ## Get-or-create the solution index for a quantity variable name.
  if vname in ms.qvarNames: return ms.qvarNames[vname]
  result = ms.qvarSols.len
  ms.qvarNames[vname] = result
  ms.qvarSols.add(QtySol(kind: qsUnknown))

proc qvarIdOpt(ms: MetaStore, vname: string): int =
  ## Solution index, or -1 if the name was never bound (no creation).
  if vname in ms.qvarNames: ms.qvarNames[vname] else: -1

proc solveQVar(ms: var MetaStore, vname: string, q: Quantity, loc: Loc) =
  ## Solve a quantity variable; conflicting solutions are an error.
  traceEvt(tcQty, "qty.solve", vname & " := " & $q)
  let vid = qvarId(ms, vname)
  case ms.qvarSols[vid].kind
  of qsUnknown:
    ms.qvarSols[vid] = QtySol(kind: qsSolved, q: q)
  of qsSolved:
    if ms.qvarSols[vid].q != q:
      raise elabErr(loc, "quantity variable '" & vname &
        "' requires quantity " & $ms.qvarSols[vid].q &
        " here but quantity " & $q & " elsewhere")

proc zonkQty(ms: MetaStore, qty: Qty): Quantity =
  ## Substitute the solution of a quantity variable; unsolved defaults to
  ## qOmega (backward compatible: today's code is all-omega).
  if not qty.isVar: return qty.q
  let vid = qvarIdOpt(ms, qty.vname)
  if vid >= 0 and ms.qvarSols[vid].kind == qsSolved:
    ms.qvarSols[vid].q
  else: qOmega

proc qtyIsLinear(ms: MetaStore, qty: Qty): bool =
  ## Is this binder quantity linear (concrete q1, or a variable solved to q1)?
  ## An unsolved variable defaults to qOmega (see zonkQty), so it is not linear.
  if qty.isVar:
    let vid = qvarIdOpt(ms, qty.vname)
    vid >= 0 and ms.qvarSols[vid].kind == qsSolved and
      ms.qvarSols[vid].q == q1
  else: qty.q == q1

proc flushQvarPending(ms: var MetaStore, vname: string) =
  ## Flush pending erased-arg obligations for a quantity variable
  ## (Issue #66): checkErasedArg records app sites mentioning the variable
  ## while it was unsolved. A q1 solution means the argument would be
  ## silently discarded by the 0-parameter — reject at the app site.
  ## q0/qOmega solutions (or a conflicting-solution error) drop them.
  if vname in ms.qvarPending:
    let pend = ms.qvarPending[vname]
    ms.qvarPending.del(vname)
    let vid = qvarId(ms, vname)
    if pend.len > 0 and ms.qvarSols[vid].kind == qsSolved and
       ms.qvarSols[vid].q == q1:
      raise elabErr(pend[0].loc, "linear variable '" & pend[0].varName &
        "' passed to an erased (quantity-0) parameter" &
        " — it would be silently discarded")

proc enforceQtyCount(q: Quantity, body: Term, loc: Loc, name: string,
                     ms: var MetaStore) =
  ## Enforce a concrete binder quantity against the elaborated `body`
  ## (index 0 = the binder). `body` is zonked first; a body that still
  ## mentions unsolved metas can't be counted reliably (a hole may later
  ## solve to a use) — the post-pass re-checks at the end of the
  ## declaration, when metas are solved or reported.
  if q == qOmega: return
  let zb = zonk(ms, body)
  if hasUnresolvedMetas(zb): return
  let analysis = usageAnalysis(zb)
  let profile = analysis.profile
  case q
  of q0:
    if not satisfiesQuantity(profile, q0):
      raise elabErr(loc, erasedUsageDiagnostic(name, profile,
        analysis.conservative, analysis.reason))
  of q1:
    if not satisfiesQuantity(profile, q1):
      raise elabErr(loc, linearityDiagnostic(name, profile,
        analysis.conservative, analysis.reason))
  of qOmega: discard

proc enforceBinderQty(qty: Qty, body: Term, loc: Loc, name: string,
                      ms: var MetaStore) =
  ## Issue #66: quantity-aware typing judgment for lambdas. Enforce the
  ## binder's quantity against the elaborated body *during* elaboration,
  ## with the binder's source location (rather than only in the post-pass
  ## checkUsage, which reports at the declaration). `body` is the
  ## elaborated lambda body in the extended frame (index 0 = the binder).
  ## Only lambdas: Pi binders are deliberately not enforced here — a
  ## postulate like `Pi (1 ch : Chan s). ...` declares linearity to be
  ## enforced at use sites, and its codomain need not mention the binder.
  ##
  ## Quantity variables (surface `(q x : A)`) are *solved* here instead of
  ## enforced: the use count determines the quantity (0 -> q0, 1 -> q1,
  ## 2+ -> qOmega). A variable occurring at several binders must agree;
  ## conflicting counts are an error. (Checking mode unifies the variable
  ## with the expected Pi's quantity *before* elaborating the body and
  ## continues with the concrete quantity, so a variable reaching this
  ## branch is either unsolved or was solved from a use count — never
  ## silently from an expected type.)
  traceEvt(tcQty, "qty.check",
           name & " :^" & (if qty.isVar: "qvar(" & qty.vname & ")"
                           else: $qty.q))
  if qty.isVar:
    let zb = zonk(ms, body)
    # A body that still mentions unsolved metas can't be counted reliably
    # (a hole may later solve to a use); the post-pass re-checks at the end
    # of the declaration, when metas are solved or reported. The variable
    # then keeps its default (qOmega, see zonkQty).
    if hasUnresolvedMetas(zb): return
    let profile = varUsageProfile(zb)
    let n = usageCountSummary(profile)
    # Issue #371: usage profiles exclude arguments passed to universe-domain
    # parameters. Generated defaults infer q1 only from exactly-once runtime
    # use; user-written quantity variables retain their full rule.
    let inferred = if n == 0: q0
                   elif n == 1: q1
                   else: qOmega
    solveQVar(ms, qty.vname, inferred, loc)
    flushQvarPending(ms, qty.vname)
    return
  enforceQtyCount(qty.q, body, loc, name, ms)

proc reconcileInferredQty(tyPre, tmPre: PreTerm, tmT0, tmTy: Term,
                          ms: var MetaStore) =
  ## Issue #84: reconcile the quantity-first inference with the ascribed
  ## type before either is zonked. Walks four spines in parallel — the
  ## ascribed type (pkPi), the inferred type (tPi), the body surface
  ## (pkLam, for usage-site locations) and the elaborated body (tLam) —
  ## which mirror each other while the walk advances; anything else (arity
  ## or non-quantity mismatch) falls through to the generic conversion
  ## check.
  ## - Ascribed quantity variable: solve it from the inference
  ##   (solveQVar). A variable the body's inference already solved
  ##   (telescope binders share theirs with the body) agrees by
  ##   construction, so this is a no-op; an unsolved one — an unannotated
  ##   binder written only in the ascribed type — is solved positionally
  ##   ("unannotated" means "infer", wherever the binder is written). A
  ##   genuine conflict raises solveQVar's error.
  ## - Ascribed qOmega: never conflicts — it is the "don't care" quantity
  ##   (`A -> B` desugars to an omega Pi). An inferred q0 or q1 is widened to
  ##   qOmega in both the term and inferred type: an implementation that
  ##   ignores or consumes its argument at most once can satisfy an
  ##   unrestricted contract.
  ## - Ascribed explicit 0/1 disagreeing with the inference: an error naming
  ##   the binder and the usage sites that forced the inference — instead
  ##   of the generic conversion "quantity mismatch", whose printed types
  ##   do not even show binder quantities.
  var tp = tyPre
  var tt = tmTy
  var bp = tmPre
  var bt = tmT0
  while tp.kind == pkPi and tt.kind == tPi and
        bp.kind == pkLam and bt.kind == tLam:
    if tp.qty.isVar:
      solveQVar(ms, tp.qty.vname, tt.qty, tp.loc)
    elif tp.qty.q == qOmega:
      if tt.qty in {q0, q1}:
        # A body verified to use its parameter at most once safely
        # implements an unrestricted ascribed function.
        bt.qty = qOmega
        tt.qty = qOmega
    elif tp.qty.q != tt.qty:
      let uses = collectBinderUseLocs(bp.c2, bp)
      let useMsg =
        if uses.len == 0: "the body never uses '" & bp.name & "'"
        else: "the body uses '" & bp.name & "' " & $uses.len & " time(s) at " &
          uses[0 ..< min(uses.len, 5)].mapIt("line " & $it.line &
            ", col " & $it.col).join("; ") &
          (if uses.len > 5: "; and " & $(uses.len - 5) & " more" else: "")
      raise elabErr(tp.loc,
        "quantity mismatch for binder '" & bp.name & "': the ascribed type " &
        "requires quantity " & $tp.qty.q & ", but " & useMsg &
        ", inferring quantity " & $tt.qty &
        " (unannotated binders infer 0 when unused, 1 for exactly-once use " &
        "on every supported path, and \u03c9 otherwise; " &
        "`lam (1 " & bp.name & " : T). \u2026`)")
    tp = tp.c2
    tt = tt.scope.bdy
    bp = bp.c2
    bt = bt.scope.bdy

proc checkErasedArgWalk(t: Term, depth: int, ctx: Ctx, loc: Loc,
                        ms: var MetaStore,
                        pending: var seq[tuple[vname, varName: string, loc: Loc]]) =
  ## Walker for checkErasedArg (Issue #66). Module-level so it can take ms
  ## as a var parameter — a nested proc may not capture it.
  case t.kind
  of tV:
    if t.idx >= depth:
      let e = ctx[t.idx - depth]
      # A variable solved to q1 is linear; an unsolved one defaults to
      # qOmega (see zonkQty) and is not.
      if qtyIsLinear(ms, e.qty):
        raise elabErr(loc, "linear variable '" & e.name &
          "' passed to an erased (quantity-0) parameter" &
          " — it would be silently discarded")
      elif e.qty.isVar:
        let vid = qvarIdOpt(ms, e.qty.vname)
        if vid < 0 or ms.qvarSols[vid].kind == qsUnknown:
          pending.add((e.qty.vname, e.name, loc))
  of tLam, tPi, tSi:
    checkErasedArgWalk(t.scope.bdy, depth + 1, ctx, loc, ms, pending)
  of tApp:
    checkErasedArgWalk(t.fn, depth, ctx, loc, ms, pending)
    checkErasedArgWalk(t.arg, depth, ctx, loc, ms, pending)
  of tPair:
    checkErasedArgWalk(t.pFst, depth, ctx, loc, ms, pending)
    checkErasedArgWalk(t.pSnd, depth, ctx, loc, ms, pending)
    checkErasedArgWalk(t.pScope.bdy, depth + 1, ctx, loc, ms, pending)
  of tFst, tSnd, tAbsurd:
    checkErasedArgWalk(t.sub, depth, ctx, loc, ms, pending)
  of tLet:
    checkErasedArgWalk(t.letVal, depth, ctx, loc, ms, pending)
    checkErasedArgWalk(t.letScope.bdy, depth + 1, ctx, loc, ms, pending)
  of tPrim:
    discard
  of tR, tC, tType, tMeta, tInt, tNatLit, tNatSing:
    discard

proc checkErasedArgHostWalk(t: Term, ms: MetaStore, seen: var HashSet[string]) =
  ## Issue #519: collect host-bound postulates mentioned in an erased
  ## argument. Postulate references are tR nodes with refIsDefn == false
  ## (newPostulateRef); defs and eliminators have refIsDefn == true.
  ## ms.refNames maps refId -> surface name (populated at registration).
  case t.kind
  of tR:
    if not t.refIsDefn and t.refId in ms.refNames:
      let nm = ms.refNames[t.refId]
      if nm in ms.hostPostulates: seen.incl(nm)
  of tV:
    discard
  of tLam, tPi, tSi:
    # Unlike the #66 variable-use walk (domains are types, checked in the
    # all-0 context), a host-boundary mention anywhere in the argument —
    # including a domain annotation — counts.
    checkErasedArgHostWalk(t.dom, ms, seen)
    checkErasedArgHostWalk(t.scope.bdy, ms, seen)
  of tApp:
    checkErasedArgHostWalk(t.fn, ms, seen)
    checkErasedArgHostWalk(t.arg, ms, seen)
  of tPair:
    checkErasedArgHostWalk(t.pFst, ms, seen)
    checkErasedArgHostWalk(t.pSnd, ms, seen)
    checkErasedArgHostWalk(t.pScope.bdy, ms, seen)
  of tFst, tSnd, tAbsurd:
    checkErasedArgHostWalk(t.sub, ms, seen)
  of tLet:
    checkErasedArgHostWalk(t.letVal, ms, seen)
    checkErasedArgHostWalk(t.letScope.bdy, ms, seen)
  of tPrim:
    discard
  of tC, tType, tMeta, tInt, tNatLit, tNatSing:
    discard

proc checkErasedArg(arg: Term, ctx: Ctx, loc: Loc, ms: var MetaStore) =
  ## Issue #66: application-site quantity enforcement. When the Pi binder
  ## being applied has quantity q0, the argument is checked for free uses
  ## of q1-bound (linear) variables: a 0-parameter cannot consume them, so
  ## passing one would silently discard it. Mirrors countVarUses's
  ## discipline — binder domains and type annotations are types (checked
  ## in the all-0 context), so mentions there are 0-uses, not violations.
  ##
  ## A variable whose quantity variable is still unsolved can't be decided
  ## here: the obligation is recorded in ms.qvarPending and re-checked by
  ## enforceBinderQty when the variable is solved (a q1 solution rejects).
  let za = zonk(ms, arg)
  if hasUnresolvedMetas(za): return  # a hole may later solve to anything
  var pending: seq[tuple[vname, varName: string, loc: Loc]] = @[]
  checkErasedArgWalk(za, 0, ctx, loc, ms, pending)
  for p in pending:
    ms.qvarPending.mgetOrPut(p.vname, @[]).add((p.varName, p.loc))
  # Issue #519: warn loudly when the erased argument mentions a host-bound
  # postulate — the argument is erased at compile time, so the host call
  # never runs. Semantically legal, but almost certainly not what a Nim
  # programmer meant ("I called something here; why didn't it happen?").
  if ms.hostPostulates.len > 0:
    var seen = initHashSet[string]()
    checkErasedArgHostWalk(za, ms, seen)
    if seen.len > 0:
      let names = sorted(toSeq(seen)).mapIt("'" & it & "'").join(", ")
      let w = (loc, "host-bound postulate " & names &
        " used inside an erased (quantity-0) argument: the argument is " &
        "erased at compile time, so this host call will NEVER run. If the " &
        "effect must happen, evaluate the call outside the erased position " &
        "first (e.g. bind it with `let`), or change the parameter to " &
        "quantity 1/\u03c9.")
      if w notin ms.elabWarnings: ms.elabWarnings.add(w)

proc resolveVar(ctx: Ctx, globals: Globals, name: string,
                loc: Loc, ab: Ability,
                ms: var MetaStore): tuple[tm, ty: Term] =
  for i, e in ctx:
    if e.name == name: return (vv(i), e.ty)
  # Experiment 11: primitive Int operations
  if name in ["addInt", "subInt", "mulInt"] and "Int" in globals:
    let intTy = globals["Int"].tm
    # Issue #177: primops are pure operators; peg at the ambient like a lambda.
    let opTy = tmPi(intTy, "_", tmPi(intTy, "_", intTy, peg = ab), peg = ab)
    let op = case name
      of "addInt": opAdd
      of "subInt": opSub
      else: opMul
    return (tmPrim(op, opTy), opTy)
  if name in globals:
    let g = globals[name]
    if g.isIface:
      raise elabErr(loc, "interface '" & name & "' is not a term")
    if g.cmdIface != "":
      # Issue #177, Command rule: `c : A -> B in I` used under ambient
      # `ab` requires `I` in `ab`; the operator type is pegged at `ab`.
      case abMemberAb(g.cmdIface, ab)
      of amYes:
        if g.ty.kind != tPi:
          raise elabErr(loc, "command '" & name & "' has a non-function type")
        return (g.tm, setPeg(g.ty, ab))
      of amNo:
        raise elabErr(loc, "command '" & name & "' requires interface '" &
          g.cmdIface & "' but the ambient ability is " & $ab)
      of amStuck:
        raise elabErr(loc, "command '" & name & "' requires interface '" &
          g.cmdIface & "', but the ambient ability is not yet known " &
          "(stuck on " & $ab & ")")
    # Ordinary global: the signature's peg must be compatible with the
    # ambient. No freshening: ability variables are never solved, so the
    # stored type is returned unchanged.
    checkPeg(g.peg, ab, loc)
    return (g.tm, g.ty)
  raise elabErr(loc, "unbound variable '" & name & "'")

proc headTy(ms: MetaStore, t: Term): Term  # forward (mutual with fireRedTerm)

proc fireRedTerm(ms: MetaStore, rule: RedRule, args: seq[Term]): Term =
  ## Term-level mirror of core fireRed (eponym_init): one head-iota step for
  ## an eliminator RedRef. `args` is the application spine, outermost-first,
  ## with args.len == rule.nargs; args[0] is the scrutinee (last applied).
  ## Returns nil when the rule is stuck (scrutinee not constructor-headed),
  ## in which case the application stays neutral.
  ## Issue #88: headTy must see through eliminator reduction so that types
  ## computed by elimination (e.g. `mapCont U0 A B`) expose their Pi head.
  let scrut = headTy(ms, zonk(ms, args[0]))
  var sargs: seq[Term] = @[]
  var sf = scrut
  while sf.kind == tApp:
    sargs.add(sf.arg)
    sf = sf.fn
  if sf.kind != tR or sf.refId notin rule.cases:
    return nil
  # constructor args, application order, skipping the already-bound params
  # (Experiment 5: params are elim variables, not fresh ctor variables)
  var cargs: seq[Term] = @[]
  for i in rule.nParams ..< sargs.len:
    cargs.add(sargs[sargs.len - 1 - i])
  for ca in cargs:
    if ca.kind in {tFst, tSnd, tAbsurd}:
      return nil  # the core stays neutral on projected scrutinee args
  # substSpine spine, innermost-first: reversed ctor args, then reversed
  # elim args (excluding the scrutinee) — the same order as core fireRed
  var spine: seq[Term] = @[]
  for i in countdown(cargs.high, 0):
    spine.add(zonk(ms, cargs[i]))
  for i in 1 .. args.high:
    spine.add(zonk(ms, args[i]))
  substSpine(rule.cases[sf.refId], spine)

proc headTy(ms: MetaStore, t: Term): Term =
  ## Head-normalize a type for the elaborator: zonk, unfold definitions,
  ## head-beta, head-iota for constructor-headed eliminator redexes
  ## (Issue #88: types computed by elimination must expose their head).
  ## Purely syntactic; the core's eval is never involved.
  var cur = zonk(ms, t)
  while true:
    case cur.kind
    of tApp:
      # Flatten the spine to expose the head: firing iota needs the whole
      # argument list (nargs check + scrutinee), which the old one-argument
      # recursion could never see.
      var args: seq[Term] = @[]
      var f = cur
      while f.kind == tApp:
        args.add(f.arg)
        f = f.fn
      let fh = headTy(ms, f)
      if fh.kind == tLam and args.len >= 1:
        var r = zonk(ms, subst(fh.scope.bdy, 0, args[^1]))
        for i in countdown(args.high - 1, 0):
          r = tmApp(r, args[i])
        cur = r
      elif fh.kind == tR and not fh.refVal.isNil and
           fh.refVal.whnf.kind == wRed and
           args.len == fh.refVal.whnf.rule.nargs:
        let inst = fireRedTerm(ms, fh.refVal.whnf.rule, args)
        if inst.isNil:
          var r = fh
          for i in countdown(args.high, 0):
            r = tmApp(r, zonk(ms, args[i]))
          return r
        cur = zonk(ms, inst)
      else:
        var r = fh
        for i in countdown(args.high, 0):
          r = tmApp(r, zonk(ms, args[i]))
        return r
    of tR:
      if not cur.refVal.isNil and cur.refVal.whnf.kind == wRed:
        # Eliminator reference: newRedRef sets refVal.syn to the ref itself,
        # so unfolding would loop forever (this hung #88's use sites).
        # A bare RedRef is neutral for headTy; iota fires in the tApp case.
        return cur
      if cur.refIsDefn and not cur.refVal.isNil:
        cur = zonk(ms, cur.refVal.syn)
      else:
        return cur
    else:
      return cur

proc ensurePi(ms: var MetaStore, loc: Loc, t: Term,
              ctxLen: int, ab: Ability): tuple[dom, codBdy: Term, impl: bool,
              adv: string, qty: Quantity, peg: Ability] =
  ## t's head must be a Pi; a metavariable head is unified with a fresh
  ## (explicit) Pi. Returns dom, the codomain body (in the extended frame),
  ## the binder's quantity (Issue #66: part of the Pi type), and the
  ## operator peg (Issue #177). A Pi invented for a meta head is pegged at
  ## the ambient ability, like a lambda.
  let h = headTy(ms, t)
  if h.kind == tPi:
    return (h.dom, h.scope.bdy, h.impl, h.scope.adv, h.qty, h.peg)
  if h.kind == tMeta:
    let dom = freshMeta(ms, tmC(cStar), ctxLen, 0, loc)
    let cod = freshMeta(ms, tmC(cStar), ctxLen, 1, loc)
    unifyElab(ms, h, tmPi(dom, "x", cod, peg = ab), loc)
    return (dom, cod, false, "x", qOmega, ab)
  raise elabErr(loc, "expected a function type")

proc ensureSi(ms: var MetaStore, loc: Loc, t: Term,
              ctxLen: int): tuple[dom, codBdy: Term, adv: string] =
  ## t's head must be a Sigma; a metavariable head is unified with a fresh one.
  let h = headTy(ms, t)
  if h.kind == tSi:
    return (h.dom, h.scope.bdy, h.scope.adv)
  if h.kind == tMeta:
    let dom = freshMeta(ms, tmC(cStar), ctxLen, 0, loc)
    let cod = freshMeta(ms, tmC(cStar), ctxLen, 1, loc)
    unifyElab(ms, h, tmSi(dom, "_", cod), loc)
    return (dom, cod, "_")
  raise elabErr(loc, "expected a Sigma type")

proc insertImplicits(pre: PreTerm, tm, ty: Term, ctxLen: int,
                     ms: var MetaStore,
                     expTy: Term = nil): tuple[tm, ty: Term] =
  ## While the type's head is an implicit Pi, apply a fresh
  ## metavariable -- unless the expected type's head is also
  ## an implicit Pi (#581: a method variable whose type leads
  ## with an implicit field binder, passed to a recursive
  ## eliminator call at that same method type, must keep its
  ## binder; inserting a meta there mismatches the expected
  ## implicit Pi).
  var f = tm
  var fty = ty
  var inserted = 0
  var h = headTy(ms, fty)
  if not expTy.isNil and h.kind == tPi and h.impl:
    # headTy on the expected type only when the inferred
    # type actually leads with an implicit Pi: this runs on
    # every check-mode fallback (macro VM iteration budget).
    let eh = headTy(ms, expTy)
    if eh.kind == tPi and eh.impl:
      # Both sides keep the implicit binder; conversion
      # compares the full Pi types.
      return (tm, ty)
  while true:
    if h.kind == tPi and h.impl:
      let m = freshMeta(ms, h.dom, ctxLen, 0, pre.loc)
      f = tmApp(f, m)
      fty = subst(h.scope.bdy, 0, m)
      inc inserted
      h = headTy(ms, fty)
    else:
      break
  if inserted > 0:
    # Issue #83: only insertions are events; a no-op walk is not interesting.
    traceEvt(tcImplicit, "implicit.insert",
             $inserted & " for " & $pre.kind & " @" &
             $pre.loc.line & ":" & $pre.loc.col)
  (f, fty)

type MetaSnapshot = object
  ## The mutable elaboration state a trial check may disturb (Issue #201).
  entries: Table[int, MetaEntry]
  nextId: int
  holesLen: int
  namedHoles: Table[string, NamedHoleEntry]
  qvarNames: Table[string, int]
  qvarSols: seq[QtySol]
  qvarPending: Table[string, seq[tuple[varName: string, loc: Loc]]]
  extDischarges: int
  deferred: seq[DeferredGoal]
  warningsLen: int
  abNext: int

proc snapshotMeta(ms: MetaStore): MetaSnapshot =
  ## Capture the mutable state. The qvarPending table is deep-copied: a
  ## shallow table copy would share the pending-entry seqs, so a trial
  ## append would leak into the snapshot.
  var pending = initTable[string, seq[tuple[varName: string, loc: Loc]]]()
  for k, v in ms.qvarPending: pending[k] = @v
  MetaSnapshot(entries: ms.entries, nextId: ms.nextId, holesLen: ms.holes.len,
               namedHoles: ms.namedHoles,
               qvarNames: ms.qvarNames, qvarSols: ms.qvarSols,
               qvarPending: pending, extDischarges: ms.extDischarges,
               deferred: ms.deferred, warningsLen: ms.elabWarnings.len,
               abNext: ms.abNext)

proc restoreMeta(ms: var MetaStore, snap: MetaSnapshot) =
  ## Roll back to a snapshot. Abandoned trial metas vanish (their ids are
  ## recycled via nextId) so they can never surface as spurious
  ## "unsolved metavariable" errors; trial hole records are truncated.
  ## Deferred goals and warnings from the abandoned attempt are dropped
  ## too, so they cannot surface at declaration-final flush.
  ms.entries = snap.entries
  ms.nextId = snap.nextId
  ms.holes.setLen(snap.holesLen)
  ms.namedHoles = snap.namedHoles
  ms.qvarNames = snap.qvarNames
  ms.qvarSols = snap.qvarSols
  ms.qvarPending = snap.qvarPending
  ms.extDischarges = snap.extDischarges
  ms.deferred = snap.deferred
  ms.elabWarnings.setLen(snap.warningsLen)
  ms.abNext = snap.abNext

proc inferTm*(pre: PreTerm, ctx: Ctx, globals: Globals,
              ms: var MetaStore, supply: var Supply,
              ab: Ability): tuple[tm, ty: Term]
proc checkTm(pre: PreTerm, ctx: Ctx, globals: Globals,
             ms: var MetaStore, supply: var Supply, expTy: Term,
             ab: Ability, expLoc: Loc = noLoc): Term
proc mkNatLit(n: int, loc: Loc): Term

proc inferTm*(pre: PreTerm, ctx: Ctx, globals: Globals,
              ms: var MetaStore, supply: var Supply,
              ab: Ability): tuple[tm, ty: Term] =
  profilePhase(epInfer):
      ## Synthesis mode.
      traceGuard(tcInfer, "infer",
                 $pre.kind & " @" & $pre.loc.line & ":" & $pre.loc.col)
      case pre.kind
      of pkVar:
        # Issue #201: no eager implicit insertion here. A bare variable
        # keeps its implicit Pis; application sites (pkApp) resolve them
        # against each argument (explicit when it checks, inserted when
        # not), and checkTm's fallthrough inserts before converting.
        resolveVar(ctx, globals, pre.name, pre.loc, ab, ms)
      of pkUniv: (tmC(cStar), tmC(cStar))
      of pkUnivN:
        # Issue #52: `Type l : Type (l+1)` (the core rule, eponym_init.infer).
        (tmType(pre.intVal), tmType(pre.intVal + 1))
      of pkUnitTy: (tmC(cOne), tmC(cStar))
      of pkUnitV: (tmC(cVoid), tmC(cOne))
      of pkEmptyTy: (tmC(cZero), tmC(cStar))
      of pkHole:
        var tyM, holeTm: Term
        if pre.holeName != "" and pre.holeName in ms.namedHoles:
          let named = ms.namedHoles[pre.holeName]
          var sameContext = ctx.len == named.ctxLen
          if sameContext:
            for i, e in ctx:
              if e.name != named.ctxNames[i]: sameContext = false
          if not sameContext:
            raise elabErr(pre.loc, "named hole ?" & pre.holeName &
              " is reused in a different context")
          tyM = tmMeta(named.tyMetaId, identitySpine(named.ctxLen, 0))
          holeTm = tmMeta(named.termMetaId, identitySpine(named.ctxLen, 0))
        else:
          tyM = freshMeta(ms, tmC(cStar), ctx.len, 0, pre.loc)
          holeTm = freshMeta(ms, tyM, ctx.len, 0, pre.loc)
          if pre.holeName != "":
            ms.namedHoles[pre.holeName] = NamedHoleEntry(
              termMetaId: holeTm.metaId, tyMetaId: tyM.metaId, ctxLen: ctx.len,
              ctxNames: ctx.mapIt(it.name))
        # Issue #58: record the hole for LSP hover — goal type + binder context.
        var hctx: seq[HoleContextBinder] = @[]
        for e in ctx:
          hctx.add(HoleContextBinder(name: e.name, ty: e.ty, qty: e.qty))
        ms.holes.add(HoleInfo(holeLoc: pre.loc, holeName: pre.holeName,
                              holeTerm: holeTm, holeGoal: tyM, holeCtx: hctx,
                              holeAb: ab))  # Issue #177
        (holeTm, tyM)
      of pkDiscard:
        raise elabErr(pre.loc, "'_' is a discard pattern/binder, not a term; use '?' for a hole")
      of pkInt:
        # Issue #470: integer literal with unknown expected type defaults
        # to Nat (one default; check mode already tries Nat first and
        # widens eagerly to Nat against unsolved metas). Requires 'Nat'
        # in scope; mkNatLit rejects negative literals.
        if "Nat" notin globals:
          raise elabErr(pre.loc, "integer literal requires 'data Nat'")
        (mkNatLit(pre.intVal, pre.loc), globals["Nat"].tm)
      of pkPi:
        let d = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
        let c = checkTm(pre.c2, ctx.ext(pre.name, d, pre.qty), globals, ms, supply, tmC(cStar), ab)
        # Issue #52: Pi formation takes the max of the domain/codomain
        # universe levels (the core rule); internally generated legacy-universe terms
        # contribute level 0.
        let lvl = max(univLevelOfTy(supply, ms, d, ctx),
                      univLevelOfTy(supply, ms, c, ctx.ext(pre.name, d, pre.qty)))
        (tmPi(d, pre.name, c, pre.impl, pre.erased, zonkQty(ms, pre.qty), ab), tmType(lvl))
      of pkSigma:
        let d = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
        let c = checkTm(pre.c2, ctx.ext(pre.name, d), globals, ms, supply, tmC(cStar), ab)
        # Issue #52: Sigma formation takes the max of the domain/codomain
        # universe levels (the core rule), like Pi.
        let lvl = max(univLevelOfTy(supply, ms, d, ctx),
                      univLevelOfTy(supply, ms, c, ctx.ext(pre.name, d)))
        (tmSi(d, pre.name, c), tmType(lvl))
      of pkLam:
        let d =
          if pre.c1.isNil: freshMeta(ms, tmC(cStar), ctx.len, 0, pre.loc)
          else: checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
        let (b, bty) = inferTm(pre.c2, ctx.ext(pre.name, d, pre.qty), globals, ms, supply, ab)
        enforceBinderQty(pre.qty, b, pre.loc, pre.name, ms)  # Issue #66
        # zonkQty after enforcement: a variable is solved by now (or defaults).
        let bq = zonkQty(ms, pre.qty)
        (tmLam(d, pre.name, b, pre.impl, pre.erased, bq, ab), tmPi(d, pre.name, bty, pre.impl, pre.erased, bq, ab))
      of pkApp:
        var (f, fty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
        # Issue #201: leading `{ }` implicit binders accept explicit
        # positional arguments. Resolve them against this argument one at
        # a time: if the argument checks against an implicit domain it is
        # consumed explicitly (no insertion); otherwise a fresh meta is
        # inserted for that binder and the argument is retried against the
        # next binder. A failed trial is rolled back so insertion (and the
        # eventual real check) sees clean state; genuine argument errors
        # resurface when the argument is checked against the next binder.
        var a: Term = nil
        var aPeg: Ability = ab
        var consumed = false
        while not consumed:
          let h = headTy(ms, fty)
          if h.kind != tPi or not h.impl: break
          let snap = snapshotMeta(ms)
          var ok = false
          try:
            a = checkTm(pre.c2, ctx, globals, ms, supply, h.dom, ab)
            ok = true
          except ElabError:
            restoreMeta(ms, snap)
          if ok:
            aPeg = h.peg
            if h.qty == q0:
              checkErasedArg(a, ctx, pre.loc, ms)  # Issue #66
            f = tmApp(f, a)
            fty = subst(h.scope.bdy, 0, a)
            consumed = true
          else:
            let m = freshMeta(ms, h.dom, ctx.len, 0, pre.loc)
            f = tmApp(f, m)
            fty = subst(h.scope.bdy, 0, m)
        if consumed:
          # Issue #177, App rule: the operator's peg must be compatible
          # with the ambient (pure predicate).
          checkPeg(aPeg, ab, pre.loc)
          (f, fty)
        else:
          let (dom, codBdy, impl, _, qty, fpeg) = ensurePi(ms, pre.loc, fty, ctx.len, ab)
          if impl:
            raise elabErr(pre.loc,
              "cannot apply explicitly to an implicit argument")
          # Issue #177, App rule: the operator's peg must be compatible
          # with the ambient (pure predicate).
          checkPeg(fpeg, ab, pre.loc)
          let a2 = checkTm(pre.c2, ctx, globals, ms, supply, dom, ab)
          if qty == q0:
            checkErasedArg(a2, ctx, pre.loc, ms)  # Issue #66: no linear var into 0-param
          (tmApp(f, a2), subst(codBdy, 0, a2))
      of pkPair:
        # Non-dependent Sigma with metavariable components (as the core's cPair).
        let aM = freshMeta(ms, tmC(cStar), ctx.len, 0, pre.loc)
        let bM = freshMeta(ms, tmC(cStar), ctx.len, 0, pre.loc)
        let a = checkTm(pre.c1, ctx, globals, ms, supply, aM, ab)
        let b = checkTm(pre.c2, ctx, globals, ms, supply, bM, ab)
        (tmPair(a, b, "_", weaken(bM)), tmSi(aM, "_", weaken(bM)))
      of pkFst:
        let (p, pty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
        let (dom, _, _) = ensureSi(ms, pre.loc, pty, ctx.len)
        (tmFst(p), dom)
      of pkSnd:
        let (p, pty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
        let (_, codBdy, _) = ensureSi(ms, pre.loc, pty, ctx.len)
        (tmSnd(p), subst(codBdy, 0, tmFst(p)))
      of pkProj:
        # Issue #37: `e.f` — resolve against the record table via the
        # un-unfolded head of the scrutinee's type.
        let (p, pty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
        var head = pty
        while head.kind == tApp: head = head.fn
        let rname =
          if head.kind == tR and ms.refNames.hasKey(head.refId):
            ms.refNames[head.refId]
          else: ""
        if rname == "" or not ms.recordFields.hasKey(rname):
          raise elabErr(pre.loc, "projection '." & pre.name &
            "' on non-record type")
        let pname = rname & "." & pre.name
        if pname notin globals:
          raise elabErr(pre.loc, "record '" & rname & "' has no field '" &
            pre.name & "'")
        let ge = globals[pname]
        let (dom, pcodBdy, _, _, _, fpeg) = ensurePi(ms, pre.loc, ge.ty,
                                                    ctx.len, ab)
        discard convElab(ms, supply, pty, dom, pre.loc, ctx, globals,
                         tmC(cStar))
        checkPeg(fpeg, ab, pre.loc)
        (tmApp(ge.tm, p), subst(pcodBdy, 0, p))
      of pkLet:
        let (v, vty) =
          if pre.c1.isNil: inferTm(pre.c2, ctx, globals, ms, supply, ab)
          elif sharesQtyVar(pre.c1, pre.c2):
            # Issue #66/#84: quantity variables in the annotation are solved
            # from the value (shared variable names); infer the value first,
            # then elaborate the annotation. With disjoint variables there
            # is nothing to solve, so keep the normal order.
            let (vi, vtyi) = inferTm(pre.c2, ctx, globals, ms, supply, ab)
            let aty = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
            discard convElab(ms, supply, vtyi, aty, pre.loc, ctx, globals, tmC(cStar))
            (vi, aty)
          else:
            let aty = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
            (checkTm(pre.c2, ctx, globals, ms, supply, aty, ab), aty)
        let (b, bty) = inferTm(pre.c3, ctx.ext(pre.name, vty), globals, ms, supply, ab)
        (tmLet(v, vty, pre.name, b), subst(bty, 0, v))
      of pkAnn:
        if sharesQtyVar(pre.c2, pre.c1):
          # Issue #66/#84: as for pkLet above — infer the term first so
          # quantity variables shared with the ascribed type are solved
          # before it elaborates.
          let (t, tty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
          let ty = checkTm(pre.c2, ctx, globals, ms, supply, tmC(cStar), ab)
          # Issue #46: the expected type is the elaboration of pre.c2, so its
          # source location is the expected-type origin for the error message.
          discard convElab(ms, supply, tty, ty, pre.loc, ctx, globals, tmC(cStar), pre.c2.loc)
          (t, ty)
        else:
          let ty = checkTm(pre.c2, ctx, globals, ms, supply, tmC(cStar), ab)
          (checkTm(pre.c1, ctx, globals, ms, supply, ty, ab), ty)
      of pkBy:
        raise elabErr(pre.loc, "'by' tactic requires an expected type (use in checking mode)")

proc mkNatLit(n: int, loc: Loc): Term =
  ## Build a primitive Nat literal tNatLit(n) for integer literal n
  ## (Issue #93). O(1): no suc^n(zero) chain is constructed. The literal
  ## is definitionally equal to suc^n(zero); conversion against
  ## hand-written suc-chains is handled by defaultConv's expansion
  ## fallback below. Requires 'Nat' in scope (checked by the caller).
  if n < 0:
    raise elabErr(loc, "negative integer literal in Nat position")
  tmNatLit(n)

proc checkTm(pre: PreTerm, ctx: Ctx, globals: Globals,
             ms: var MetaStore, supply: var Supply, expTy: Term,
             ab: Ability, expLoc: Loc = noLoc): Term =
  profilePhase(epCheck):
      ## Checking mode against an expected type.
      ## Issue #46: expLoc is the source location where expTy was written,
      ## when known (noLoc = unknown). It is threaded to convElab so a
      ## conversion failure names both program points; recursive calls
      ## propagate it unless a nearer ascription supplies a better origin.
      traceGuard(tcCheck, "check",
                 $pre.kind & " <= " & $expTy.kind &
                 " @" & $pre.loc.line & ":" & $pre.loc.col)
      case pre.kind
      of pkInt:
        # Literal overloading: integer literal adapts to expected type.
        # Try Nat (inductive) first, then primitive Int.
        # Issue #74: a Nat literal's *inferred* type is the singleton
        # tNatSing(n); check-mode subsumption (defaultConv) widens it to
        # Nat on demand, or matches it against a singleton exactly.
        # In type position (expected ?), the literal *is* the singleton
        # type (Scala 3 literal-type style): `def f : (d : 2) -> Nat`.
        # mkNatLit builds the O(1) primitive tNatLit; no manual reification needed.
        block:
          # Debug
          # echo "pkInt in checkTm, intVal=", pre.intVal
          var done = false
          var resTm: Term = nil
          if expTy.kind == tC and expTy.c == cStar and "Nat" in globals:
            if pre.intVal < 0:
              raise elabErr(pre.loc, "negative integer literal in Nat position")
            resTm = tmNatSing(pre.intVal)
            done = true
          if "Nat" in globals and not done:
            try:
              let natTm = mkNatLit(pre.intVal, pre.loc)
              # Issue #74: the literal's inferred type is the singleton
              # tNatSing(n) — except when the expected type still has
              # unsolved metas (infer-mode positions, e.g. pair
              # components checked against fresh metas): there we widen
              # eagerly to Nat, preserving the old behavior and the
              # P2c compositionality contract. Precision applies when
              # the expected type is known.
              let infTy =
                if findUnsolved(ms, zonk(ms, expTy)).found: globals["Nat"].tm
                else: tmNatSing(pre.intVal)
              discard convElab(ms, supply, infTy, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
              resTm = natTm
              done = true
            except ElabError as e:
              # Issue #74: keep the Nat-path error: when the expected type
              # is Nat-like (a singleton or Nat itself), the mismatch (e.g.
              # "inferred type 3 does not match expected type 2") is the
              # honest message — the Int fallback below would otherwise
              # claim Nat is missing when it is not.
              if "Int" notin globals:
                raise e
              # else: fall through to the Int attempt; if that also fails
              # its error is raised, otherwise the Nat error is moot.
              try:
                let intTy = globals["Int"].tm
                discard convElab(ms, supply, intTy, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
                resTm = tmInt(pre.intVal)
                done = true
              except ElabError:
                raise e
          if not done:
            if "Int" notin globals:
              raise elabErr(pre.loc, "integer literal requires 'postulate Int : Univ' or 'data Nat'")
            let intTy = globals["Int"].tm
            discard convElab(ms, supply, intTy, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
            resTm = tmInt(pre.intVal)
          resTm
      of pkLam:
        let (dom, codBdy, _, _, piQty, _) = ensurePi(ms, pre.loc, expTy, ctx.len, ab)
        let d =
          if pre.c1.isNil: dom
          else:
            let ad = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
            # Issue #88: ascribed domains are checked by conversion, not
            # syntactic unification. unifyElab cannot see through definitions
            # (unifyHead deliberately does no delta-unfolding), so an
            # ascription that is definitionally equal to the expected domain
            # — e.g. a concrete Pi against a motive-computed `mapCont U0 A B`
            # (delta + iota away) — was wrongly rejected with
            # "cannot unify tPi with tApp". convElab compares up to full
            # reduction via the kernel evaluator and falls back to unification
            # while metas remain unsolved, so meta-solving behavior here is
            # unchanged.
            discard convElab(ms, supply, ad, dom, pre.loc, ctx, globals,
                             tmC(cStar), pre.loc)
            ad
        # Issue #66: subject-side quantity tracking (Γ ⊢ t :^q A). Reconcile
        # the lambda's binder quantity with the expected Pi's before
        # elaborating the body:
        # - quantity variable: solve from the expected type (conflicting
        #   solutions are an error); the body is then checked under it.
        # - concrete and equal: fine.
        # - concrete qOmega: the surface has no explicit-omega annotation, so
        #   this means "unannotated" — inherit the expected quantity (the
        #   Idris 2 behaviour for unannotated binders in checking mode).
        # - concrete and different: an elaboration error.
        var bQty: Qty
        if pre.qty.isVar:
          solveQVar(ms, pre.qty.vname, piQty, pre.loc)
          flushQvarPending(ms, pre.qty.vname)
          bQty = toQty(piQty)
        elif pre.qty.q == piQty or pre.qty.q == qOmega:
          bQty = toQty(if pre.qty.q == piQty: pre.qty.q else: piQty)
        else:
          raise elabErr(pre.loc, "lambda binder quantity " & $pre.qty.q &
            " does not match the expected quantity " & $piQty &
            " from the function type")
        let b = checkTm(pre.c2, ctx.ext(pre.name, d, bQty), globals, ms, supply, codBdy, ab, expLoc)
        enforceBinderQty(bQty, b, pre.loc, pre.name, ms)  # Issue #66
        # DEBUG
        # echo "DEBUG checkTm pkLam: pre.qty=", pre.qty, " name=", pre.name
        tmLam(d, pre.name, b, pre.impl, pre.erased, zonkQty(ms, bQty), ab)
      of pkPair:
        let h = headTy(ms, expTy)
        if h.kind == tSi:
          let a = checkTm(pre.c1, ctx, globals, ms, supply, h.dom, ab, expLoc)
          let b = checkTm(pre.c2, ctx, globals, ms, supply, subst(h.scope.bdy, 0, a), ab, expLoc)
          tmPair(a, b, h.scope.adv, h.scope.bdy)
        elif h.kind == tMeta:
          let (dom, codBdy, adv) = ensureSi(ms, pre.loc, expTy, ctx.len)
          let a = checkTm(pre.c1, ctx, globals, ms, supply, dom, ab, expLoc)
          let b = checkTm(pre.c2, ctx, globals, ms, supply, subst(codBdy, 0, a), ab, expLoc)
          tmPair(a, b, adv, codBdy)
        else:
          raise elabErr(pre.loc, "pair " & $pre &
            " checked against a non-Sigma type")
      of pkLet:
        if pre.c1.isNil:
          let (v, vty) = inferTm(pre.c2, ctx, globals, ms, supply, ab)
          let (b, bty) = inferTm(pre.c3, ctx.ext(pre.name, vty), globals, ms, supply, ab)
          try:
            unifyElab(ms, subst(bty, 0, v), expTy, pre.loc)
          except ElabError as e:
            let note = litNatVsIntNote(ms, globals, v, vty, expTy)
            if note != "": e.msg = e.msg & note
            raise e
          tmLet(v, vty, pre.name, b)
        elif sharesQtyVar(pre.c1, pre.c2):
          # Issue #66/#84: quantity variables shared with the annotation
          # are solved from the value; infer the value first.
          let (v, vty) = inferTm(pre.c2, ctx, globals, ms, supply, ab)
          let aty = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
          discard convElab(ms, supply, vty, aty, pre.loc, ctx, globals, tmC(cStar), pre.c1.loc)
          let (b, bty) = inferTm(pre.c3, ctx.ext(pre.name, aty), globals, ms, supply, ab)
          unifyElab(ms, subst(bty, 0, v), expTy, pre.loc)
          tmLet(v, aty, pre.name, b)
        else:
          let aty = checkTm(pre.c1, ctx, globals, ms, supply, tmC(cStar), ab)
          let v = checkTm(pre.c2, ctx, globals, ms, supply, aty, ab, pre.c1.loc)
          let (b, bty) = inferTm(pre.c3, ctx.ext(pre.name, aty), globals, ms, supply, ab)
          unifyElab(ms, subst(bty, 0, v), expTy, pre.loc)
          tmLet(v, aty, pre.name, b)
      of pkAnn:
        if sharesQtyVar(pre.c2, pre.c1):
          # Issue #66/#84: as for pkLet above — infer the term first so
          # quantity variables shared with the ascribed type are solved
          # before it elaborates.
          let (t, tty) = inferTm(pre.c1, ctx, globals, ms, supply, ab)
          let ty = checkTm(pre.c2, ctx, globals, ms, supply, tmC(cStar), ab)
          # Issue #46: the expected type is the elaboration of pre.c2, so its
          # source location is the expected-type origin for the error message.
          discard convElab(ms, supply, tty, ty, pre.loc, ctx, globals, tmC(cStar), pre.c2.loc)
          unifyElab(ms, ty, expTy, pre.loc)
          t
        else:
          let ty = checkTm(pre.c2, ctx, globals, ms, supply, tmC(cStar), ab)
          let t = checkTm(pre.c1, ctx, globals, ms, supply, ty, ab, pre.c2.loc)
          unifyElab(ms, ty, expTy, pre.loc)
          t
      of pkBy:
        # Experiment 6: run a built-in tactic against the expected type.
        # (Custom tactic registration removed; built-ins are sufficient
        # for the macro embedding path.)
        case pre.name
        of "refl": tacRefl(expTy, ctx, globals, ms, supply, pre.loc)
        of "assumption": tacAssumption(expTy, ctx, globals, ms, supply, pre.loc)
        of "arith":
          # Experiment 41: run the refl tactic with the Nat arithmetic
          # decision procedure installed for the dynamic extent of the
          # tactic *and* the subsequent inferred-vs-expected check — both
          # raise conversion goals through convElab, so both see the handler.
          withConvHandler(ms, natArithHandler(globals, supply),
            tacRefl(expTy, ctx, globals, ms, supply, pre.loc))
        else: raise elabErr(pre.loc, "unknown tactic '" & pre.name &
          "'; known tactics: refl, assumption, arith")
      of pkUnitTy:
        # Issue #458: a `unitTy` term checked against a value type
        # fails conversion, and the generic message renders the unit
        # type's type (the legacy universe) as `?`, which reads as an
        # unsolved metavariable and hides the real mistake. The success
        # path is identical to the fallthrough below; only the failure
        # gains the hint, and only when the expected type is a known
        # non-universe (a universe-typed or meta-typed expectation keeps
        # the original error verbatim).
        var (t, ty) = inferTm(pre, ctx, globals, ms, supply, ab)
        (t, ty) = insertImplicits(pre, t, ty, ctx.len, ms, expTy)
        try:
          discard convElab(ms, supply, ty, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
        except ElabError as e:
          let expZ = zonk(ms, expTy)
          let expIsUniverse = expZ.kind == tType or
            (expZ.kind == tC and expZ.c == cStar)
          if expIsUniverse or findUnsolved(ms, expZ).found:
            raise e
          # Append to the caught message rather than re-wrapping: elabErr
          # prefixes the location, and re-wrapping would double it.
          e.msg = e.msg &
            " (note: `unitTy` is the unit type, not an integer; write `1` for the integer literal one)"
          raise e
        t
      else:
        var (t, ty) = inferTm(pre, ctx, globals, ms, supply, ab)
        # Issue #201: the insertion inferTm's pkVar used to do now lives
        # at the infer-then-convert boundary, so check-mode uses of bare
        # implicits-headed variables keep their old behaviour.
        (t, ty) = insertImplicits(pre, t, ty, ctx.len, ms, expTy)
        let snap = snapshotMeta(ms)
        try:
          discard convElab(ms, supply, ty, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
          t
        except ElabError as e:
          # Issue #869: a bare name whose type leads with erased Univ
          # binders (`some`, `cons`, `map` without bracket arguments)
          # instantiates those binders from the expected type, the way
          # an application site resolves them against its arguments.
          # Conversion is tried first, so a genuinely polymorphic
          # expectation keeps the uninstantiated term; the retry only
          # runs on failure, and only for a bare variable — an applied
          # term's remaining binders are the caller's to supply. If the
          # expected type does not determine an inserted binder, the
          # shape is ambiguous and the error names the missing
          # argument instead of surfacing an unsolved metavariable.
          restoreMeta(ms, snap)
          var inserted: seq[tuple[name: string, meta: Term]] = @[]
          if pre.kind == pkVar:
            while true:
              let h = headTy(ms, ty)
              if h.kind != tPi or h.impl: break
              let domH = headTy(ms, h.dom)
              if not (domH.kind == tType or
                      (domH.kind == tC and domH.c == cStar)): break
              let m = freshMeta(ms, h.dom, ctx.len, 0, pre.loc)
              inserted.add((h.scope.adv, m))
              t = tmApp(t, m)
              ty = subst(h.scope.bdy, 0, m)
          if inserted.len == 0:
            let note = litNatVsIntNote(ms, globals, t, ty, expTy)
            if note != "": e.msg = e.msg & note
            raise e
          try:
            discard convElab(ms, supply, ty, expTy, pre.loc, ctx, globals, tmC(cStar), expLoc)
          except ElabError:
            restoreMeta(ms, snap)
            raise e
          for (binderName, m) in inserted:
            if findUnsolved(ms, zonk(ms, m)).found:
              restoreMeta(ms, snap)
              raise elabErr(pre.loc, "cannot infer the erased type " &
                "argument '" & binderName & "' of '" & pre.name &
                "' from the expected type; supply it explicitly, " &
                "e.g. " & pre.name & "[" & binderName & "]")
          t

type
  ElabDef* = object
    name*: string
    tyTm*: Term
    tmTm*: Term
    loc*: Loc
    ## Issue #524: the Nim-side `{.stagedType.}` marker is retained on the
    ## checked definition.  It is deliberately metadata, not an Eponym term:
    ## elaboration and kernel checking remain unchanged.
    stagedType*: bool

proc elabDefDecl(d: SurfDef, globals: var Globals, supply: var Supply,
               ms: var MetaStore): ElabDef =
  ## Elaborate one `def` (the Experiment 2/3 pipeline, unchanged).
  # Experiment 41: snapshot the extended-conversion counter. If a
  # coreValid=false handler discharged a goal while elaborating this
  # definition, conversion was deliberately extended beyond the core's
  # for its dynamic extent, and step 3's bare-core re-check is relaxed
  # (the elaborator's checkTm above already validated with the extended
  # conversion). This is the Andromeda semantics: installing an equality
  # handler extends what the system accepts, scoping the trust extension.
  let extBefore = ms.extDischarges
  resetQVars(ms)  # Issue #66: fresh quantity-variable scope per declaration
  ms.namedHoles = initTable[string, NamedHoleEntry]()
  let ab = sigAmbient(d, globals, ms)  # Issue #177: ambient ability
  # 1. elaborate the type; it must be a type and contain no metas
  let tyPre = d.desugarTy()
  let tmPre = d.desugarTm()
  # Issue #84: quantity-first elaboration (infer the body, solving shared
  # quantity variables from usage, then elaborate the type) applies only
  # when the type and body share a variable — the proc-telescope case —
  # and the body is inferrable. Otherwise the usual order: elaborate the
  # type, then check the body against it (unannotated binders inherit
  # quantities from the expected type; `by`/literal bodies need checking).
  # (The quantity-first order cannot use checking-only constructs: a `by`
  # tactic body or an integer literal needing Nat from the expected type
  # raises the usual "requires an expected type" error.)
  let qtyFirst = sharesQtyVar(tyPre, tmPre) and not bodyNeedsCheck(tmPre)
  var tmT0: Term
  var tmTy0: Term
  # Snapshot before quantity-first inference so a conversion failure can
  # roll back and retry in checking mode (see step 2).
  var qtySnap: MetaSnapshot
  if qtyFirst:
    qtySnap = snapshotMeta(ms)
    let inferred = inferTm(tmPre, @[], globals, ms, supply, ab)
    tmT0 = inferred.tm
    # Issues #84/#371: reconcile the inference with the ascribed type before
    # zonking (zonk rebuilds binder nodes, so widening must happen here):
    # solve unshared ascribed quantity variables positionally, widen
    # inferred q0 to an ascribed qOmega, and report explicit-quantity
    # conflicts with the binder named and the usage sites.
    reconcileInferredQty(tyPre, tmPre, tmT0, inferred.ty, ms)
    tmTy0 = zonk(ms, inferred.ty)
  var tyT: Term
  var tyV: Value
  var ru: tuple[found: bool, id: int, loc: Loc]
  template elabDeclaredTy() =
    let (tyTm0, tyTy) = inferTm(tyPre, @[], globals, ms, supply, ab)
    ensureIsUniverse(ms, supply, tyTy, d.loc, "the type of '" & d.name & "'")
    tyT = zonk(ms, tyTm0)
    ru = findUnsolved(ms, tyT)
    if ru.found and not ms.allowHoles:
      raise elabErr(ru.loc, "unsolved metavariable ?m" & $ru.id &
        " in the type of '" & d.name & "'" & unsolvedMetaHint())
    tyV =
      if ru.found:
        # allowHoles (issue #58): the type mentions holes, so the core
        # cannot value it; registration is skipped below and this dummy
        # is never read.
        vStar()
      else:
        # Issues #84/#371: the ascribed type is elaborator output (its nested
        # applications were validated with directional quantity subsumption
        # subsumption), so the well-formedness audit uses the same relation.
        try: check(supply, vStar(), tyT, qtySubsumption = true)
        except ValueError as e:
          raise elabErr(d.loc,
            "ill-formed type of '" & d.name & "': " & sanitizeKernelMsg(e.msg))
  elabDeclaredTy()
  # 2. elaborate the body against the type; zonk; reject leftovers
  if qtyFirst:
    # Issue #46: the expected type is the elaboration of tyPre, so its
    # source location is the expected-type origin for the error message.
    # (Issue #84: inferred/ascribed quantity reconciliation already ran
    # above, before zonking.)
    try:
      discard convElab(ms, supply, tmTy0, tyT, d.loc, @[], globals, tmC(cStar), tyPre.loc)
    except ElabError:
      # Issue #805: inference cannot give a pair a dependent Sigma type
      # (`(n, xs)` infers the non-dependent `Sig(_: Nat, Vec[Nat, n])`,
      # which never converts against `Sig(k: Nat, Vec[Nat, k])`), and
      # checking-only constructs in general need the expected type to
      # reach them. Roll the quantity-first attempt back and retry the
      # body in checking mode against the declared type, where pair
      # construction is bidirectional: the first component checks
      # against the Sigma domain and the second against the codomain
      # instantiated with it. Programs that already elaborated keep the
      # quantity-first path (and its quantity inference) untouched; a
      # retried body inherits binder quantities from the declared type
      # instead of solving them from usage. If checking also fails, its
      # error stands: it names the component that mismatches.
      restoreMeta(ms, qtySnap)
      elabDeclaredTy()
      tmT0 = checkTm(tmPre, @[], globals, ms, supply, tyT, ab, tyPre.loc)
  else:
    # Issue #46: the expected type is the elaboration of tyPre, so its
    # source location is the expected-type origin for the error message.
    tmT0 = checkTm(tmPre, @[], globals, ms, supply, tyT, ab, tyPre.loc)
  let tmT = zonk(ms, tmT0)
  flushDeferredElab(ms, d.loc)  # Issue #56: report stuck pre-unification goals
  let ru2 = findUnsolved(ms, tmT)
  if ru2.found and not ms.allowHoles:
    raise elabErr(ru2.loc, "unsolved metavariable ?m" & $ru2.id &
      " in the definition of '" & d.name & "'" & unsolvedMetaHint())
  if d.name in globals:
    raise elabErr(d.loc, "duplicate definition '" & d.name & "'")
  if ms.allowHoles and (ru.found or ru2.found):
    # Issue #58: hole-tolerant tooling mode. The core can never see a
    # metavariable, so skip the core re-check; register postulate-style
    # (type known, value stuck) when the type is meta-free, otherwise
    # leave the name unregistered — later decls mentioning it fail at
    # their own location.
    if not ru.found:
      let tyV =
        # Issue #84: as above — the type is elaborator output, so the
        # well-formedness audit uses the subsumption relation.
        try: check(supply, vStar(), tyT, qtySubsumption = true)
        except ValueError as e:
          raise elabErr(d.loc,
            "ill-formed type of '" & d.name & "': " & sanitizeKernelMsg(e.msg))
      let tm = newPostulateRef(supply, tyV)  # Issue #139: register the name
      globals[d.name] = GEntry(tm: tm, ty: tyT, peg: ab, loc: d.loc)
      ms.refNames[tm.refId] = d.name
    return ElabDef(name: d.name, tyTm: tyT, tmTm: tmT, loc: d.loc)
  # 3. the core verifies the zonked (meta-free) terms — unless a
  # domain handler extended conversion for this definition (see above).
  # Issues #84/#371: the re-check audits the elaborator, so it implements the
  # same inferred-vs-expected relation — including the directional q0 ≤ ω
  # subsumption. Without the flag the elaborator would
  # accept programs the audit then rejects.
  let tmV =
    if ms.extDischarges != extBefore:
      eval(tmT, @[])
    else:
      try: check(supply, tyV, tmT, qtySubsumption = true)
      except ValueError as e:
        raise elabErr(d.loc, "definition '" & d.name &
          "' does not check against its declared type: " & sanitizeKernelMsg(e.msg) &
          "\n  expected: " & $d.desugarTy() &
          "\n  body:     " & $d.desugarTm())
  let dtm = newDefRef(supply, tyV, tmV)  # Issue #139: register the name
  globals[d.name] = GEntry(tm: dtm, ty: tyT, peg: ab, loc: d.loc)
  ms.refNames[dtm.refId] = d.name
  ElabDef(name: d.name, tyTm: tyT, tmTm: tmT, loc: d.loc)

proc elabPostulateDecl(name: string, ty: PreTerm, loc: Loc,
                       globals: var Globals, supply: var Supply,
                       ms: var MetaStore, isElim: bool) =
  ## Experiment 4: `postulate name : Ty` / `elim name : Ty`.
  ## A parameter-like global; `elim` additionally installs an empty
  ## reduction rule table on the R node for later `red` declarations.
  resetQVars(ms)  # Issue #66: fresh quantity-variable scope per declaration
  if name in globals:
    raise elabErr(loc, "duplicate declaration '" & name & "'")
  let ab = freshAbMeta(ms)  # Issue #177: signatures freshen one ?aN
  let (tyTm0, tyTy) = inferTm(ty, @[], globals, ms, supply, ab)
  ensureIsUniverse(ms, supply, tyTy, loc, "the type of postulate '" & name & "'")
  let tyT = zonk(ms, tyTm0)
  flushDeferredElab(ms, loc)  # Issue #56: report stuck pre-unification goals
  let ru = findUnsolved(ms, tyT)
  if ru.found and not ms.allowHoles:
    raise elabErr(ru.loc, "unsolved metavariable ?m" & $ru.id &
      " in the type of '" & name & "'" & unsolvedMetaHint())
  let tyV =
    if ru.found:
      # allowHoles (issue #58): the type mentions holes; the core cannot
      # value it and registration is skipped below — dummy never read.
      vStar()
    else:
      # Issues #84/#371: the postulate's type is elaborator output (nested
      # applications were validated with directional quantity subsumption
      # subsumption), so the well-formedness audit uses the same relation.
      try: check(supply, vStar(), tyT, qtySubsumption = true)
      except ValueError as e:
        raise elabErr(loc, "ill-formed type of '" & name & "': " & sanitizeKernelMsg(e.msg))
  if ru.found:
    # allowHoles: leave the name unregistered; later decls mentioning it
    # fail at their own location.
    return
  # the type must be a Pi spine (for `elim`: determines the arity)
  var nargs = 0
  var tyHead = tyT
  while true:
    let h = headTy(ms, tyHead)
    if h.kind != tPi: break
    inc nargs
    tyHead = h.scope.bdy  # already in the extended frame
  if isElim and nargs < 1:
    raise elabErr(loc, "eliminator '" & name &
      "' must have a Pi type (at least the scrutinee argument)")
  let tm =
    if isElim: newRedRef(supply, tyV, nargs)
    else: newPostulateRef(supply, tyV)
  if name == "Int": markQttGroundType(tm)
  globals[name] = GEntry(tm: tm, ty: tyT, loc: loc, isElim: isElim,
                         elimNargs: nargs, isPostulate: not isElim, peg: ab)
  ms.refNames[tm.refId] = name  # Issue #139: name-resolving pretty-printer

proc flattenAppSpine(pre: PreTerm): seq[PreTerm] =
  ## head-first application spine
  var cur = pre
  var rev: seq[PreTerm] = @[]
  while cur.kind == pkApp:
    rev.add(cur.c2); cur = cur.c1
  rev.add(cur)
  for i in countdown(rev.high, 0):
    result.add(rev[i])

proc checkStructuralRec(rhs: PreTerm, elimName: string, nargs: int,
                        smallerVars: seq[string], loc: Loc,
                        lamBound: seq[string] = @[],
                        mutualElims: seq[string] = @[],
                        wrapperElims: ptr seq[string] = nil) =
  ## Issue #36: syntactic structural recursion check for `red` rules.
  ## Any application of `elimName` in the RHS must take a direct subterm
  ## of the LHS pattern (a variable from `smallerVars`) in the scrutinee
  ## position (last argument). Issue #113: for higher-order constructor
  ## arguments the generated computation rule recurses under binders, so
  ## a scrutinee of shape `(v y1..yn)` — a direct subterm `v` applied to
  ## lambda-bound variables — is also accepted. Otherwise the rule may
  ## not terminate.
  case rhs.kind
  of pkApp:
    var spine: seq[PreTerm] = @[]
    var h = rhs
    while h.kind == pkApp:
      spine.add(h.c2)
      h = h.c1
    var rspine: seq[PreTerm] = @[]
    for i in countdown(spine.high, 0): rspine.add(spine[i])
    if h.kind == pkVar and
        (h.name == elimName or h.name in mutualElims):
      if rspine.len == nargs:
        let scrutArg = rspine[^1]
        var structOk = scrutArg.kind == pkVar and
                       scrutArg.name in smallerVars
        if not structOk and scrutArg.kind in {pkFst, pkSnd} and
            scrutArg.c1.kind == pkVar and
            scrutArg.c1.name in smallerVars:
          # Sigma container occurrence (#581): the member component
          # of a constructor field is a direct subterm.
          structOk = true
        if not structOk:
          # Issue #113: higher-order subterm. Container-of-HO
          # (#581): the function may be a Sigma projection of a
          # constructor field.
          let ssp = flattenAppSpine(scrutArg)
          if ssp.len > 1 and ((ssp[0].kind == pkVar and
                ssp[0].name in smallerVars) or
              (ssp[0].kind in {pkFst, pkSnd} and
                ssp[0].c1.kind == pkVar and
                ssp[0].c1.name in smallerVars)):
            structOk = true
            for k in 1 ..< ssp.len:
              if ssp[k].kind != pkVar or ssp[k].name notin lamBound:
                structOk = false
                break
        if not structOk:
          raise elabErr(rhs.loc,
            "non-structurally-recursive call in `red` rule: '" & elimName &
            "' applied to '" & $scrutArg &
            "', which is not a direct subterm of the LHS pattern " &
            "(for higher-order arguments, apply the variable only to " &
            "lambda-bound variables)")
      # Recurse into the spine args (they may contain nested calls)
      for a in rspine:
        checkStructuralRec(a, elimName, nargs, smallerVars, loc, lamBound,
          mutualElims, wrapperElims)
    elif h.kind == pkVar and
        (h.name in ["optionElim", "listElim", "vecElim"] or
          (not wrapperElims.isNil and h.name in wrapperElims[])) and
        rspine.len > 0 and (block:
          # The container scrutinee is a constructor field, a
          # Sigma projection of one (deep Sigma layer), or an
          # element binder of an enclosing container layer.
          var scrut = rspine[^1]
          while scrut.kind in {pkFst, pkSnd}:
            scrut = scrut.c1
          scrut.kind == pkVar and scrut.name in smallerVars):
      # Nested container occurrence (#581): mapping the eliminator
      # over a container constructor field (or a Sigma projection
      # / element binder of one, at arbitrary depth) -- the
      # container eliminator's method binders include the
      # element, a direct subterm of the field. Typing of the
      # contractum ensures only the element binder can be the
      # recursive scrutinee (the tail/IH/length binders have
      # container/package/Nat types).
      var innerSmaller = smallerVars
      proc collectLamBinders(t: PreTerm) =
        if t.kind == pkLam:
          if t.name notin innerSmaller: innerSmaller.add(t.name)
          collectLamBinders(t.c2)
      for a in rspine: collectLamBinders(a)
      for a in rspine:
        checkStructuralRec(a, elimName, nargs, innerSmaller, loc, lamBound,
          mutualElims, wrapperElims)
    else:
      checkStructuralRec(h, elimName, nargs, smallerVars, loc, lamBound,
        mutualElims, wrapperElims)
      for a in rspine:
        checkStructuralRec(a, elimName, nargs, smallerVars, loc, lamBound,
          mutualElims, wrapperElims)
  of pkLam:
    if rhs.c1 != nil:
      checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
        mutualElims, wrapperElims)
    checkStructuralRec(rhs.c2, elimName, nargs, smallerVars, loc,
                       lamBound & @[rhs.name], mutualElims, wrapperElims)
  of pkPi, pkSigma:
    checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
    checkStructuralRec(rhs.c2, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
  of pkPair:
    checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
    checkStructuralRec(rhs.c2, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
  of pkFst, pkSnd, pkProj:
    checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
  of pkLet:
    checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
    checkStructuralRec(rhs.c2, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
    checkStructuralRec(rhs.c3, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
  of pkAnn:
    checkStructuralRec(rhs.c1, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
    checkStructuralRec(rhs.c2, elimName, nargs, smallerVars, loc, lamBound,
      mutualElims, wrapperElims)
  else:
    discard

proc elabRedDecl(lhs, rhs: PreTerm, loc: Loc,
                 globals: var Globals, supply: var Supply,
                 ms: var MetaStore,
                 mutualElimNames: seq[string] = @[],
                 wrapperElimNames: ptr seq[string] = nil) =
  ## Experiment 4: `red elim v1..v(k-1) scPat = contractum`,
  ## where scPat is `ctor` or `(ctor w1..wm)`, all bare variables.
  ## Elaborates the contractum in the pattern context and registers
  resetQVars(ms)  # Issue #66: fresh quantity-variable scope per declaration
  ## the case on the eliminator's rule table.
  let ab: Ability = nil  # Issue #177: reduction rules are pure (ambient [])
  let spine = flattenAppSpine(lhs)
  if spine[0].kind != pkVar:
    raise elabErr(loc, "red pattern must start with the eliminator name")
  let elimName = spine[0].name
  if elimName notin globals:
    raise elabErr(loc, "unbound eliminator '" & elimName & "'")
  let g = globals[elimName]
  if not g.isElim:
    raise elabErr(loc, "'" & elimName &
      "' is not an eliminator (declare it with 'elim')")
  let nargs = g.elimNargs
  if spine.len != nargs + 1:
    raise elabErr(loc, "eliminator '" & elimName & "' takes " & $nargs &
      " arguments; red pattern has " & $(spine.len - 1))
  # eliminator argument patterns: distinct bare variables
  var elimVars: seq[string] = @[]
  for i in 1 ..< nargs:
    if spine[i].kind != pkVar:
      raise elabErr(loc,
        "eliminator arguments in a red pattern must be bare variables")
    elimVars.add(spine[i].name)
  # scrutinee pattern: `ctor` or `(ctor w1..wm)`.
  # Arguments may be fresh variables (bound as ctor vars) or references
  # to already-bound eliminator variables (Experiment 5: `data`
  # generates `(nil A)` where A is a param). Leading bound variables
  # are the constructor's params (nParams); only fresh ones are ctor vars.
  let scSpine = flattenAppSpine(spine[nargs])
  if scSpine[0].kind != pkVar:
    raise elabErr(loc, "scrutinee pattern must be a constructor application")
  let ctorName = scSpine[0].name
  var ctorVars: seq[string] = @[]
  var nParams = 0
  var seenParamsDone = false
  for i in 1 ..< scSpine.len:
    if scSpine[i].kind != pkVar:
      raise elabErr(loc,
        "constructor arguments in a red pattern must be bare variables")
    let vn = scSpine[i].name
    if not seenParamsDone and vn in elimVars:
      inc nParams
    else:
      seenParamsDone = true
      if vn in elimVars or vn in ctorVars:
        raise elabErr(loc, "pattern variables in a red rule must be distinct")
      ctorVars.add(vn)
  let allVars = elimVars & ctorVars
  if allVars.deduplicate().len != allVars.len:
    raise elabErr(loc, "pattern variables in a red rule must be distinct")
  if ctorName notin globals:
    raise elabErr(loc, "unbound constructor '" & ctorName & "'")
  let cg = globals[ctorName]
  if cg.tm.kind != tR:
    raise elabErr(loc, "constructor '" & ctorName & "' must be a postulate")
  # introduce the eliminator variables, types from the eliminator's Pi spine
  var ctx: Ctx = @[]
  var elimTy = g.ty
  for nm in elimVars:
    let h = headTy(ms, elimTy)
    if h.kind != tPi:
      raise elabErr(loc, "eliminator type is not a Pi spine of length " &
        $nargs)
    ctx = ext(ctx, nm, h.dom)   # h.dom is in the current frame
    elimTy = h.scope.bdy        # already in the extended frame
  # introduce the constructor variables, types from the constructor's Pi spine.
  # First instantiate the leading params with the already-bound variables
  # (Experiment 5: `nil : Pi (A:? ). Vec A zero` applied to the elim's A).
  var ctorTy = cg.ty
  for i in 0 ..< nParams:
    let h = headTy(ms, ctorTy)
    if h.kind != tPi:
      raise elabErr(loc, "constructor '" & ctorName &
        "' does not take enough arguments")
    let varIdx = elimVars.len - 1 - i  # de Bruijn index of elimVars[i]
    ctorTy = subst(h.scope.bdy, 0, vv(varIdx))
  for nm in ctorVars:
    let h = headTy(ms, ctorTy)
    if h.kind != tPi:
      raise elabErr(loc, "constructor '" & ctorName & "' does not take " &
        $(nParams + ctorVars.len) & " arguments")
    ctx = ext(ctx, nm, h.dom)
    ctorTy = h.scope.bdy
  # Issue #36: structural recursion check — recursive calls must take
  # direct subterms of the LHS pattern. The ctorVars are exactly the
  # direct subterms of the scrutinee pattern.
  checkStructuralRec(rhs, elimName, nargs, ctorVars, loc,
    mutualElims = mutualElimNames, wrapperElims = wrapperElimNames)
  # elaborate the contractum (inference mode — the rule is trusted, like
  # an axiom; a production system would check it against the motive)
  let (rhsTm0, _) = inferTm(rhs, ctx, globals, ms, supply, ab)
  let rhsTm = zonk(ms, rhsTm0)
  flushDeferredElab(ms, loc)  # Issue #56: report stuck pre-unification goals
  let ru = findUnsolved(ms, rhsTm)
  if ru.found and not ms.allowHoles:
    raise elabErr(ru.loc, "unsolved metavariable ?m" & $ru.id &
      " in the contractum of a red rule" &
      unsolvedMetaHint())
  try:
    attachRedCase(g.tm, cg.tm.refId, rhsTm, nParams, ctorVars.len)
  except ValueError as e:
    raise elabErr(loc, sanitizeKernelMsg(e.msg))

# --- Experiment 5: data declarations -------------------------------------------
# A `data` declaration desugars to postulate/elim/red (Experiment 4) and
# goes through the same elaborators. The desugarer generates:
#   postulate F : Pi (params...). indexTy
#   postulate c : Pi (params...). Pi (tele...). retTy     (per constructor)
#   elim fElim : Pi (params...)(C : Pi (idx...). F params idx -> Type 0).
#                Pi (methods...). Pi (idx...)(v : F params idx). C idx v
#   red fElim params C methods idxVars (c params teleVars) = contractum
# Index positions in red patterns are dummy variables (unused in the
# contractum); fireRed's spine convention already accounts for them.

proc mkPis(tele: seq[tuple[name: string, ty: PreTerm, impl: bool, erased: bool, qty: Qty]],
           body: PreTerm, loc: Loc): PreTerm =
  result = body
  for i in countdown(tele.high, 0):
    result = mkPi(tele[i].name, tele[i].ty, result, loc, tele[i].impl, tele[i].erased, tele[i].qty)

proc flattenPiPre(pre: PreTerm):
    tuple[tele: seq[tuple[name: string, ty: PreTerm]], body: PreTerm] =
  var cur = pre
  var tele: seq[tuple[name: string, ty: PreTerm]] = @[]
  while cur.kind == pkPi:
    tele.add((cur.name, cur.c1))
    cur = cur.c2
  (tele, cur)

proc extractIndices(retTy: PreTerm, famName: string, nParams: int,
                    loc: Loc): seq[PreTerm] =
  ## retTy should be `F p1..pn i1..ik`; return [i1..ik] as PreTerms.
  let spine = flattenAppSpine(retTy)
  if spine.len == 0 or spine[0].kind != pkVar or spine[0].name != famName:
    raise elabErr(loc, "constructor return type must be the family '" &
      famName & "' applied to indices")
  if spine.len < 1 + nParams:
    raise elabErr(loc, "constructor return type missing parameters")
  spine[1 + nParams .. ^1]

proc mentionsFam(pre: PreTerm, famName: string): bool =
  case pre.kind
  of pkVar: pre.name == famName
  of pkApp: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName)
  of pkPi: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName)
  of pkSigma: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName)
  of pkLam: mentionsFam(pre.c2, famName)
  of pkPair: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName)
  of pkFst, pkSnd, pkProj: mentionsFam(pre.c1, famName)
  of pkLet: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName) or
             mentionsFam(pre.c3, famName)
  of pkAnn: mentionsFam(pre.c1, famName) or mentionsFam(pre.c2, famName)
  else: false

type ContainerOcc* = object
  ## Nested container occurrence of a family member (#581): a
  ## constructor field built from Option/List/Vec/Sigma layers
  ## around a target application, at arbitrary depth
  ## (`Option (List (Target idx))`, `Sig(m: Nat, Option
  ## (Target m))`, ...). `kind` is "" when the field is not such
  ## an occurrence. Each layer node carries the leaf target,
  ## parameters, and indices; `inner` is the next layer down
  ## (nil when this layer wraps the target directly). A Sigma
  ## index may mention the Sigma binder (dependent form
  ## `Sig(m: Nat, Pattern m)`); the other component may not
  ## mention the family, nor (member-first) the member binder.
  kind*: string
  target*: string
  params*: seq[PreTerm]
  indices*: seq[PreTerm]
  ## Higher-order leaf (#581): the leaf is `Pi hoTele. Target
  ## indices` (`Option (Nat -> Tree n)`), telescope domains not
  ## mentioning the family. Empty for a direct leaf.
  hoTele*: seq[tuple[name: string, ty: PreTerm]]
  vecLen*: PreTerm
  sigmaBinder*: string
  sigmaOther*: PreTerm
  sigmaMemberFirst*: bool
  inner*: ref ContainerOcc
  ## Nested-inductive wrapper layer (#581): kind == "Wrapper",
  ## the field is `Wrap args...` for a previously declared
  ## positive uniform-parameter datatype whose Univ parameters
  ## are instantiated with exactly one member occurrence
  ## (`wrapperMember` is that parameter's position; the other
  ## arguments in `wrapperArgs` are payload types mentioning
  ## neither the family nor the wrapper). `wrapperCtors`
  ## classifies each wrapper constructor field: "member" (the
  ## member parameter itself), "recursive" (`Wrap A B`),
  ## "memberContainer" (the member parameter under
  ## Option/List/Vec/Sigma layers, `Option A`),
  ## "recursiveContainer" (a uniform recursive occurrence
  ## under those layers, `Option (Wrap A B)`), or "payload"
  ## (mentions neither the member parameter nor the wrapper;
  ## other parameters may occur). The container kinds carry
  ## the field's own occurrence descriptor in `occ`.
  wrapperName*: string
  wrapperParam*: string
  wrapperParams*: seq[string]
  wrapperArgs*: seq[PreTerm]
  wrapperMember*: int
  wrapperCtors*: seq[tuple[name: string,
    fields: seq[tuple[name: string, kind: string, ty: PreTerm,
      occ: ContainerOcc, impl: bool, erased: bool]]]]

proc classifyContainerOcc*(fieldTy: PreTerm,
    targets: seq[tuple[name: string, nParams: int, indexArity: int]],
    wrappers: ptr Table[string, SurfDecl] = nil):
    ContainerOcc

proc wrapperOccCtors(decl: SurfDecl, targets: seq[string],
    memberIdx: int = 0):
    seq[tuple[name: string,
      fields: seq[tuple[name: string, kind: string, ty: PreTerm,
        occ: ContainerOcc, impl: bool, erased: bool]]]] =
  ## Classify a candidate nested-inductive wrapper (#581): an
  ## unindexed datatype with explicit Univ parameters whose
  ## constructor fields are the member parameter (at
  ## `memberIdx`), a uniform recursive `Wrap A B`, either of
  ## those under Option/List/Vec/Sigma container layers, a
  ## higher-order member field `Pi tele. A` with scalar
  ## (Nat/Bool/unit) telescope domains mentioning no
  ## parameter or the wrapper, or a payload mentioning
  ## neither the member parameter nor the wrapper (other
  ## parameters may occur; strict positivity by
  ## construction).
  ## Empty when the declaration is not such a wrapper -- the
  ## caller keeps the named indirect-occurrence rejection. A
  ## parameter in a Pi domain, under a container layer
  ## (`Option (Nat -> A)`), or under a nested wrapper inside
  ## the wrapper and a non-uniform recursive field do not
  ## classify. An implicit field classifies like an explicit
  ## one (it is stored and validated); an erased field
  ## classifies only as payload (it is dropped from the
  ## carrier, so an erased member/recursive/container/
  ## higher-order field, whose element the induction
  ## hypothesis must package, does not classify).
  if decl.kind != dkData or decl.dname in targets or
      decl.dname in ["Option", "List", "Vec", "Nat", "Bool"]:
    return @[]
  if decl.params.len == 0 or memberIdx < 0 or
      memberIdx >= decl.params.len:
    return @[]
  for param in decl.params:
    if param.impl or param.erased or
        not (param.ty.kind == pkUniv or
          (param.ty.kind == pkUnivN and
            param.ty.intVal == 0)):
      return @[]
  let (indexTele, resultTy) = flattenPiPre(decl.indexTy)
  if indexTele.len > 0 or
      not (resultTy.kind == pkUniv or
        (resultTy.kind == pkUnivN and resultTy.intVal == 0)):
    return @[]
  let paramName = decl.params[memberIdx].name
  proc isParam(t: PreTerm): bool =
    t.kind == pkVar and t.name == paramName
  proc isParamAt(t: PreTerm, index: int): bool =
    t.kind == pkVar and t.name == decl.params[index].name
  proc isRecursive(t: PreTerm): bool =
    let spine = flattenAppSpine(t)
    if spine.len != decl.params.len + 1 or
        spine[0].kind != pkVar or spine[0].name != decl.dname:
      return false
    for index in 0 ..< decl.params.len:
      if not isParamAt(spine[index + 1], index):
        return false
    true
  proc lenEvaluable(t: PreTerm): bool =
    ## Vec lengths the boundary walk can evaluate from the
    ## wrapper node's stored scalar arguments.
    if t.isNil: return false
    if t.kind in {pkInt, pkVar}: return true
    let spine = flattenAppSpine(t)
    if spine.len == 2 and spine[0].kind == pkVar and
        spine[0].name == "suc":
      return lenEvaluable(spine[1])
    if spine.len == 3 and spine[0].kind == pkVar and
        spine[0].name in ["add", "mul"]:
      return lenEvaluable(spine[1]) and lenEvaluable(spine[2])
    false
  proc occValid(occ: ContainerOcc, recursive: bool): bool =
    ## A container occurrence of the member parameter (or of a
    ## uniform recursive `Wrap A B`) inside the wrapper: no
    ## higher-order
    ## leaf (a Pi codomain stays rejected), Sigma other
    ## components Nat/Bool mentioning neither the parameter
    ## nor the wrapper, and Vec lengths evaluable at the
    ## boundary -- including a dependent Sigma length
    ## (`Sig(m: Nat, Vec A m)`), whose obligation the boundary
    ## walk reads from the stored Sigma component.
    if occ.kind.len == 0 or occ.hoTele.len > 0:
      return false
    var layer = occ
    while true:
      if layer.hoTele.len > 0:
        return false
      if layer.kind == "Vec" and not lenEvaluable(layer.vecLen):
        return false
      if layer.kind == "Sigma":
        if layer.sigmaOther.isNil or
            layer.sigmaOther.kind != pkVar or
            layer.sigmaOther.name notin ["Nat", "Bool"]:
          return false
      if layer.inner.isNil:
        break
      layer = layer.inner[]
    if recursive:
      # The leaf must be the uniform recursive `Wrap A B`.
      if occ.params.len != decl.params.len or
          occ.indices.len > 0:
        return false
      for index in 0 ..< decl.params.len:
        if not isParamAt(occ.params[index], index):
          return false
    true
  for ctor in decl.ctors:
    let retSpine = flattenAppSpine(ctor.retTy)
    if retSpine.len != decl.params.len + 1 or
        retSpine[0].kind != pkVar or
        retSpine[0].name != decl.dname:
      return @[]
    for index in 0 ..< decl.params.len:
      if not isParamAt(retSpine[index + 1], index):
        return @[]
    var fields: seq[tuple[name: string, kind: string,
        ty: PreTerm, occ: ContainerOcc, impl: bool,
        erased: bool]] = @[]
    for field in ctor.tele:
      if isParam(field.ty):
        if field.erased: return @[]
        fields.add((field.name, "member", field.ty,
          ContainerOcc(), field.impl, field.erased))
      elif isRecursive(field.ty):
        if field.erased: return @[]
        fields.add((field.name, "recursive", field.ty,
          ContainerOcc(), field.impl, field.erased))
      elif mentionsFam(field.ty, paramName) or
          mentionsFam(field.ty, decl.dname):
        if field.erased: return @[]
        let memberOcc = classifyContainerOcc(field.ty,
          @[(name: paramName, nParams: 0, indexArity: 0)])
        # Higher-order member field (`k : Nat -> A`, #581):
        # scalar telescope domains only (they mention no
        # parameter by the Nat/Bool/unit spelling), codomain
        # the member parameter; the produced member value
        # packages with its hypothesis in the IH and
        # validates per invocation at read sites. Parsed
        # directly: `classifyContainerOcc`'s top level does
        # not enter a Pi field.
        var hoTele: seq[tuple[name: string, ty: PreTerm]] = @[]
        var hoHead = field.ty
        var scalarTele = true
        while hoHead.kind == pkPi:
          if hoHead.erased or hoHead.impl or
              hoHead.c1.kind != pkVar or
              hoHead.c1.name notin ["Nat", "Bool", "unitTy"]:
            scalarTele = false
            break
          hoTele.add((hoHead.name, hoHead.c1))
          hoHead = hoHead.c2
        if scalarTele and hoTele.len > 0 and isParam(hoHead):
          fields.add((field.name, "memberHo", field.ty,
            ContainerOcc(target: paramName, hoTele: hoTele),
            field.impl, field.erased))
        elif occValid(memberOcc, false) and
            not mentionsFam(field.ty, decl.dname):
          fields.add((field.name, "memberContainer", field.ty,
            memberOcc, field.impl, field.erased))
        else:
          let recursiveOcc = classifyContainerOcc(field.ty,
            @[(name: decl.dname, nParams: decl.params.len,
              indexArity: 0)])
          if occValid(recursiveOcc, true):
            fields.add((field.name, "recursiveContainer",
              field.ty, recursiveOcc, field.impl,
              field.erased))
          else:
            return @[]
      else:
        fields.add((field.name, "payload", field.ty,
          ContainerOcc(), field.impl, field.erased))
    result.add((ctor.name, fields))
  if result.len == 0:
    return @[]

proc wrapperElimNames(wrappers: ptr Table[string, SurfDecl]):
    seq[string] =
  ## Eliminator names of classifiable nested-inductive
  ## wrappers (#581), for the structural recursion check on
  ## generated contracta.
  if wrappers.isNil: return
  for name, decl in wrappers[].pairs:
    var classifiable = false
    for memberIdx in 0 ..< decl.params.len:
      if wrapperOccCtors(decl, @[], memberIdx).len > 0:
        classifiable = true
        break
    if classifiable:
      var elimName = name
      if elimName.len > 0:
        elimName[0] = elimName[0].toLowerAscii()
      result.add(elimName & "Elim")

proc classifyContainerOcc*(fieldTy: PreTerm,
    targets: seq[tuple[name: string, nParams: int, indexArity: int]],
    wrappers: ptr Table[string, SurfDecl] = nil):
    ContainerOcc =
  ## Recognize a container occurrence of a target family at
  ## arbitrary depth. `indexArity` -1 accepts any index count
  ## (single family with a dependent index telescope). A family
  ## in a Vec length, a Sigma other component, or the element
  ## indices, and a Sigma other component depending on the
  ## member binder, do not classify; the caller rejects them
  ## by name.
  proc mentionsAny(t: PreTerm): bool =
    for target in targets:
      if mentionsFam(t, target.name): return true
    false
  proc element(t: PreTerm): tuple[ok: bool, occ: ContainerOcc] =
    ## The element of one layer: a direct target application
    ## (occ.kind == ""), a higher-order leaf `Pi tele. Target
    ## indices` with telescope domains not mentioning the
    ## family (#581 container-of-higher-order), or a deeper
    ## container occurrence.
    var hoTele: seq[tuple[name: string, ty: PreTerm]] = @[]
    var head = t
    while head.kind == pkPi:
      if mentionsAny(head.c1):
        return (false, ContainerOcc())
      hoTele.add((head.name, head.c1))
      head = head.c2
    let spine = flattenAppSpine(head)
    if spine.len > 0 and spine[0].kind == pkVar:
      for target in targets:
        if spine[0].name != target.name: continue
        if target.indexArity >= 0 and
            spine.len != 1 + target.nParams + target.indexArity:
          return (false, ContainerOcc())
        if spine.len < 1 + target.nParams:
          return (false, ContainerOcc())
        var occ = ContainerOcc(target: target.name,
          params: spine[1 ..< 1 + target.nParams],
          indices: spine[1 + target.nParams .. ^1],
          hoTele: hoTele)
        for idx in occ.indices:
          if mentionsAny(idx): return (false, ContainerOcc())
        return (true, occ)
    if hoTele.len > 0:
      return (false, ContainerOcc())
    if spine.len >= 2 and spine[0].kind == pkVar and
        spine[0].name notin ["Option", "List", "Vec", "Nat", "Bool"] and
        not wrappers.isNil and spine[0].name in wrappers[]:
      # Nested-inductive wrapper layer (#581): `Wrap args...`
      # where Wrap is a previously declared positive
      # uniform-parameter datatype, exactly one argument is
      # itself an element occurrence (direct, container,
      # higher-order, or a further wrapper), and the other
      # arguments mention neither the family nor the wrapper
      # (payload parameter instantiations). Two member
      # arguments do not classify.
      let decl = wrappers[][spine[0].name]
      if spine.len == decl.params.len + 1:
        var targetNames: seq[string] = @[]
        for target in targets: targetNames.add(target.name)
        var found: tuple[ok: bool, occ: ContainerOcc] =
          (false, ContainerOcc())
        var memberCount = 0
        for memberIdx in 0 ..< decl.params.len:
          var othersOk = true
          for argIdx in 0 ..< decl.params.len:
            if argIdx != memberIdx and
                (mentionsAny(spine[argIdx + 1]) or
                  mentionsFam(spine[argIdx + 1], spine[0].name)):
              othersOk = false
          if not othersOk:
            continue
          var ctors = wrapperOccCtors(decl, targetNames,
            memberIdx)
          for ctor in ctors:
            for field in ctor.fields:
              if field.kind == "payload" and
                  mentionsAny(field.ty):
                ctors = @[]
          if ctors.len == 0:
            continue
          let (ok, innerOcc) = element(spine[memberIdx + 1])
          # A higher-order member field (`Nat -> A`, #581)
          # admits only directly over the leaf: above a
          # container or higher-order layer the produced
          # value is not a family node, so the occurrence
          # does not classify (named indirect-occurrence
          # rejection at the caller, mirrored by the runtime
          # admission check).
          var hasMemberHo = false
          for ctor in ctors:
            for field in ctor.fields:
              if field.kind == "memberHo":
                hasMemberHo = true
          if ok and not (hasMemberHo and
              (innerOcc.kind.len > 0 or
                innerOcc.hoTele.len > 0)):
            inc memberCount
            var paramNames: seq[string] = @[]
            for param in decl.params:
              paramNames.add(param.name)
            var occ = ContainerOcc(kind: "Wrapper",
              target: innerOcc.target, params: innerOcc.params,
              indices: innerOcc.indices,
              hoTele: innerOcc.hoTele,
              wrapperName: spine[0].name,
              wrapperParam: decl.params[memberIdx].name,
              wrapperParams: paramNames,
              wrapperArgs: spine[1 .. ^1],
              wrapperMember: memberIdx,
              wrapperCtors: ctors)
            occ.inner = new ContainerOcc
            occ.inner[] = innerOcc
            found = (true, occ)
        if memberCount == 1:
          return found
    if t.kind == pkSigma or (spine.len > 0 and
        spine[0].kind == pkVar and
        spine[0].name in ["Option", "List", "Vec"]):
      let inner = classifyContainerOcc(t, targets, wrappers)
      if inner.kind.len > 0:
        return (true, inner)
    (false, ContainerOcc())
  proc wrap(kind: string, elem: ContainerOcc): ContainerOcc =
    if elem.kind.len == 0:
      result = elem
      result.kind = kind
    else:
      result = ContainerOcc(kind: kind, target: elem.target,
        params: elem.params, indices: elem.indices,
        hoTele: elem.hoTele)
      result.inner = new ContainerOcc
      result.inner[] = elem
  if fieldTy.kind == pkSigma:
    if fieldTy.erased: return ContainerOcc()
    let (firstOk, firstOcc) = element(fieldTy.c1)
    let (secondOk, secondOcc) = element(fieldTy.c2)
    if firstOk and not secondOk and not mentionsAny(fieldTy.c2) and
        not mentionsFam(fieldTy.c2, fieldTy.name):
      result = wrap("Sigma", firstOcc)
      result.sigmaBinder = fieldTy.name
      result.sigmaOther = fieldTy.c2
      result.sigmaMemberFirst = true
      return
    if secondOk and not firstOk and not mentionsAny(fieldTy.c1):
      result = wrap("Sigma", secondOcc)
      result.sigmaBinder = fieldTy.name
      result.sigmaOther = fieldTy.c1
      result.sigmaMemberFirst = false
      return
    return ContainerOcc()
  let spine = flattenAppSpine(fieldTy)
  if spine.len == 0 or spine[0].kind != pkVar: return ContainerOcc()
  let head = spine[0].name
  if head in ["Option", "List"] and spine.len == 2:
    let (ok, occ) = element(spine[1])
    if ok:
      result = wrap(head, occ)
    return
  if head == "Vec" and spine.len == 3 and not mentionsAny(spine[2]):
    let (ok, occ) = element(spine[1])
    if ok:
      result = wrap("Vec", occ)
      result.vecLen = spine[2]
    return
  if head notin ["Option", "List", "Vec", "Nat", "Bool"] and
      not wrappers.isNil and head in wrappers[] and spine.len >= 2:
    # Wrapper as the outermost layer (#581).
    let (ok, occ) = element(fieldTy)
    if ok and occ.kind == "Wrapper":
      return occ
  ContainerOcc()

proc mutualRecursiveField(fieldTy: PreTerm, decls: seq[SurfDecl],
    ctorName, fieldName: string, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil):
    tuple[target: string,
          hoTele: seq[tuple[name: string, ty: PreTerm]],
          childIndex: PreTerm,
          container: ContainerOcc]
proc mutualRecursiveTarget(fieldTy: PreTerm, decls: seq[SurfDecl],
    ctorName, fieldName: string, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil): string
proc mutualIndexArity(d: SurfDecl): int
proc mutualMotiveOrder(decls: seq[SurfDecl]): seq[int] =
  ## Eliminator motive binders follow sorted member-name order,
  ## matching the runtime group descriptor's member order (#867),
  ## so a group declared out of alphabetical order still folds
  ## through the shared descriptor. Methods stay in declaration
  ## constructor order, matching the descriptor's constructor
  ## ordinals.
  result = toSeq(0 ..< decls.len)
  result.sort(proc(a, b: int): int = cmp(decls[a].dname, decls[b].dname))

proc substPreN(t: PreTerm, subs: seq[(string, PreTerm)],
               fresh: var int): PreTerm
proc substPre*(t: PreTerm, name: string, repl: PreTerm,
              fresh: var int): PreTerm
proc substPreSeq(ts: seq[PreTerm], subs: seq[(string, PreTerm)],
                 fresh: var int): seq[PreTerm]

proc unfoldTypeAliases(t: PreTerm, targets: seq[string],
    aliases: Table[string, SurfDef], depth: int,
    bound: seq[string] = @[]): PreTerm =
  ## Indirect occurrences (#581): unfold a defined type alias
  ## (`proc OptOf (A: Univ): Univ = Option A`) heading a
  ## constructor field type that mentions a family being
  ## declared, so positivity classification, the generated
  ## eliminator, and the runtime descriptor all see the direct /
  ## container / higher-order occurrence the alias denotes.
  ## Only alias applications whose arguments or body mention a
  ## target unfold (an unrelated alias payload keeps its name);
  ## unfolding recurses into subterms (`Option (OptOf (Tree n))`)
  ## and through alias chains, bounded by `depth`. A negative
  ## alias (`NegOf A = A -> Nat`) unfolds to a Pi domain
  ## mentioning the family and is rejected by name downstream.
  ## An alias whose telescope arity does not match the
  ## application (implicit arguments omitted at the surface)
  ## does not unfold and keeps the named indirect rejection.
  if t.isNil or depth <= 0: return t
  proc mentionsTarget(u: PreTerm): bool =
    for target in targets:
      if mentionsFam(u, target): return true
    false
  let spine = flattenAppSpine(t)
  if spine.len > 0 and spine[0].kind == pkVar and
      spine[0].name in aliases and spine[0].name notin bound:
    let alias = aliases[spine[0].name]
    let args = spine[1 .. ^1]
    if args.len == alias.tele.len and
        (mentionsTarget(t) or mentionsTarget(alias.body)):
      var subs: seq[(string, PreTerm)] = @[]
      for i, binder in alias.tele:
        subs.add((binder.name,
          unfoldTypeAliases(args[i], targets, aliases, depth - 1,
            bound)))
      var fresh = 0
      let unfolded = substPreN(alias.body, subs, fresh)
      return unfoldTypeAliases(unfolded, targets, aliases, depth - 1,
        bound)
  result = PreTerm(loc: t.loc, kind: t.kind, name: t.name,
    holeName: t.holeName, impl: t.impl, erased: t.erased,
    qty: t.qty, intVal: t.intVal)
  if not t.c1.isNil:
    result.c1 = unfoldTypeAliases(t.c1, targets, aliases, depth, bound)
  if not t.c2.isNil:
    let innerBound = if t.kind in {pkPi, pkSigma, pkLam} and
        t.name.len > 0: bound & t.name else: bound
    result.c2 = unfoldTypeAliases(t.c2, targets, aliases, depth,
      innerBound)
  if not t.c3.isNil:
    let innerBound = if t.kind == pkLet and t.name.len > 0:
        bound & t.name else: bound
    result.c3 = unfoldTypeAliases(t.c3, targets, aliases, depth,
      innerBound)

proc normalizeDataDeclAliases(d: SurfDecl, targets: seq[string],
    ms: MetaStore): SurfDecl =
  ## Rewrite constructor field types through
  ## `unfoldTypeAliases` before any classification or code
  ## generation reads them. The constructor's checked type is
  ## definitionally unchanged (alias unfolding is delta).
  result = d
  if ms.typeAliases.len == 0: return
  for ci in 0 ..< result.ctors.len:
    for fi in 0 ..< result.ctors[ci].tele.len:
      result.ctors[ci].tele[fi].ty = unfoldTypeAliases(
        result.ctors[ci].tele[fi].ty, targets, ms.typeAliases, 32)

proc checkFamIndices(idxs: seq[PreTerm], famName, ctorName, where: string,
                     loc: Loc) =
  ## Issue #33: the family may not occur inside its own index terms —
  ## neither in a constructor's return-type indices nor in the indices of
  ## a family-headed argument type. An occurrence there is not strictly
  ## positive: it smuggles the family into a term position of its own
  ## defining equation (cf. the domain-position check in splitCtorArg).
  ## Rejected conservatively; a full nested-inductive-through-indices
  ## analysis is left for a follow-up (see decisions.org).
  for idx in idxs:
    if mentionsFam(idx, famName):
      raise elabErr(loc, "constructor '" & ctorName & "': the family '" &
        famName & "' occurs in " & where & " (not strictly positive)")

proc splitCtorArg(argTy: PreTerm, famName, ctorName, argName: string,
                  nParams: int, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil):
    tuple[tele: seq[tuple[name: string, ty: PreTerm]],
          indices: seq[PreTerm], container: ContainerOcc] =
  ## Issue #113: split a constructor argument type into its leading Pi
  ## telescope and the family indices of its head. The head must be a
  ## direct application of the family (first-order case: empty telescope),
  ## a container occurrence of it at arbitrary depth (#581:
  ## Option/List/Vec/Sigma layers around a member, empty
  ## telescope), and the telescope domains
  ## must not mention the family (strict positivity). Raises accurate
  ## errors naming the offending argument — the old
  ## `extractIndices`-only path reported these as "constructor return
  ## type must be the family", which was misleading.
  var tele: seq[tuple[name: string, ty: PreTerm]] = @[]
  var head = argTy
  while head.kind == pkPi:
    tele.add((head.name, head.c1))
    head = head.c2
  for (bn, bty) in tele:
    if mentionsFam(bty, famName):
      raise elabErr(loc, "constructor '" & ctorName & "' argument '" &
        argName & "': the family '" & famName &
        "' occurs in the domain of a higher-order argument " &
        "(not strictly positive)")
  if tele.len == 0:
    let container = classifyContainerOcc(head,
      @[(name: famName, nParams: nParams, indexArity: -1)], wrappers)
    if container.kind.len > 0:
      return (tele, container.indices, container)
  let spine = flattenAppSpine(head)
  if spine.len == 0 or spine[0].kind != pkVar or spine[0].name != famName:
    raise elabErr(loc, "constructor '" & ctorName & "' argument '" &
      argName & "': the family '" & famName &
      "' must occur as a direct application to indices or under " &
      "Option/List/Vec/Sigma containers or a positive " &
      "uniform-parameter wrapper datatype " &
      "(indirect occurrences are not supported)")
  if spine.len < 1 + nParams:
    raise elabErr(loc, "constructor '" & ctorName & "' argument '" &
      argName & "': family application is missing parameters")
  # Issue #33: the family may not occur inside the indices of a
  # family-headed argument type either (not strictly positive).
  checkFamIndices(spine[1 + nParams .. ^1], famName, ctorName,
                  "an index of argument '" & argName & "'", loc)
  (tele, spine[1 + nParams .. ^1], ContainerOcc())

proc freshenHoTele(tele: seq[tuple[name: string, ty: PreTerm]],
                   taken: var seq[string], loc: Loc):
    tuple[tele: seq[tuple[name: string, ty: PreTerm]], names: seq[string],
          subst: seq[(string, PreTerm)]] =
  ## Issue #113: rename a higher-order argument's Pi telescope binders to
  ## names fresh w.r.t. `taken` (chosen names are added to `taken`),
  ## substituting earlier binders in later domain types (capture-avoiding
  ## via substPreN). Anonymous binders get a real name so the generated
  ## induction hypothesis and computation-rule lambda can apply the
  ## argument to them. The returned `subst` maps original binder names to
  ## freshened variables (replace-on-shadow, matching surface scoping) for
  ## use on index terms mentioning the telescope binders.
  var subs: seq[(string, PreTerm)] = @[]
  var fresh = 0
  var names: seq[string] = @[]
  var outTele: seq[tuple[name: string, ty: PreTerm]] = @[]
  for (bn, bty) in tele:
    var nb = if bn == "_" or bn.len == 0: "x" else: bn
    while nb in taken: nb &= "'"
    taken.add(nb)
    let btySub = substPreN(bty, subs, fresh)
    let rv = mkVar(nb, loc)
    var replaced = false
    for k in 0 ..< subs.len:
      if subs[k][0] == bn:
        subs[k] = (bn, rv)
        replaced = true
    if not replaced:
      subs.add((bn, rv))
    names.add(nb)
    outTele.add((nb, btySub))
  (outTele, names, subs)


proc elimNameFor*(dname: string): string =
  result = dname
  if result.len > 0:
    result[0] = result[0].toLowerAscii()
  result &= "Elim"

proc famAppPre(famName: string, params: seq[tuple[name: string, ty: PreTerm, impl: bool, erased: bool, qty: Qty]],
               idxTerms: seq[PreTerm], loc: Loc): PreTerm =
  result = mkVar(famName, loc)
  for p in params: result = mkApp(result, mkVar(p.name, loc), loc)
  for t in idxTerms: result = mkApp(result, t, loc)

proc containerElemTy(occ: ContainerOcc, loc: Loc): PreTerm =
  result = mkVar(occ.target, loc)
  for param in occ.params: result = mkApp(result, param, loc)
  for idx in occ.indices: result = mkApp(result, idx, loc)
  for j in countdown(occ.hoTele.high, 0):
    result = mkPi(occ.hoTele[j].name, occ.hoTele[j].ty, result, loc)

proc wrapperAppPre(occ: ContainerOcc, memberTy: PreTerm,
    loc: Loc): PreTerm =
  ## The wrapper application at a member instantiation (#581):
  ## the member argument replaced by `memberTy`, payload
  ## parameter arguments as recorded.
  result = mkVar(occ.wrapperName, loc)
  if occ.wrapperArgs.len == 0:
    return mkApp(result, memberTy, loc)
  for index, arg in occ.wrapperArgs:
    result = mkApp(result,
      if index == occ.wrapperMember: memberTy else: arg, loc)

proc substWrapperParams(occ: ContainerOcc, memberTy: PreTerm,
    t: PreTerm): PreTerm =
  ## Substitute a wrapper constructor field type at the
  ## recorded instantiation (#581): the member parameter by
  ## `memberTy`, payload parameters by their arguments.
  var subs: seq[(string, PreTerm)] = @[]
  for index, paramName in occ.wrapperParams:
    subs.add((paramName,
      if index == occ.wrapperMember: memberTy
      elif index < occ.wrapperArgs.len: occ.wrapperArgs[index]
      else: mkVar(paramName, t.loc)))
  if subs.len == 0:
    subs.add((occ.wrapperParam, memberTy))
  var fresh = 0
  substPreN(t, subs, fresh)

proc containerFieldTy(occ: ContainerOcc, loc: Loc): PreTerm =
  ## The field type one occurrence layer denotes, reconstructing
  ## deeper layers recursively (the leaf is the target
  ## application).
  let innerTy = if occ.inner.isNil: containerElemTy(occ, loc)
    else: containerFieldTy(occ.inner[], loc)
  case occ.kind
  of "Option", "List":
    result = mkApp(mkVar(occ.kind, loc), innerTy, loc)
  of "Vec":
    result = mkApp(mkApp(mkVar("Vec", loc), innerTy, loc),
      occ.vecLen, loc)
  of "Sigma":
    result = if occ.sigmaMemberFirst:
        mkSigma(occ.sigmaBinder, innerTy, occ.sigmaOther, loc)
      else:
        mkSigma(occ.sigmaBinder, occ.sigmaOther, innerTy, loc)
  of "Wrapper":
    result = wrapperAppPre(occ, innerTy, loc)
  else:
    result = innerTy

proc substContainerOcc(occ: ContainerOcc, name: string,
    repl: PreTerm): ContainerOcc =
  ## Substitute a Sigma binder through a deeper occurrence: the
  ## leaf indices, Vec lengths, and Sigma other components may
  ## mention it.
  var fresh = 0
  result = occ
  # Higher-order leaf telescope (#581): a telescope binder
  # shadowing `name` scopes over later domains and the leaf
  # indices, so substitution stops there.
  var shadowed = false
  result.hoTele = @[]
  for binder in occ.hoTele:
    result.hoTele.add((binder.name,
      if shadowed: binder.ty
      else: substPre(binder.ty, name, repl, fresh)))
    if binder.name == name: shadowed = true
  result.params = @[]
  for param in occ.params:
    result.params.add(
      if shadowed: param else: substPre(param, name, repl, fresh))
  result.indices = @[]
  for idx in occ.indices:
    result.indices.add(
      if shadowed: idx else: substPre(idx, name, repl, fresh))
  if not occ.vecLen.isNil:
    result.vecLen = substPre(occ.vecLen, name, repl, fresh)
  if not occ.sigmaOther.isNil:
    result.sigmaOther = substPre(occ.sigmaOther, name, repl, fresh)
  result.wrapperArgs = @[]
  for arg in occ.wrapperArgs:
    result.wrapperArgs.add(substPre(arg, name, repl, fresh))
  result.wrapperCtors = @[]
  for ctor in occ.wrapperCtors:
    var fields: seq[tuple[name: string, kind: string,
        ty: PreTerm, occ: ContainerOcc, impl: bool,
        erased: bool]] = @[]
    for field in ctor.fields:
      fields.add((field.name, field.kind,
        substPre(field.ty, name, repl, fresh),
        if field.occ.kind.len > 0 or field.occ.hoTele.len > 0:
          substContainerOcc(field.occ, name, repl)
        else: field.occ, field.impl, field.erased))
    result.wrapperCtors.add((ctor.name, fields))
  if not occ.inner.isNil:
    result.inner = new ContainerOcc
    result.inner[] = substContainerOcc(occ.inner[], name, repl)

type MotiveFn = proc(indices: seq[PreTerm], elem: PreTerm): PreTerm {.closure.}
  ## A motive as a function of indices and element: eliminator
  ## generation passes `C indices elem`; clause compilation passes
  ## its motive body with the index binders substituted (the body
  ## does not mention the element).

proc namedMotiveFn(motiveName: string, loc: Loc): MotiveFn =
  result = proc(indices: seq[PreTerm], elem: PreTerm): PreTerm =
    result = mkVar(motiveName, loc)
    for idx in indices:
      result = mkApp(result, idx, loc)
    result = mkApp(result, elem, loc)

proc containerLeafIhTyM(occ: ContainerOcc, motiveFn: MotiveFn,
    elem: PreTerm, taken: var seq[string], loc: Loc): PreTerm =
  ## Leaf induction-hypothesis type (#581): the motive at the
  ## element, or for a higher-order leaf `Pi tele. C indices
  ## (elem tele...)` with the telescope freshened.
  let (freshTele, hoNames, hoSubst) =
    freshenHoTele(occ.hoTele, taken, loc)
  var fresh = 0
  var elemApp = elem
  for hn in hoNames:
    elemApp = mkApp(elemApp, mkVar(hn, loc), loc)
  result = motiveFn(substPreSeq(occ.indices, hoSubst, fresh), elemApp)
  for j in countdown(freshTele.high, 0):
    result = mkPi(freshTele[j].name, freshTele[j].ty, result, loc)

proc containerLeafIhTy(occ: ContainerOcc, motiveName: string,
    elem: PreTerm, taken: var seq[string], loc: Loc): PreTerm =
  containerLeafIhTyM(occ, namedMotiveFn(motiveName, loc), elem, taken, loc)

proc containerLeafIhTerm(occ: ContainerOcc, elem: PreTerm,
    elimCall: proc(indices: seq[PreTerm], scrut: PreTerm): PreTerm,
    taken: var seq[string], loc: Loc): PreTerm =
  ## Leaf IH contractum (#581): the eliminator at the element,
  ## or for a higher-order leaf `lam tele. elim indices
  ## (elem tele...)`.
  let (freshTele, hoNames, hoSubst) =
    freshenHoTele(occ.hoTele, taken, loc)
  var fresh = 0
  var elemApp = elem
  for hn in hoNames:
    elemApp = mkApp(elemApp, mkVar(hn, loc), loc)
  result = elimCall(substPreSeq(occ.indices, hoSubst, fresh),
    elemApp)
  for j in countdown(freshTele.high, 0):
    result = mkLam(freshTele[j].name, freshTele[j].ty, result, loc)

proc containerIhTyM(occ: ContainerOcc, motiveFn: MotiveFn,
    field: PreTerm, taken: var seq[string], loc: Loc): PreTerm =
  ## Induction-hypothesis type for a container field (#581):
  ## each Option/List/Vec layer maps over existential packages
  ## `Sig(p: InnerTy, IhTy p)` (the motive result mentions the
  ## element, so a plain container of motive results cannot be
  ## typed; packaging element and hypothesis is the standard
  ## nested-induction hypothesis), and a Sigma layer is the
  ## inner hypothesis at the member component (the dependent
  ## index's Sigma binder replaced by the first projection).
  case occ.kind
  of "Option", "List", "Vec", "Wrapper":
    var pName = "__eponym_container_elem"
    while pName in taken: pName &= "_"
    taken.add(pName)
    let elemTy = if occ.inner.isNil: containerElemTy(occ, loc)
      else: containerFieldTy(occ.inner[], loc)
    let elemIh = if occ.inner.isNil or occ.inner[].kind.len == 0:
        containerLeafIhTyM(
          if occ.inner.isNil: occ else: occ.inner[],
          motiveFn, mkVar(pName, loc), taken, loc)
      else:
        containerIhTyM(occ.inner[], motiveFn, mkVar(pName, loc),
          taken, loc)
    let packageTy = mkSigma(pName, elemTy, elemIh, loc)
    case occ.kind
    of "Wrapper":
      result = wrapperAppPre(occ, packageTy, loc)
    of "Option", "List":
      result = mkApp(mkVar(occ.kind, loc), packageTy, loc)
    else:
      result = mkApp(mkApp(mkVar("Vec", loc), packageTy, loc),
        occ.vecLen, loc)
  of "Sigma":
    let member = if occ.sigmaMemberFirst: mkFst(field, loc)
      else: mkSnd(field, loc)
    if occ.inner.isNil:
      let leaf = if occ.sigmaMemberFirst: occ
        else: substContainerOcc(occ, occ.sigmaBinder,
          mkFst(field, loc))
      result = containerLeafIhTyM(leaf, motiveFn, member,
        taken, loc)
    else:
      let inner = if occ.sigmaMemberFirst: occ.inner[]
        else: substContainerOcc(occ.inner[], occ.sigmaBinder,
          mkFst(field, loc))
      result = containerIhTyM(inner, motiveFn, member, taken, loc)
  else:
    raise elabErr(loc, "internal: container IH for kind '" & occ.kind & "'")


proc containerIhTy(occ: ContainerOcc, motiveName: string,
    field: PreTerm, taken: var seq[string], loc: Loc): PreTerm =
  containerIhTyM(occ, namedMotiveFn(motiveName, loc), field, taken, loc)

proc containerIhTerm(occ: ContainerOcc, motiveName: string,
    field: PreTerm,
    elimCall: proc(indices: seq[PreTerm], scrut: PreTerm): PreTerm,
    taken: var seq[string], loc: Loc): PreTerm =
  ## Reduction contractum for a container field's IH (#581): map
  ## the inner hypothesis over each Option/List/Vec layer,
  ## packaging each element with its hypothesis; a Sigma layer
  ## is the inner hypothesis at the member component.
  ## `elimCall` builds the target-family eliminator application
  ## (parameters, motives, methods, indices, scrutinee) for one
  ## leaf element.
  proc freshName(base: string, taken: var seq[string]): string =
    result = base
    while result in taken: result &= "_"
    taken.add(result)
  case occ.kind
  of "Option", "List", "Vec", "Wrapper":
    let elemTy = if occ.inner.isNil: containerElemTy(occ, loc)
      else: containerFieldTy(occ.inner[], loc)
    var packageTaken = taken
    var pName = "__eponym_container_elem"
    while pName in packageTaken: pName &= "_"
    packageTaken.add(pName)
    let elemIhTy = if occ.inner.isNil or occ.inner[].kind.len == 0:
        containerLeafIhTy(
          if occ.inner.isNil: occ else: occ.inner[],
          motiveName, mkVar(pName, loc), packageTaken, loc)
      else:
        containerIhTy(occ.inner[], motiveName, mkVar(pName, loc),
          packageTaken, loc)
    let packageTy = mkSigma(pName, elemTy, elemIhTy, loc)
    proc elemIhValue(value: PreTerm,
        taken: var seq[string]): PreTerm =
      if occ.inner.isNil or occ.inner[].kind.len == 0:
        containerLeafIhTerm(
          if occ.inner.isNil: occ else: occ.inner[],
          value, elimCall, taken, loc)
      else:
        containerIhTerm(occ.inner[], motiveName,
          value, elimCall, taken, loc)
    proc elemIh(elemName: string, taken: var seq[string]): PreTerm =
      elemIhValue(mkVar(elemName, loc), taken)
    case occ.kind
    of "Wrapper":
      # Nested-inductive wrapper (#581): fold the wrapper with
      # a constant motive, rebuilding each constructor with
      # member fields packaged with their hypothesis and
      # recursive fields replaced by theirs.
      let wName = freshName("__eponym_wrapper_value", taken)
      let motive = mkLam(wName,
        wrapperAppPre(occ, elemTy, loc),
        wrapperAppPre(occ, packageTy, loc), loc)
      proc fieldMap(fieldOcc: ContainerOcc, fieldVal,
          ihVal: PreTerm, recursive: bool,
          subs: seq[(string, PreTerm)],
          taken: var seq[string]): PreTerm =
        ## Rebuild a wrapper constructor field at the package
        ## instantiation (#581): a member-container field
        ## (`Option A`) maps its elements to packages; a
        ## recursive-container field (`Option (Wrap A)`) maps
        ## the eliminator's package hypothesis to the mapped
        ## wrapper values. Sigma other components copy from
        ## the field value.
        if fieldOcc.kind.len == 0:
          if recursive:
            return ihVal
          return mkPair(fieldVal, elemIhValue(fieldVal, taken),
            loc)
        let innerOcc = if fieldOcc.inner.isNil:
            ContainerOcc(target: fieldOcc.target,
              params: fieldOcc.params,
              indices: fieldOcc.indices)
          else: fieldOcc.inner[]
        let innerRawTy = containerFieldTy(innerOcc, loc)
        let innerElemTy = substWrapperParams(occ, elemTy,
          innerRawTy)
        let innerPackageTy = substWrapperParams(occ,
          packageTy, innerRawTy)
        case fieldOcc.kind
        of "Option", "List", "Vec":
          let scrutElemTy = if recursive:
              var pTaken = taken
              var pName = "__eponym_wrapper_pkg"
              while pName in pTaken: pName &= "_"
              mkSigma(pName, innerElemTy, innerPackageTy, loc)
            else: innerElemTy
          let scrut = if recursive: ihVal else: fieldVal
          proc mappedElem(eName: string,
              taken: var seq[string]): PreTerm =
            if recursive:
              fieldMap(innerOcc, mkFst(mkVar(eName, loc), loc),
                mkSnd(mkVar(eName, loc), loc), true, subs, taken)
            else:
              fieldMap(innerOcc, mkVar(eName, loc), nil, false,
                subs, taken)
          case fieldOcc.kind
          of "Option":
            let oName = freshName("__eponym_wrapper_opt", taken)
            let eName = freshName("__eponym_wrapper_elem", taken)
            let optMotive = mkLam(oName,
              mkApp(mkVar("Option", loc), scrutElemTy, loc),
              mkApp(mkVar("Option", loc), innerPackageTy, loc),
              loc)
            let someMethod = mkLam(eName, scrutElemTy,
              mkApp(mkApp(mkVar("some", loc), innerPackageTy,
                loc), mappedElem(eName, taken), loc), loc)
            result = mkVar("optionElim", loc)
            for arg in [scrutElemTy, optMotive,
                mkApp(mkVar("none", loc), innerPackageTy, loc),
                someMethod, scrut]:
              result = mkApp(result, arg, loc)
          of "List":
            let xsName = freshName("__eponym_wrapper_list", taken)
            let xName = freshName("__eponym_wrapper_elem", taken)
            let tlName = freshName("__eponym_wrapper_tail", taken)
            let ihName = freshName("__eponym_wrapper_ih", taken)
            let listMotive = mkLam(xsName,
              mkApp(mkVar("List", loc), scrutElemTy, loc),
              mkApp(mkVar("List", loc), innerPackageTy, loc), loc)
            let consMethod = mkLam(xName, scrutElemTy,
              mkLam(tlName,
                mkApp(mkVar("List", loc), scrutElemTy, loc),
                mkLam(ihName,
                  mkApp(mkVar("List", loc), innerPackageTy, loc),
                  mkApp(mkApp(mkApp(mkVar("cons", loc),
                    innerPackageTy, loc),
                    mappedElem(xName, taken), loc),
                    mkVar(ihName, loc), loc), loc), loc), loc)
            result = mkVar("listElim", loc)
            for arg in [scrutElemTy, listMotive,
                mkApp(mkVar("nil", loc), innerPackageTy, loc),
                consMethod, scrut]:
              result = mkApp(result, arg, loc)
          else:
            let iName = freshName("__eponym_wrapper_len", taken)
            let vName = freshName("__eponym_wrapper_vec", taken)
            let xName = freshName("__eponym_wrapper_elem", taken)
            let xsName = freshName("__eponym_wrapper_tail", taken)
            let ihName = freshName("__eponym_wrapper_ih", taken)
            let vecMotive = mkLam(iName, mkVar("Nat", loc),
              mkLam(vName,
                mkApp(mkApp(mkVar("Vec", loc), scrutElemTy, loc),
                  mkVar(iName, loc), loc),
                mkApp(mkApp(mkVar("Vec", loc), innerPackageTy,
                  loc), mkVar(iName, loc), loc), loc), loc)
            let consMethod = mkLam(iName, mkVar("Nat", loc),
              mkLam(xName, scrutElemTy,
                mkLam(xsName,
                  mkApp(mkApp(mkVar("Vec", loc), scrutElemTy,
                    loc), mkVar(iName, loc), loc),
                  mkLam(ihName,
                    mkApp(mkApp(mkVar("Vec", loc),
                      innerPackageTy, loc), mkVar(iName, loc),
                      loc),
                    mkApp(mkApp(mkApp(mkApp(mkVar("cons", loc),
                      innerPackageTy, loc), mkVar(iName, loc),
                      loc), mappedElem(xName, taken), loc),
                      mkVar(ihName, loc), loc), loc), loc), loc),
                loc)
            result = mkVar("vecElim", loc)
            var lenFresh = 0
            for arg in [scrutElemTy, vecMotive,
                mkApp(mkVar("nil", loc), innerPackageTy, loc),
                consMethod,
                substPreN(fieldOcc.vecLen, subs, lenFresh), scrut]:
              result = mkApp(result, arg, loc)
        of "Sigma":
          let memberVal = if fieldOcc.sigmaMemberFirst:
              mkFst(fieldVal, loc)
            else: mkSnd(fieldVal, loc)
          let otherVal = if fieldOcc.sigmaMemberFirst:
              mkSnd(fieldVal, loc)
            else: mkFst(fieldVal, loc)
          # A dependent inner Vec length reads the Sigma
          # binder (`Sig(m: Nat, Vec A m)`): substitute the
          # stored other component before recursing, or the
          # binder is free in the contractum.
          var innerSubs = subs
          if not fieldOcc.sigmaMemberFirst and
              fieldOcc.sigmaBinder.len > 0:
            # Innermost binder first: a nested Sigma reusing
            # the name shadows the outer substitution.
            innerSubs = @[(fieldOcc.sigmaBinder, otherVal)] & subs
          let mapped = fieldMap(innerOcc, memberVal, ihVal,
            recursive, innerSubs, taken)
          result = if fieldOcc.sigmaMemberFirst:
              mkPair(mapped, otherVal, loc)
            else:
              mkPair(otherVal, mapped, loc)
        else:
          raise elabErr(loc, "internal: wrapper field map for " &
            "kind '" & fieldOcc.kind & "'")
      var methods: seq[PreTerm] = @[]
      for ctor in occ.wrapperCtors:
        var binders: seq[tuple[name: string, ty: PreTerm,
            impl: bool, erased: bool]] = @[]
        var args: seq[PreTerm] = @[]
        # Constructor field binders rename to fresh method
        # binders; later field types (a Vec length mentioning
        # an earlier field) substitute through this map.
        var subs: seq[(string, PreTerm)] = @[]
        proc substBinders(t: PreTerm): PreTerm =
          var fresh = 0
          substPreN(t, subs, fresh)
        for field in ctor.fields:
          let fName = freshName("__eponym_wrapper_field", taken)
          case field.kind
          of "member":
            binders.add((fName, elemTy, field.impl,
              field.erased))
            args.add(mkPair(mkVar(fName, loc),
              elemIh(fName, taken), loc))
          of "memberHo":
            # Higher-order member field (`k : Nat -> A`,
            # #581): the package field is
            # `lam tele => (k tele, IH (k tele))` at
            # `Pi tele. Sig(q: Elem, C q)`.
            binders.add((fName, substBinders(
              substWrapperParams(occ, elemTy, field.ty)),
              field.impl, field.erased))
            let (freshTele, hoNames, _) =
              freshenHoTele(field.occ.hoTele, taken, loc)
            var produced = mkVar(fName, loc)
            for hn in hoNames:
              produced = mkApp(produced, mkVar(hn, loc), loc)
            var packaged = mkPair(produced,
              elemIhValue(produced, taken), loc)
            for j in countdown(freshTele.high, 0):
              packaged = mkLam(freshTele[j].name,
                freshTele[j].ty, packaged, loc)
            args.add(packaged)
          of "recursive":
            binders.add((fName,
              wrapperAppPre(occ, elemTy, loc), field.impl,
              field.erased))
            let ihName = freshName("__eponym_wrapper_ih", taken)
            binders.add((ihName,
              wrapperAppPre(occ, packageTy, loc), false,
              false))
            args.add(mkVar(ihName, loc))
          of "memberContainer":
            binders.add((fName, substBinders(
              substWrapperParams(occ, elemTy, field.ty)),
              field.impl, field.erased))
            args.add(fieldMap(field.occ, mkVar(fName, loc), nil,
              false, subs, taken))
          of "recursiveContainer":
            binders.add((fName, substBinders(
              substWrapperParams(occ, elemTy, field.ty)),
              field.impl, field.erased))
            let ihName = freshName("__eponym_wrapper_ih", taken)
            let motiveFn: MotiveFn = proc(indices: seq[PreTerm],
                elem: PreTerm): PreTerm =
              wrapperAppPre(occ, packageTy, loc)
            var ihTaken = taken
            let ihTy = substBinders(substWrapperParams(occ,
              elemTy, containerIhTyM(field.occ, motiveFn,
                mkVar(fName, loc), ihTaken, loc)))
            binders.add((ihName, ihTy, false, false))
            args.add(fieldMap(field.occ, mkVar(fName, loc),
              mkVar(ihName, loc), true, subs, taken))
          else:
            binders.add((fName, substBinders(
              substWrapperParams(occ, elemTy, field.ty)),
              field.impl, field.erased))
            args.add(mkVar(fName, loc))
          subs.add((field.name, mkVar(fName, loc)))
        var body = mkVar(ctor.name, loc)
        if occ.wrapperArgs.len == 0:
          body = mkApp(body, packageTy, loc)
        else:
          for index, wrapperArg in occ.wrapperArgs:
            body = mkApp(body,
              if index == occ.wrapperMember: packageTy
              else: wrapperArg, loc)
        for arg in args:
          body = mkApp(body, arg, loc)
        for j in countdown(binders.high, 0):
          body = mkLam(binders[j].name, binders[j].ty, body, loc,
            binders[j].impl, binders[j].erased,
            if binders[j].erased: q0 else: qOmega)
        methods.add(body)
      result = mkVar(elimNameFor(occ.wrapperName), loc)
      if occ.wrapperArgs.len == 0:
        result = mkApp(result, elemTy, loc)
      else:
        for index, wrapperArg in occ.wrapperArgs:
          result = mkApp(result,
            if index == occ.wrapperMember: elemTy
            else: wrapperArg, loc)
      result = mkApp(result, motive, loc)
      for meth in methods:
        result = mkApp(result, meth, loc)
      result = mkApp(result, field, loc)
    of "Option":
      let oName = freshName("__eponym_container_opt", taken)
      let eName = freshName("__eponym_container_elem", taken)
      let motive = mkLam(oName,
        mkApp(mkVar("Option", loc), elemTy, loc),
        mkApp(mkVar("Option", loc), packageTy, loc), loc)
      let someMethod = mkLam(eName, elemTy,
        mkApp(mkApp(mkVar("some", loc), packageTy, loc),
          mkPair(mkVar(eName, loc), elemIh(eName, taken), loc), loc), loc)
      result = mkVar("optionElim", loc)
      for arg in [elemTy, motive,
          mkApp(mkVar("none", loc), packageTy, loc), someMethod,
          field]:
        result = mkApp(result, arg, loc)
    of "List":
      let xsName = freshName("__eponym_container_list", taken)
      let xName = freshName("__eponym_container_elem", taken)
      let tlName = freshName("__eponym_container_tail", taken)
      let ihName = freshName("__eponym_container_ih", taken)
      let motive = mkLam(xsName,
        mkApp(mkVar("List", loc), elemTy, loc),
        mkApp(mkVar("List", loc), packageTy, loc), loc)
      let consMethod = mkLam(xName, elemTy,
        mkLam(tlName, mkApp(mkVar("List", loc), elemTy, loc),
          mkLam(ihName, mkApp(mkVar("List", loc), packageTy, loc),
            mkApp(mkApp(mkApp(mkVar("cons", loc), packageTy, loc),
              mkPair(mkVar(xName, loc), elemIh(xName, taken), loc), loc),
              mkVar(ihName, loc), loc), loc), loc), loc)
      result = mkVar("listElim", loc)
      for arg in [elemTy, motive,
          mkApp(mkVar("nil", loc), packageTy, loc), consMethod,
          field]:
        result = mkApp(result, arg, loc)
    else:
      let iName = freshName("__eponym_container_len", taken)
      let vName = freshName("__eponym_container_vec", taken)
      let xName = freshName("__eponym_container_elem", taken)
      let xsName = freshName("__eponym_container_tail", taken)
      let ihName = freshName("__eponym_container_ih", taken)
      let motive = mkLam(iName, mkVar("Nat", loc),
        mkLam(vName,
          mkApp(mkApp(mkVar("Vec", loc), elemTy, loc),
            mkVar(iName, loc), loc),
          mkApp(mkApp(mkVar("Vec", loc), packageTy, loc),
            mkVar(iName, loc), loc), loc), loc)
      let consMethod = mkLam(iName, mkVar("Nat", loc),
        mkLam(xName, elemTy,
          mkLam(xsName,
            mkApp(mkApp(mkVar("Vec", loc), elemTy, loc),
              mkVar(iName, loc), loc),
            mkLam(ihName,
              mkApp(mkApp(mkVar("Vec", loc), packageTy, loc),
                mkVar(iName, loc), loc),
              mkApp(mkApp(mkApp(mkApp(mkVar("cons", loc), packageTy, loc),
                mkVar(iName, loc), loc),
                mkPair(mkVar(xName, loc), elemIh(xName, taken), loc), loc),
                mkVar(ihName, loc), loc), loc), loc), loc), loc)
      result = mkVar("vecElim", loc)
      for arg in [elemTy, motive,
          mkApp(mkVar("nil", loc), packageTy, loc), consMethod,
          occ.vecLen, field]:
        result = mkApp(result, arg, loc)
  of "Sigma":
    let member = if occ.sigmaMemberFirst: mkFst(field, loc)
      else: mkSnd(field, loc)
    if occ.inner.isNil:
      let leaf = if occ.sigmaMemberFirst: occ
        else: substContainerOcc(occ, occ.sigmaBinder,
          mkFst(field, loc))
      result = containerLeafIhTerm(leaf, member, elimCall,
        taken, loc)
    else:
      let inner = if occ.sigmaMemberFirst: occ.inner[]
        else: substContainerOcc(occ.inner[], occ.sigmaBinder,
          mkFst(field, loc))
      result = containerIhTerm(inner, motiveName, member,
        elimCall, taken, loc)
  else:
    raise elabErr(loc, "internal: container IH term for kind '" &
      occ.kind & "'")

proc genElimTy(d: SurfDecl, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil):
    tuple[ty: PreTerm, methodNames: seq[string]] =
  ## Generate the eliminator type PreTerm and the method binder names.
  let famName = d.dname
  let (indexTele, _) = flattenPiPre(d.indexTy)
  var indexNames: seq[string] = @[]
  for i in 0 ..< indexTele.len:
    indexNames.add("i" & $i)
  # Issue #112: later index domains may mention earlier index binders
  # (dependent index telescopes, e.g. `Pi (n : Nat). VExpr n -> Type 0`).
  # The eliminator renames binders to i0, i1, ..., so substitute the
  # old names for the generated ones across the telescope; a no-op for
  # non-dependent telescopes. Capture-avoiding via substPreN (a domain
  # that binds an iN name itself is renamed internally).
  var idxSubs: seq[(string, PreTerm)] = @[]
  var idxFresh = 0
  var indexTys: seq[PreTerm] = @[]
  for i in 0 ..< indexTele.len:
    indexTys.add(substPreN(indexTele[i].ty, idxSubs, idxFresh))
    idxSubs.add((indexTele[i].name, mkVar(indexNames[i], loc)))
  # C : Pi (idx...). F params idx -> Type 0
  var cTy = mkArrow(famAppPre(famName, d.params,
                             indexNames.mapIt(mkVar(it, loc)), loc),
                    mkUniv(loc), loc)
  for i in countdown(indexTele.high, 0):
    cTy = mkPi(indexNames[i], indexTys[i], cTy, loc)
  # methods, one per constructor
  var methodNames: seq[string] = @[]
  var methodTys: seq[PreTerm] = @[]
  for ci, ctor in d.ctors:
    let mName = "m" & $ci & "_" & ctor.name
    methodNames.add(mName)
    var teleVars: seq[PreTerm] = @[]
    for t in ctor.tele: teleVars.add(mkVar(t.name, loc))
    var ctorApp = mkVar(ctor.name, loc)
    for p in d.params: ctorApp = mkApp(ctorApp, mkVar(p.name, loc), loc)
    for v in teleVars: ctorApp = mkApp(ctorApp, v, loc)
    let retIndices = extractIndices(ctor.retTy, famName, d.params.len, ctor.cloc)
    var mRet = mkVar("C", loc)
    for ri in retIndices: mRet = mkApp(mRet, ri, loc)
    mRet = mkApp(mRet, ctorApp, loc)
    var mTy = mRet
    var ihCount = 0
    # Issue #113: names already bound in the method telescope; freshened
    # higher-order telescope binders must avoid all of these.
    var taken: seq[string] = @["C", "v"]
    for p in d.params: taken.add(p.name)
    for mn in methodNames: taken.add(mn)
    for iNm in indexNames: taken.add(iNm)
    for t in ctor.tele: taken.add(t.name)
    for i in countdown(ctor.tele.high, 0):
      let argTy = ctor.tele[i].ty
      let argName = ctor.tele[i].name
      if mentionsFam(argTy, famName):
        # Issue #113: split off a leading Pi telescope; the empty
        # telescope is the first-order case (identical to the old code).
        let (hoTele, argIndices, container) = splitCtorArg(argTy, famName,
                                               ctor.name, argName,
                                               d.params.len, ctor.cloc,
                                               wrappers)
        if container.kind.len > 0:
          # Nested container occurrence (#581): IH is the container
          # mapped over existential packages (Sigma: motive at the
          # member component).
          let ihTy = containerIhTy(container, "C", mkVar(argName, loc), taken, loc)
          let ihName = "ih" & $ihCount
          taken.add(ihName)
          mTy = mkPi(ihName, ihTy, mTy, loc)
          inc ihCount
          mTy = mkPi(argName, argTy, mTy, loc, ctor.tele[i].impl,
            ctor.tele[i].erased, ctor.tele[i].qty)
          continue
        let (freshTele, hoNames, hoSubst) =
          freshenHoTele(hoTele, taken, ctor.cloc)
        var fresh = 0
        # Indices may mention the telescope binders (#113: e.g. an index
        # computed from a bound value); freshen them too.
        let argIndicesSub = substPreSeq(argIndices, hoSubst, fresh)
        var ihTy = mkVar("C", loc)
        for ai in argIndicesSub: ihTy = mkApp(ihTy, ai, loc)
        var kApp = mkVar(argName, loc)
        for hn in hoNames: kApp = mkApp(kApp, mkVar(hn, ctor.cloc), loc)
        ihTy = mkApp(ihTy, kApp, loc)
        # Higher-order induction hypothesis:
        #   ih : Pi (x1:A1)...(xn:An). C idx (k x1 ... xn)
        # Issue #66: generated IH binders are unrestricted (qOmega), like
        # the rest of the generated method telescope.
        for j in countdown(freshTele.high, 0):
          ihTy = mkPi(freshTele[j].name, freshTele[j].ty, ihTy, ctor.cloc)
        let ihName = "ih" & $ihCount
        taken.add(ihName)
        mTy = mkPi(ihName, ihTy, mTy, loc)
        inc ihCount
      mTy = mkPi(argName, argTy, mTy, loc, ctor.tele[i].impl,
        ctor.tele[i].erased, ctor.tele[i].qty)
    methodTys.add(mTy)
  # Pi (params...)(C : cTy)(methods...)(idx...)(v : F params idx). C idx v
  var vTy = famAppPre(famName, d.params,
                      indexNames.mapIt(mkVar(it, loc)), loc)
  var body = mkVar("C", loc)
  for iNm in indexNames: body = mkApp(body, mkVar(iNm, loc), loc)
  body = mkApp(body, mkVar("v", loc), loc)
  var elimTy = mkPi("v", vTy, body, loc)
  for i in countdown(indexNames.high, 0):
    elimTy = mkPi(indexNames[i], indexTys[i], elimTy, loc)
  for i in countdown(methodNames.high, 0):
    elimTy = mkPi(methodNames[i], methodTys[i], elimTy, loc)
  elimTy = mkPi("C", cTy, elimTy, loc)
  for i in countdown(d.params.high, 0):
    elimTy = mkPi(d.params[i].name, d.params[i].ty, elimTy, d.daloc,
                  d.params[i].impl)
  (elimTy, methodNames)

proc mutualGeneratedNameBase(decls: seq[SurfDecl],
    globalNames: seq[string] = @[]): HashSet[string] =
  result = initHashSet[string]()
  for name in globalNames: result.incl(name)
  result.incl("Nat")
  result.incl("Bool")
  result.incl("Univ")
  result.incl("v")
  for d in decls:
    result.incl(d.dname)
    for ctor in d.ctors:
      result.incl(ctor.name)
      for field in ctor.tele: result.incl(field.name)

proc freshMutualName(base: string, used: var HashSet[string]): string =
  result = base
  while result in used: result.add("_")
  used.incl(result)

proc mutualMotiveNames(decls: seq[SurfDecl],
    globalNames: seq[string] = @[]): seq[string] =
  var used = mutualGeneratedNameBase(decls, globalNames)
  for i in 0 ..< decls.len:
    result.add(freshMutualName("__eponym_mutual_motive_" & $i, used))

proc mutualMethodNames(decls: seq[SurfDecl],
    globalNames: seq[string] = @[]): seq[string] =
  var used = mutualGeneratedNameBase(decls, globalNames)
  var i = 0
  for d in decls:
    for _ in d.ctors:
      result.add(freshMutualName("__eponym_mutual_method_" & $i, used))
      inc i

proc genMutualElimTy(decls: seq[SurfDecl], resultFamily: int,
    loc: Loc, motiveNames, methodNames, globalNames: seq[string],
    wrappers: ptr Table[string, SurfDecl] = nil):
    tuple[ty: PreTerm, methodNames: seq[string]] =
  ## A family-specific eliminator over the common group motives and methods.
  ## Every constructor contributes a method; direct group-recursive fields
  ## contribute an interleaved IH at that field's target family. A
  ## parameterized group (#867) binds its shared Univ parameter
  ## telescope first, before the motives, mirroring the single-family
  ## eliminator.
  var methodTys: seq[PreTerm] = @[]
  var methodIx = 0
  for familyIx, d in decls:
    for ctor in d.ctors:
      inc methodIx
      var ctorApp = mkVar(ctor.name, loc)
      for param in d.params:
        ctorApp = mkApp(ctorApp, mkVar(param.name, loc), loc)
      for field in ctor.tele:
        ctorApp = mkApp(ctorApp, mkVar(field.name, loc), loc)
      var mRet = mkVar(motiveNames[familyIx], loc)
      if mutualIndexArity(d) == 1:
        let retIndex = extractIndices(ctor.retTy, d.dname, d.params.len,
          ctor.cloc)[0]
        mRet = mkApp(mRet, retIndex, loc)
      mRet = mkApp(mRet, ctorApp, loc)
      var mTy = mRet
      var taken = mutualGeneratedNameBase(decls, globalNames)
      for name in motiveNames & methodNames: taken.incl(name)
      taken.incl("C")
      taken.incl("v")
      var ihCount = 0
      for fieldIx in countdown(ctor.tele.high, 0):
        let field = ctor.tele[fieldIx]
        let (target, hoTele, childIndex, container) =
          mutualRecursiveField(field.ty, decls, ctor.name, field.name,
            ctor.cloc, wrappers)
        if target.len > 0:
          var targetIx = -1
          for i, member in decls:
            if member.dname == target: targetIx = i
          if targetIx < 0:
            raise elabErr(ctor.cloc, "unknown mutual family '" & target & "'")
          if container.kind.len > 0:
            # Nested container occurrence (#581): IH is the
            # container mapped over existential packages at the
            # target motive.
            var takenSeq: seq[string] = @[]
            for name in taken: takenSeq.add(name)
            for f in ctor.tele: takenSeq.add(f.name)
            let ihTy = containerIhTy(container, motiveNames[targetIx],
              mkVar(field.name, loc), takenSeq, loc)
            let ihName = freshMutualName("__eponym_mutual_ih_" &
              $familyIx & "_" & $methodIx & "_" & $ihCount, taken)
            inc ihCount
            mTy = mkPi(ihName, ihTy, mTy, ctor.cloc)
            mTy = mkPi(field.name, field.ty, mTy, ctor.cloc,
              field.impl, field.erased, field.qty)
            continue
          # Higher-order field (#581): freshen the Pi telescope and
          # the IH is Pi tele. C_target index (field args), mirroring
          # the single-family #113 form.
          var takenSeq: seq[string] = @[]
          for name in taken: takenSeq.add(name)
          for f in ctor.tele: takenSeq.add(f.name)
          let (freshTele, hoNames, hoSubst) =
            freshenHoTele(hoTele, takenSeq, ctor.cloc)
          var fresh = 0
          var ihTy = mkVar(motiveNames[targetIx], loc)
          if mutualIndexArity(decls[targetIx]) == 1:
            ihTy = mkApp(ihTy,
              substPreN(childIndex, hoSubst, fresh), loc)
          var kApp = mkVar(field.name, loc)
          for hn in hoNames:
            kApp = mkApp(kApp, mkVar(hn, ctor.cloc), loc)
          ihTy = mkApp(ihTy, kApp, loc)
          for j in countdown(freshTele.high, 0):
            ihTy = mkPi(freshTele[j].name, freshTele[j].ty, ihTy,
              ctor.cloc)
          let ihName = freshMutualName("__eponym_mutual_ih_" &
            $familyIx & "_" & $methodIx & "_" & $ihCount, taken)
          inc ihCount
          mTy = mkPi(ihName, ihTy, mTy, ctor.cloc)
        mTy = mkPi(field.name, field.ty, mTy, ctor.cloc,
          field.impl, field.erased, field.qty)
      methodTys.add(mTy)

  let family = decls[resultFamily]
  var usedNames = mutualGeneratedNameBase(decls, globalNames)
  for name in motiveNames & methodNames: usedNames.incl(name)
  let indexName = freshMutualName("__eponym_mutual_index_" &
    $resultFamily, usedNames)
  let valueName = freshMutualName("__eponym_mutual_value_" &
    $resultFamily, usedNames)
  let familyHasIndex = mutualIndexArity(family) == 1
  var body = mkVar(motiveNames[resultFamily], loc)
  if familyHasIndex:
    body = mkApp(body, mkVar(indexName, loc), loc)
  body = mkApp(body, mkVar(valueName, loc), loc)
  var scrutineeTy = famAppPre(family.dname, family.params,
    if familyHasIndex: @[mkVar(indexName, loc)] else: @[], loc)
  var elimTy = mkPi(valueName, scrutineeTy, body, loc)
  if familyHasIndex:
    let (familyIndexTele, _) = flattenPiPre(family.indexTy)
    elimTy = mkPi(indexName, familyIndexTele[0].ty, elimTy, loc)
  for i in countdown(methodNames.high, 0):
    elimTy = mkPi(methodNames[i], methodTys[i], elimTy, loc)
  var motiveUsed = mutualGeneratedNameBase(decls, globalNames)
  for name in motiveNames & methodNames: motiveUsed.incl(name)
  let motiveOrder = mutualMotiveOrder(decls)
  for orderIx in countdown(motiveOrder.high, 0):
    let i = motiveOrder[orderIx]
    let motiveName = motiveNames[i]
    let motiveIndex = freshMutualName(
      "__eponym_mutual_motive_index_" & $i, motiveUsed)
    let memberHasIndex = mutualIndexArity(decls[i]) == 1
    var motiveBody = mkArrow(
      famAppPre(decls[i].dname, decls[i].params,
        if memberHasIndex: @[mkVar(motiveIndex, loc)] else: @[], loc),
      mkUniv(loc), loc)
    if memberHasIndex:
      let (motiveIndexTele, _) = flattenPiPre(decls[i].indexTy)
      motiveBody = mkPi(motiveIndex, motiveIndexTele[0].ty, motiveBody, loc)
    elimTy = mkPi(motiveName, motiveBody, elimTy, loc)
  for i in countdown(decls[0].params.high, 0):
    elimTy = mkPi(decls[0].params[i].name, decls[0].params[i].ty, elimTy,
      loc, decls[0].params[i].impl)
  (elimTy, methodNames)

proc genMutualRedDecls(decls: seq[SurfDecl], familyIndex: int,
    loc: Loc, motiveNames, methodNames, globalNames: seq[string],
    wrappers: ptr Table[string, SurfDecl] = nil):
    seq[SurfDecl] =
  ## Reductions for one group's family-specific eliminator. Recursive children
  ## call the eliminator belonging to their declared target family.
  var methodByCtor = initTable[string, string]()
  var allCtors: seq[DataCtor] = @[]
  for d in decls:
    for ctor in d.ctors: allCtors.add(ctor)
  for i, ctor in allCtors:
    methodByCtor[ctor.name] = methodNames[i]

  let family = decls[familyIndex]
  let elimName = elimNameFor(family.dname)
  let motiveOrder = mutualMotiveOrder(decls)
  for ctor in family.ctors:
    var lhs = mkVar(elimName, loc)
    for param in decls[0].params:
      lhs = mkApp(lhs, mkVar(param.name, loc), loc)
    for i in motiveOrder: lhs = mkApp(lhs, mkVar(motiveNames[i], loc), loc)
    for name in methodNames: lhs = mkApp(lhs, mkVar(name, loc), loc)
    var usedNames = mutualGeneratedNameBase(decls, globalNames)
    for name in motiveNames & methodNames: usedNames.incl(name)
    for field in ctor.tele: usedNames.incl(field.name)
    let indexName = freshMutualName("__eponym_mutual_red_index", usedNames)
    if mutualIndexArity(family) == 1:
      lhs = mkApp(lhs, mkVar(indexName, loc), loc)
    var sc = mkVar(ctor.name, loc)
    for param in family.params:
      sc = mkApp(sc, mkVar(param.name, loc), loc)
    for field in ctor.tele: sc = mkApp(sc, mkVar(field.name, loc), loc)
    lhs = mkApp(lhs, sc, loc)

    var rhs = mkVar(methodByCtor[ctor.name], loc)
    for field in ctor.tele:
      rhs = mkApp(rhs, mkVar(field.name, loc), loc)
      let (target, hoTele, childIndex, container) =
        mutualRecursiveField(field.ty, decls, ctor.name, field.name,
          ctor.cloc, wrappers)
      if target.len > 0 and container.kind.len > 0:
        # Nested container occurrence (#581): map the target
        # eliminator over the container.
        var targetIx = -1
        for i, member in decls:
          if member.dname == target: targetIx = i
        var takenSeq: seq[string] = @[]
        for name in usedNames: takenSeq.add(name)
        let elimCall = proc(indices: seq[PreTerm],
            scrut: PreTerm): PreTerm =
          var call = mkVar(elimNameFor(target), loc)
          for param in decls[0].params:
            call = mkApp(call, mkVar(param.name, loc), loc)
          for i in motiveOrder:
            call = mkApp(call, mkVar(motiveNames[i], loc), loc)
          for name in methodNames:
            call = mkApp(call, mkVar(name, loc), loc)
          for ai in indices: call = mkApp(call, ai, loc)
          mkApp(call, scrut, loc)
        rhs = mkApp(rhs, containerIhTerm(container,
          motiveNames[targetIx], mkVar(field.name, loc), elimCall, takenSeq,
          ctor.cloc), loc)
      elif target.len > 0:
        # Higher-order field (#581): the IH contractum is
        # lam tele. targetElim motives methods index (field args),
        # mirroring the single-family #113 form. Telescope binders
        # freshen against the red pattern variables.
        var takenSeq: seq[string] = @[]
        for name in usedNames: takenSeq.add(name)
        let (freshTele, hoNames, hoSubst) =
          freshenHoTele(hoTele, takenSeq, ctor.cloc)
        var fresh = 0
        let targetElim = mkVar(elimNameFor(target), loc)
        var recursiveCall = targetElim
        for param in decls[0].params:
          recursiveCall = mkApp(recursiveCall, mkVar(param.name, loc), loc)
        for i in motiveOrder:
          recursiveCall = mkApp(recursiveCall, mkVar(motiveNames[i], loc),
            loc)
        for name in methodNames:
          recursiveCall = mkApp(recursiveCall, mkVar(name, loc), loc)
        var targetDecl: SurfDecl
        for member in decls:
          if member.dname == target: targetDecl = member
        if mutualIndexArity(targetDecl) == 1:
          recursiveCall = mkApp(recursiveCall,
            substPreN(childIndex, hoSubst, fresh), loc)
        var kApp = mkVar(field.name, loc)
        for hn in hoNames:
          kApp = mkApp(kApp, mkVar(hn, ctor.cloc), loc)
        recursiveCall = mkApp(recursiveCall, kApp, loc)
        var ihTerm = recursiveCall
        for j in countdown(freshTele.high, 0):
          ihTerm = mkLam(freshTele[j].name, freshTele[j].ty, ihTerm,
            ctor.cloc)
        rhs = mkApp(rhs, ihTerm, loc)
    result.add(SurfDecl(kind: dkRed, lhs: lhs, rhs: rhs, rloc: ctor.cloc))

proc genRedDecls(d: SurfDecl, elimName: string, methodNames: seq[string],
                 loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil): seq[SurfDecl] =
  ## Generate one `red` per constructor. Index positions are dummy
  ## variables (fireRed's spine convention includes them; the
  ## contractum never mentions them).
  let famName = d.dname
  let (indexTele, _) = flattenPiPre(d.indexTy)
  var idxNames: seq[string] = @[]
  for i in 0 ..< indexTele.len:
    idxNames.add("idx" & $i)
  for ci, ctor in d.ctors:
    var lhs = mkVar(elimName, loc)
    for p in d.params: lhs = mkApp(lhs, mkVar(p.name, loc), loc)
    lhs = mkApp(lhs, mkVar("C", loc), loc)
    for mn in methodNames: lhs = mkApp(lhs, mkVar(mn, loc), loc)
    for iNm in idxNames: lhs = mkApp(lhs, mkVar(iNm, loc), loc)
    var sc = mkVar(ctor.name, loc)
    for p in d.params: sc = mkApp(sc, mkVar(p.name, loc), loc)
    for t in ctor.tele: sc = mkApp(sc, mkVar(t.name, loc), loc)
    lhs = mkApp(lhs, sc, loc)
    # contractum: method applied to teleVars with each recursive call
    # immediately after its argument, matching the interleaved method
    # telescope built by genElimTy (Pi (a) (ih_a) (b) (ih_b) ...).
    # (A two-loop form -- all args, then all recursive calls -- is only
    # correct when every recursive argument is trailing.)
    # Issue #113: the lambda binders for higher-order arguments must avoid
    # the red pattern variables (they are bound in the contractum context).
    var taken: seq[string] = @["C"]
    for p in d.params: taken.add(p.name)
    for mn in methodNames: taken.add(mn)
    for iNm in idxNames: taken.add(iNm)
    for t in ctor.tele: taken.add(t.name)
    var rhs = mkVar(methodNames[ci], loc)
    for t in ctor.tele:
      rhs = mkApp(rhs, mkVar(t.name, loc), loc)
      if mentionsFam(t.ty, famName):
        # Issue #113: split off a leading Pi telescope (empty = first-order,
        # identical to the old code below).
        let (hoTele, argIndices, container) = splitCtorArg(t.ty, famName,
                                               ctor.name, t.name,
                                               d.params.len, ctor.cloc,
                                               wrappers)
        if container.kind.len > 0:
          # Nested container occurrence (#581): map the eliminator
          # over the container, packaging element and fold.
          let elimCall = proc(indices: seq[PreTerm],
              scrut: PreTerm): PreTerm =
            var call = mkVar(elimName, loc)
            for p in d.params:
              call = mkApp(call, mkVar(p.name, loc), loc)
            call = mkApp(call, mkVar("C", loc), loc)
            for mn in methodNames:
              call = mkApp(call, mkVar(mn, loc), loc)
            for ai in indices: call = mkApp(call, ai, loc)
            mkApp(call, scrut, loc)
          rhs = mkApp(rhs, containerIhTerm(container, "C", mkVar(t.name, loc),
            elimCall, taken, ctor.cloc), loc)
          continue
        let (freshTele, hoNames, hoSubst) =
          freshenHoTele(hoTele, taken, ctor.cloc)
        var fresh = 0
        let argIndicesSub = substPreSeq(argIndices, hoSubst, fresh)
        var rec = mkVar(elimName, loc)
        for p in d.params: rec = mkApp(rec, mkVar(p.name, loc), loc)
        rec = mkApp(rec, mkVar("C", loc), loc)
        for mn in methodNames: rec = mkApp(rec, mkVar(mn, loc), loc)
        for ai in argIndicesSub: rec = mkApp(rec, ai, loc)
        var kApp = mkVar(t.name, loc)
        for hn in hoNames: kApp = mkApp(kApp, mkVar(hn, ctor.cloc), loc)
        rec = mkApp(rec, kApp, loc)
        # Issue #113: the method receives (fun x1..xn => elim C ms idx
        # (k x1 .. xn)), not a direct recursive call.
        var lam = rec
        for j in countdown(freshTele.high, 0):
          lam = mkLam(freshTele[j].name, freshTele[j].ty, lam, ctor.cloc)
        rhs = mkApp(rhs, lam, loc)
    result.add(SurfDecl(kind: dkRed, lhs: lhs, rhs: rhs, rloc: ctor.cloc))

proc elabDataDecl(d: SurfDecl, globals: var Globals, supply: var Supply,
                  ms: var MetaStore, dataInfos: var Table[string, SurfDecl],
                  typeFormerPredeclared = false,
                  mutualGroup: seq[SurfDecl] = @[],
                  deferMutualReds = false,
                  constructorsPredeclared = false,
                  groupMotiveNames: seq[string] = @[],
                  groupMethodNames: seq[string] = @[],
                  groupGlobalNames: seq[string] = @[]) =
  profilePhase(epData):
      ## Experiment 5: desugar `data` to postulate/elim/red.
      ## Records the SurfDecl in dataInfos for coverage checking (issue #32).
      # Indirect occurrences (#581): unfold alias-headed field
      # types mentioning this family before classification. A
      # mutual group arrives already normalized by
      # elabMutualDataDecl (targets = every member).
      let d = if mutualGroup.len == 0:
          normalizeDataDeclAliases(d, @[d.dname], ms)
        else: d
      let loc = d.daloc
      # name clash check for the generated binders
      # Issue #213: the family name itself must be checked too, not just
      # parameters and constructor binders — `data C` collides with the
      # generated motive binder `C` and otherwise fails later with a
      # confusing conversion error far from the real cause.
      if d.dname == "C":
        raise elabErr(loc, "data family may not be named 'C' (reserved for the motive)")
      for p in d.params:
        if p.name == "C":
          raise elabErr(loc, "data parameter may not be named 'C' (reserved for the motive)")
      for ctor in d.ctors:
        for t in ctor.tele:
          if t.name == "C":
            raise elabErr(ctor.cloc, "constructor binder may not be named 'C' (reserved)")
      # type former
      if not typeFormerPredeclared:
        elabPostulateDecl(d.dname, mkPis(d.params, d.indexTy, loc), loc,
                          globals, supply, ms, false)
      # constructors
      for ctor in d.ctors:
        let retIdxs = extractIndices(ctor.retTy, d.dname, d.params.len,
                                     ctor.cloc)
        # Issue #33: reject family occurrences in the return-type indices
        # (not strictly positive; see checkFamIndices).
        checkFamIndices(retIdxs, d.dname, ctor.name,
                        "an index of the return type", ctor.cloc)
        if not constructorsPredeclared:
          var fullTele = d.params & ctor.tele
          elabPostulateDecl(ctor.name, mkPis(fullTele, ctor.retTy, ctor.cloc),
                            ctor.cloc, globals, supply, ms, false)
        globals[ctor.name].isDataConstructor = true
      # eliminator
      let elimName = elimNameFor(d.dname)
      var elimTy: PreTerm
      var methodNames: seq[string]
      if mutualGroup.len > 0:
        var familyIndex = -1
        for i, member in mutualGroup:
          if member.dname == d.dname: familyIndex = i
        if familyIndex < 0:
          raise elabErr(loc, "internal: family missing from mutual group")
        (elimTy, methodNames) = genMutualElimTy(mutualGroup, familyIndex, loc,
          groupMotiveNames, groupMethodNames, groupGlobalNames, unsafeAddr dataInfos)
      else:
        (elimTy, methodNames) = genElimTy(d, loc, unsafeAddr dataInfos)
      elabPostulateDecl(elimName, elimTy, loc, globals, supply, ms, true)
      # reduction rules
      if not deferMutualReds:
        if mutualGroup.len > 0:
          var mutualElims: seq[string] = @[]
          for member in mutualGroup:
            mutualElims.add(elimNameFor(member.dname))
          let wrapperElims = wrapperElimNames(unsafeAddr dataInfos)
          var familyIndex = -1
          for i, member in mutualGroup:
            if member.dname == d.dname: familyIndex = i
          for rd in genMutualRedDecls(mutualGroup, familyIndex, loc,
              groupMotiveNames, groupMethodNames, groupGlobalNames,
              unsafeAddr dataInfos):
            elabRedDecl(rd.lhs, rd.rhs, rd.rloc, globals, supply, ms,
              mutualElimNames = mutualElims,
              wrapperElimNames = unsafeAddr wrapperElims)
        else:
          let wrapperElims = wrapperElimNames(unsafeAddr dataInfos)
          for rd in genRedDecls(d, elimName, methodNames, loc, unsafeAddr dataInfos):
            elabRedDecl(rd.lhs, rd.rhs, rd.rloc, globals, supply, ms,
              wrapperElimNames = unsafeAddr wrapperElims)
      var completeCtorIds: seq[int] = @[]
      for ctor in d.ctors:
        let ctorId = globals[ctor.name].tm.refId
        completeCtorIds.add(ctorId)
      try:
        if not deferMutualReds:
          markRedCasesComplete(globals[elimName].tm, completeCtorIds)
        let (indexTele, _) = flattenPiPre(d.indexTy)
        var qttGroundFamily = d.params.len == 0 and indexTele.len == 0
        for ctor in d.ctors:
          let ctorId = globals[ctor.name].tm.refId
          var recursivePositions: seq[int] = @[]
          var recursiveSupported = indexTele.len == 0
          for fieldIndex, field in ctor.tele:
            let groupField = if mutualGroup.len > 0:
              mutualRecursiveField(field.ty, mutualGroup, ctor.name,
                field.name, ctor.cloc, unsafeAddr dataInfos)
            else: ("", newSeq[tuple[name: string, ty: PreTerm]](),
                   PreTerm(nil), ContainerOcc())
            let groupTarget = groupField.target
            if groupTarget.len > 0 or mentionsFam(field.ty, d.dname):
              recursivePositions.add(fieldIndex)
              if groupField.hoTele.len > 0 or
                  groupField.container.kind.len > 0:
                recursiveSupported = false
              if groupTarget.len == 0:
                let (hoTele, _, container) = splitCtorArg(field.ty,
                  d.dname, ctor.name, field.name, d.params.len, ctor.cloc,
                  unsafeAddr dataInfos)
                if hoTele.len != 0 or container.kind.len > 0:
                  recursiveSupported = false
            elif field.ty.kind == pkVar and field.ty.name in globals and
                globals[field.ty.name].tm.qttGroundType:
              discard
            else:
              qttGroundFamily = false
          if not recursiveSupported: qttGroundFamily = false
          if not deferMutualReds:
            setRedCaseRecursiveFields(globals[elimName].tm, ctorId,
                                      recursivePositions, recursiveSupported)
        if qttGroundFamily:
          markQttGroundType(globals[d.dname].tm)
      except ValueError as e:
        raise elabErr(loc, sanitizeKernelMsg(e.msg))
      # record for coverage checking (issue #32)
      dataInfos[d.dname] = d
      # Issue #80: register the constructor disjointness facts (noConfusion /
      # noCycle) for unification. The constructors were just postulated above,
      # so each name resolves to a tR global.
      var ctorIds: seq[(int, string)] = @[]
      var ctorTypes: seq[Term] = @[]
      for ctor in d.ctors:
        let ctm = globals[ctor.name].tm
        if ctm.kind != tR:
          raise elabErr(ctor.cloc, "internal: constructor '" & ctor.name &
            "' did not elaborate to a global reference")
        ctorIds.add((ctm.refId, ctor.name))
        ctorTypes.add(globals[ctor.name].ty)
      let (indexTele, _) = flattenPiPre(d.indexTy)
      # Retain the index telescope's domains for tooling. At each position a
      # domain is scoped over all earlier family binders, matching the Pi
      # telescope in globals[d.dname].ty.
      var indexDomains: seq[Term] = @[]
      var familyTy = globals[d.dname].ty
      for _ in 0 ..< d.params.len:
        if familyTy == nil or familyTy.kind != tPi: break
        familyTy = familyTy.scope.bdy
      for _ in 0 ..< indexTele.len:
        if familyTy == nil or familyTy.kind != tPi: break
        indexDomains.add(familyTy.dom)
        familyTy = familyTy.scope.bdy
      ms.registerDataCtors(globals[d.dname].tm.refId, d.dname, ctorIds,
                           d.params.len, indexTele.len, indexDomains,
                           ctorTypes)
      # Issue #115: register Nat's constructor refIds on the supply so the
      # core's conversion can equate wNatLit(k) with suc-chains
      # (definitionally equal per Issue #93). Carried on the supply (not a
      # module global) so it works under compile-time macro evaluation.
      if d.dname == "Nat":
        supply.natTypeRefId = globals[d.dname].tm.refId
        for ctor in d.ctors:
          let ctm = globals[ctor.name].tm
          if ctm.kind == tR:
            if ctor.name == "zero": supply.natZeroRefId = ctm.refId
            elif ctor.name == "suc": supply.natSucRefId = ctm.refId

proc occursInFamilyGroup(t: PreTerm, names: HashSet[string]): bool =
  for name in names:
    if mentionsFam(t, name): return true
  false

proc mutualIndexArity(d: SurfDecl): int =
  ## 1 for a Nat/Bool-indexed member, 0 for an unindexed member
  ## (#867: a group may mix the two).
  flattenPiPre(d.indexTy)[0].len

proc mutualRecursiveField(fieldTy: PreTerm, decls: seq[SurfDecl],
    ctorName, fieldName: string, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil):
    tuple[target: string,
          hoTele: seq[tuple[name: string, ty: PreTerm]],
          childIndex: PreTerm,
          container: ContainerOcc] =
  ## A group-recursive field is a direct occurrence of a group
  ## family, optionally under a leading Pi telescope whose domains
  ## do not mention the group (positive higher-order occurrence,
  ## #581 -- parity with the single-family #113 form), or a
  ## container occurrence of a member at arbitrary depth
  ## (#581: Option/List/Vec/Sigma layers around a member).
  ## A parameterized group
  ## (#867) shares one Univ parameter telescope across members, and
  ## a recursive field must carry those parameter variables
  ## unchanged before its index. An unindexed member's field
  ## carries only the parameters. `childIndex` is the target
  ## index term (nil for an unindexed target); it may mention the
  ## telescope binders.
  var names = initHashSet[string]()
  for d in decls: names.incl(d.dname)
  if not occursInFamilyGroup(fieldTy, names):
    return ("", @[], nil, ContainerOcc())
  var hoTele: seq[tuple[name: string, ty: PreTerm]] = @[]
  var head = fieldTy
  while head.kind == pkPi:
    hoTele.add((head.name, head.c1))
    head = head.c2
  for (bn, bty) in hoTele:
    if occursInFamilyGroup(bty, names):
      raise elabErr(loc, "mutual data constructor '" & ctorName &
        "' field '" & fieldName &
        "' has a group family in the domain of a higher-order " &
        "argument (not strictly positive)")
  if hoTele.len == 0:
    var targets: seq[tuple[name: string, nParams: int,
        indexArity: int]] = @[]
    for d in decls:
      targets.add((name: d.dname, nParams: d.params.len,
        indexArity: mutualIndexArity(d)))
    let container = classifyContainerOcc(head, targets, wrappers)
    if container.kind.len > 0:
      var targetDecl: SurfDecl
      for d in decls:
        if d.dname == container.target: targetDecl = d
      for i, param in targetDecl.params:
        if container.params[i].kind != pkVar or
            container.params[i].name != param.name:
          raise elabErr(loc, "mutual data constructor '" & ctorName &
            "' field '" & fieldName &
            "' must carry the shared uniform Univ parameters")
      return (container.target, hoTele,
        if container.indices.len > 0: container.indices[0] else: nil,
        container)
  let spine = flattenAppSpine(head)
  if spine.len == 0 or spine[0].kind != pkVar or
      spine[0].name notin names:
    raise elabErr(loc, "mutual data constructor '" & ctorName &
      "' field '" & fieldName &
      "' has a nested, higher-order, or unsupported family occurrence")
  var target: SurfDecl
  for d in decls:
    if d.dname == spine[0].name: target = d
  if spine.len != 1 + target.params.len + mutualIndexArity(target):
    raise elabErr(loc, "mutual data constructor '" & ctorName &
      "' field '" & fieldName &
      "' has a nested, higher-order, or unsupported family occurrence")
  for i, param in target.params:
    if spine[1 + i].kind != pkVar or spine[1 + i].name != param.name:
      raise elabErr(loc, "mutual data constructor '" & ctorName &
        "' field '" & fieldName &
        "' must carry the shared uniform Univ parameters")
  if mutualIndexArity(target) == 1 and
      occursInFamilyGroup(spine[^1], names):
    raise elabErr(loc, "mutual data constructor '" & ctorName &
      "' field '" & fieldName & "' uses a group family in its index")
  (spine[0].name, hoTele,
   if mutualIndexArity(target) == 1: spine[^1] else: nil,
   ContainerOcc())

proc mutualRecursiveTarget(fieldTy: PreTerm, decls: seq[SurfDecl],
    ctorName, fieldName: string, loc: Loc, wrappers: ptr Table[string, SurfDecl] = nil): string =
  mutualRecursiveField(fieldTy, decls, ctorName, fieldName, loc,
    wrappers).target

proc elabMutualDataDecl(decls: seq[SurfDecl], blocLoc: Loc,
    globals: var Globals, supply: var Supply, ms: var MetaStore,
    dataInfos: var Table[string, SurfDecl]) =
  ## Issue #724/#725: predeclare a bounded group of family heads
  ## (#867; members may mix Nat-indexed, Bool-indexed, and
  ## unindexed shapes), optionally sharing one
  ## uniform Univ parameter telescope, validate direct
  ## first-order cross-family
  ## occurrences, create family-specific eliminators with shared motives and
  ## methods, then register their target-family induction hypotheses.
  if decls.len < 2:
    raise elabErr(blocLoc, "mutual data needs at least two families")
  var names = initHashSet[string]()
  for d in decls:
    if d.kind != dkData:
      raise elabErr(blocLoc, "mutual data contains a non-data declaration")
    names.incl(d.dname)
  # Indirect occurrences (#581): unfold alias-headed field types
  # mentioning any member before validation (see
  # normalizeDataDeclAliases).
  var decls = decls
  block:
    var targets: seq[string] = @[]
    for name in names: targets.add(name)
    for i in 0 ..< decls.len:
      decls[i] = normalizeDataDeclAliases(decls[i], targets, ms)
  for d in decls:
    # One shared parameter telescope (#867): the eliminators bind
    # it once and cross-family fields carry its variables, so
    # every member must declare the same plain Univ parameters.
    if d.params.len != decls[0].params.len:
      raise elabErr(d.daloc,
        "mutual data families must share one uniform Univ " &
        "parameter telescope")
    for i, param in d.params:
      if param.name != decls[0].params[i].name or
          not (param.ty.kind == pkUniv or
            (param.ty.kind == pkUnivN and param.ty.intVal == 0)) or
          param.impl or param.erased:
        raise elabErr(d.daloc,
          "mutual data families must share one uniform Univ " &
          "parameter telescope")
    let (indexTele, resultTy) = flattenPiPre(d.indexTy)
    if indexTele.len > 1 or
        (indexTele.len == 1 and (indexTele[0].ty.kind != pkVar or
          indexTele[0].ty.name notin ["Nat", "Bool"])) or
        resultTy.kind notin {pkUniv, pkUnivN} or
        (resultTy.kind == pkUnivN and resultTy.intVal != 0):
      raise elabErr(d.daloc,
        "mutual data currently supports only unindexed, Nat-indexed, " &
        "or Bool-indexed families")
    for ctor in d.ctors:
      let retIndices = extractIndices(ctor.retTy, d.dname, d.params.len,
        ctor.cloc)
      for idx in retIndices:
        if occursInFamilyGroup(idx, names):
          raise elabErr(ctor.cloc, "mutual data constructor '" & ctor.name &
            "' uses a group family in its result index")
      for field in ctor.tele:
        discard mutualRecursiveTarget(field.ty, decls, ctor.name, field.name,
          ctor.cloc, unsafeAddr dataInfos)

  # All family heads must be visible before any constructor telescope is
  # checked, so members may refer forward or backward within the group.
  for d in decls:
    if d.dname in globals:
      raise elabErr(d.daloc, "duplicate definition '" & d.dname & "'")
  for d in decls:
    elabPostulateDecl(d.dname, mkPis(d.params, d.indexTy, d.daloc),
      d.daloc, globals, supply, ms, false)
  for d in decls:
    for ctor in d.ctors:
      elabPostulateDecl(ctor.name, mkPis(d.params & ctor.tele, ctor.retTy,
        ctor.cloc), ctor.cloc, globals, supply, ms, false)
      globals[ctor.name].isDataConstructor = true
  var globalNames: seq[string] = @[]
  for globalName in globals.keys: globalNames.add(globalName)
  let groupMotiveNames = mutualMotiveNames(decls, globalNames)
  let groupMethodNames = mutualMethodNames(decls, globalNames)
  for d in decls:
    elabDataDecl(d, globals, supply, ms, dataInfos,
      typeFormerPredeclared = true, mutualGroup = decls,
      deferMutualReds = true, constructorsPredeclared = true,
      groupMotiveNames = groupMotiveNames,
      groupMethodNames = groupMethodNames,
      groupGlobalNames = globalNames)

  var mutualElims: seq[string] = @[]
  for d in decls: mutualElims.add(elimNameFor(d.dname))
  let wrapperElims = wrapperElimNames(unsafeAddr dataInfos)
  for i, d in decls:
    for rd in genMutualRedDecls(decls, i, d.daloc,
        groupMotiveNames, groupMethodNames, globalNames, unsafeAddr dataInfos):
      elabRedDecl(rd.lhs, rd.rhs, rd.rloc, globals, supply, ms,
        mutualElimNames = mutualElims,
        wrapperElimNames = unsafeAddr wrapperElims)
  for d in decls:
    var ctorIds: seq[int] = @[]
    for ctor in d.ctors: ctorIds.add(globals[ctor.name].tm.refId)
    try:
      markRedCasesComplete(globals[elimNameFor(d.dname)].tm, ctorIds)
      for ctor in d.ctors:
        var positions: seq[int] = @[]
        for fieldIx, field in ctor.tele:
          if mutualRecursiveTarget(field.ty, decls, ctor.name, field.name,
              ctor.cloc, unsafeAddr dataInfos).len > 0:
            positions.add(fieldIx)
        setRedCaseRecursiveFields(globals[elimNameFor(d.dname)].tm,
          globals[ctor.name].tm.refId, positions, true)
    except ValueError as e:
      raise elabErr(d.daloc, sanitizeKernelMsg(e.msg))
  # Joint mutual clause compilation (#581): record group
  # membership for clause-def compilation (see MetaStore).
  var memberNames: seq[string] = @[]
  for d in decls: memberNames.add(d.dname)
  for d in decls: ms.mutualGroups[d.dname] = memberNames

proc elabRecordDecl(d: SurfDecl, globals: var Globals, supply: var Supply,
                    ms: var MetaStore): seq[ElabDef] =
  profilePhase(epData):
      ## Issue #37: desugar `record R:` with `| f : T` fields to:
      ##   def R : Type 0 = Sig (f0:T0). ... . 1          (transparent Sigma)
      ##   def mkR (f0:T0) ... : R = (f0, (..., <>)) (positional constructor)
      ##   def R.fi (p : R) : Ti[...] = <accessor>   (named projections)
      ## `e.f` (pkProj) resolves through ms.recordFields at elaboration.
      ## Constructor syntax decision (issue step 3): positional tuple
      ## lifting (`mkPoint x y`); named `(x := ...)` construction is left
      ## for a follow-up if the positional form proves awkward.
      let loc = d.recloc
      let rname = d.rname
      # the iterated Sigma type, right-nested over the unit type
      var sigTy = mkUnitTy(loc)
      for i in countdown(d.fields.high, 0):
        sigTy = mkSigma(d.fields[i].name, d.fields[i].ty, sigTy,
                        d.fields[i].floc)
      result.add(elabDefDecl(SurfDef(name: rname, tele: @[], retTy: mkUniv(loc),
                                     body: sigTy, loc: loc),
                             globals, supply, ms))
      # positional constructor
      var ctorBody: PreTerm = mkUnitV(loc)
      for i in countdown(d.fields.high, 0):
        ctorBody = mkPair(mkVar(d.fields[i].name, d.fields[i].floc),
                          ctorBody, loc)
      var tele: seq[tuple[name: string, ty: PreTerm, impl: bool, erased: bool,
                           qty: Qty]] = @[]
      for f in d.fields:
        tele.add((f.name, f.ty, false, false, toQty(qOmega)))
      result.add(elabDefDecl(SurfDef(name: "mk" & rname, tele: tele,
                                     retTy: mkVar(rname, loc), body: ctorBody,
                                     loc: loc),
                             globals, supply, ms))
      # named projections; earlier field types are substituted with their
      # projections of `p` so dependent fields get dependent types.
      # The record is registered before the projections elaborate: a
      # later field's type may itself project an earlier field (`p.n`).
      var pnames: seq[string] = @[]
      for f in d.fields: pnames.add(f.name)
      ms.registerRecord(rname, pnames)
      for i, f in d.fields:
        let pname = rname & "." & f.name
        var retTy = f.ty
        var fresh = 0
        for j in 0 ..< i:
          retTy = substPre(retTy, d.fields[j].name,
                           mkProj(mkVar("p", loc), d.fields[j].name, loc),
                           fresh)
        var acc: PreTerm = mkVar("p", loc)
        for _ in 0 ..< i: acc = mkSnd(acc, loc)
        acc = mkFst(acc, loc)
        let ptele: seq[tuple[name: string, ty: PreTerm, impl: bool,
                              erased: bool, qty: Qty]] =
          @[("p", mkVar(rname, loc), false, false, toQty(qOmega))]
        result.add(elabDefDecl(SurfDef(name: pname, tele: ptele, retTy: retTy,
                                       body: acc, loc: f.floc),
                               globals, supply, ms))

# --- Capture-avoiding PreTerm substitution ----------------------------------
# Needed by issue #32 (indexed clause defs): instantiating the motive and
# refining scrutinee index variables per constructor must not capture
# user-written binders.

proc freeVarsPreAux(t: PreTerm, bound: var HashSet[string],
                    acc: var HashSet[string]) =
  case t.kind
  of pkVar:
    if t.name notin bound: acc.incl(t.name)
  of pkApp, pkPair, pkAnn:
    freeVarsPreAux(t.c1, bound, acc)
    freeVarsPreAux(t.c2, bound, acc)
  of pkPi, pkLam, pkSigma:
    if not t.c1.isNil: freeVarsPreAux(t.c1, bound, acc)
    let shadowed = t.name in bound
    bound.incl(t.name)
    freeVarsPreAux(t.c2, bound, acc)
    if not shadowed: bound.excl(t.name)
  of pkFst, pkSnd, pkProj:
    freeVarsPreAux(t.c1, bound, acc)
  of pkLet:
    if not t.c1.isNil: freeVarsPreAux(t.c1, bound, acc)
    freeVarsPreAux(t.c2, bound, acc)
    let shadowed = t.name in bound
    bound.incl(t.name)
    freeVarsPreAux(t.c3, bound, acc)
    if not shadowed: bound.excl(t.name)
  else: discard

proc freeVarsPre(t: PreTerm): HashSet[string] =
  result = initHashSet[string]()
  var bound = initHashSet[string]()
  freeVarsPreAux(t, bound, result)

proc allNamesPreAux(t: PreTerm, acc: var HashSet[string]) =
  ## Every variable and binder name in the term (over-approximation,
  ## for picking fresh names).
  case t.kind
  of pkVar:
    acc.incl(t.name)
  of pkPi, pkLam, pkSigma, pkLet:
    if t.name.len > 0: acc.incl(t.name)
    if not t.c1.isNil: allNamesPreAux(t.c1, acc)
    allNamesPreAux(t.c2, acc)
    if t.kind == pkLet and not t.c3.isNil: allNamesPreAux(t.c3, acc)
  of pkApp, pkPair, pkAnn:
    allNamesPreAux(t.c1, acc)
    allNamesPreAux(t.c2, acc)
  of pkFst, pkSnd, pkProj:
    allNamesPreAux(t.c1, acc)
  else: discard

proc allNamesPre(t: PreTerm): HashSet[string] =
  result = initHashSet[string]()
  allNamesPreAux(t, result)

proc substPre*(t: PreTerm, name: string, repl: PreTerm,
              fresh: var int): PreTerm =
  ## Capture-avoiding substitution of free variable `name` by `repl`.
  ## Exported for the adequacy property suite (issue #38).
  ## `fresh` supplies suffixes when a binder must be renamed to avoid
  ## capturing free variables of `repl`.
  case t.kind
  of pkVar:
    if t.name == name: repl else: t
  of pkApp:
    mkApp(substPre(t.c1, name, repl, fresh),
          substPre(t.c2, name, repl, fresh), t.loc)
  of pkPi, pkLam, pkSigma:
    let d = if t.c1.isNil: nil else: substPre(t.c1, name, repl, fresh)
    if t.name == name or t.name.len == 0:
      # shadowed (or anonymous): the body cannot mention `name`
      case t.kind
      of pkPi: mkPi(t.name, d, t.c2, t.loc, t.impl, t.erased, t.qty)
      of pkLam: mkLam(t.name, d, t.c2, t.loc, t.impl, t.erased, t.qty)
      else: mkSigma(t.name, d, t.c2, t.loc, t.erased)
    else:
      var bname = t.name
      var body = t.c2
      if bname in freeVarsPre(repl):
        bname = bname & "'" & $fresh
        inc fresh
        body = substPre(t.c2, t.name, mkVar(bname, t.loc), fresh)
      body = substPre(body, name, repl, fresh)
      case t.kind
      of pkPi: mkPi(bname, d, body, t.loc, t.impl, t.erased, t.qty)
      of pkLam: mkLam(bname, d, body, t.loc, t.impl, t.erased, t.qty)
      else: mkSigma(bname, d, body, t.loc, t.erased)
  of pkPair:
    mkPair(substPre(t.c1, name, repl, fresh),
           substPre(t.c2, name, repl, fresh), t.loc)
  of pkFst:
    mkFst(substPre(t.c1, name, repl, fresh), t.loc)
  of pkSnd:
    mkSnd(substPre(t.c1, name, repl, fresh), t.loc)
  of pkProj:
    mkProj(substPre(t.c1, name, repl, fresh), t.name, t.loc)
  of pkLet:
    let ann = if t.c1.isNil: nil else: substPre(t.c1, name, repl, fresh)
    let v = substPre(t.c2, name, repl, fresh)
    if t.name == name or t.name.len == 0:
      mkLet(t.name, ann, v, t.c3, t.loc)
    else:
      var bname = t.name
      var body = t.c3
      if bname in freeVarsPre(repl):
        bname = bname & "'" & $fresh
        inc fresh
        body = substPre(t.c3, t.name, mkVar(bname, t.loc), fresh)
      body = substPre(body, name, repl, fresh)
      mkLet(bname, ann, v, body, t.loc)
  of pkAnn:
    mkAnn(substPre(t.c1, name, repl, fresh),
          substPre(t.c2, name, repl, fresh), t.loc)
  else:
    t

proc substPreN(t: PreTerm, subs: seq[(string, PreTerm)],
               fresh: var int): PreTerm =
  ## Apply a list of substitutions in order.
  result = t
  for (n, r) in subs:
    result = substPre(result, n, r, fresh)

proc substPreSeq(ts: seq[PreTerm], subs: seq[(string, PreTerm)],
                 fresh: var int): seq[PreTerm] =
  result = @[]
  for t in ts:
    result.add(substPreN(t, subs, fresh))

# --- Issue #32: clause-style definitions --------------------------------------
# `def name : Ty` with `| pat1 .. patn = rhs` clauses, compiled to an
# eliminator application. The scrutinee is the first explicit argument
# whose type is a data type; patterns are variables or constructor
# applications (no nesting, no catch-all yet); recursive calls become IH
# applications. Indexed families are supported: the scrutinee's type may
# be `D params idxs...` with variable indices; the motive abstracts over
# the indices and each method refines them to the constructor's return
# indices.

proc scrutineeDataName(ty: PreTerm,
                       dataInfos: Table[string, SurfDecl]): string =
  ## Find the first explicit Pi domain in `ty` that names a data type.
  ## Returns the data type name, or "" if none.
  var cur = ty
  while cur.kind == pkPi:
    if not cur.impl:
      let dom = cur.c1
      if dom.kind == pkVar and dataInfos.hasKey(dom.name):
        return dom.name
      # also handle `D params` applications
      var h = dom
      while h.kind == pkApp: h = h.c1
      if h.kind == pkVar and dataInfos.hasKey(h.name):
        return h.name
    cur = cur.c2
  ""

proc clauseScrutinee(cd: ClausesDef,
                     dataInfos: Table[string, SurfDecl]):
    tuple[dataName: string, sPos: int, scrPrefix: int,
          prefixNames: seq[string]] =
  ## Locate the clause scrutinee. Normally the first explicit
  ## argument. Explicit-index spelling (#581): when every explicit
  ## binder before a later data argument is mentioned in that
  ## argument's type (an index or parameter binder, e.g. `n` in
  ## `Pi(n: Nat, Tree[n] -> Nat)` or `A` in `Pi(A: Univ, List[A]
  ## -> Nat)`) and every clause patterns those binders with a
  ## wildcard or variable (no constructor split on them), the data
  ## argument is the scrutinee and the binders are an explicit
  ## prefix, lowered exactly like the implicit-index form
  ## `Pi({n: Nat}, Tree[n] -> Nat)`. A constructor pattern on a
  ## prefix binder, or a prefix binder the scrutinee type does not
  ## mention, keeps the first-explicit-argument reading.
  var tele: seq[tuple[name: string, ty: PreTerm, impl: bool]] = @[]
  var cur = cd.ty
  while cur.kind == pkPi:
    tele.add((cur.name, cur.c1, cur.impl))
    cur = cur.c2
  var nExplicit = 0
  for b in tele:
    if not b.impl: inc nExplicit
  var ctorNames = initHashSet[string]()
  for dn, dd in dataInfos:
    for ctor in dd.ctors: ctorNames.incl(ctor.name)
  var arityOk = cd.clauses.len > 0
  for cl in cd.clauses:
    if cl.pats.len != nExplicit: arityOk = false
  if arityOk:
    var expPos = -1
    for i, b in tele:
      if b.impl: continue
      inc expPos
      if expPos == 0: continue
      var h = b.ty
      while h.kind == pkApp: h = h.c1
      if h.kind != pkVar or not dataInfos.hasKey(h.name): continue
      let domFree = freeVarsPre(b.ty)
      var prefixNames: seq[string] = @[]
      var ok = true
      var p = -1
      for j in 0 ..< i:
        if tele[j].impl: continue
        inc p
        if tele[j].name.len == 0 or tele[j].name notin domFree:
          ok = false
          break
        prefixNames.add(tele[j].name)
        for cl in cd.clauses:
          let pat = cl.pats[p]
          if pat.kind != pkDiscard and
              not (pat.kind == pkVar and pat.name notin ctorNames):
            ok = false
            break
        if not ok: break
      if ok:
        return (h.name, i, expPos, prefixNames)
  var sPos = -1
  for i, b in tele:
    if not b.impl:
      sPos = i
      break
  (scrutineeDataName(cd.ty, dataInfos), sPos, 0, @[])

proc patHeadName(pat: PreTerm, ctorNames: seq[string]): tuple[isCtor: bool,
    name: string, args: seq[PreTerm]] =
  ## Decompose a pattern: either a variable or a constructor application.
  ## A bare variable naming a constructor is a nullary constructor pattern.
  if pat.kind == pkVar:
    if pat.name in ctorNames:
      return (true, pat.name, @[])
    return (false, pat.name, @[])
  var h = pat
  var args: seq[PreTerm] = @[]
  while h.kind == pkApp:
    args.add(h.c2)
    h = h.c1
  if h.kind == pkVar:
    var rargs: seq[PreTerm] = @[]
    for i in countdown(args.high, 0): rargs.add(args[i])
    return (true, h.name, rargs)
  (false, "", @[])

proc isIhName(nm: string): bool =
  ## Issue #78: generated induction-hypothesis binders are `ih0`, `ih1`,
  ## ... — freshened catch-all binders must avoid that shape.
  if nm.len > 2 and nm[0] == 'i' and nm[1] == 'h':
    for c in nm[2 .. ^1]:
      if c notin {'0' .. '9'}: return false
    return true
  false

proc replaceRecCalls(rhs: PreTerm, fname: string, recVar: string,
                    ihName: string, dropRest: bool = false,
                    hoArity: int = 0, proj: string = "",
                    prefix: int = 0): PreTerm =
  ## Replace `fname recVar rest...` (recursive call on recVar in the
  ## scrutinee position) with `ihName rest...` (IH application).
  ## When `dropRest` (nested induction hypothesis, whose type is the
  ## stripped tail `Ret` with the rest binders free rather than
  ## `Pi rest. Ret`), the trailing rest arguments are dropped: the IH
  ## variable already has the right type mentioning the enclosing rest
  ## binders. (Limitation: a nested recursive call whose rest arguments
  ## are not exactly the enclosing rest binders is miscompiled; such
  ## programs are rare and this path did not exist before #78.)
  ## MVP: only handles the case where recVar is the first (scrutinee)
  ## argument. Calls with recVar elsewhere are left alone for the
  ## termination checker (issue #36) to reject. Higher-order fields
  ## (#581): `fname (recVar a1 ... an) rest...` with `hoArity = n`
  ## rewrites to `ihName a1 ... an rest...` (the IH is the Pi-telescope
  ## motive). Sigma container fields: `fname (snd recVar) rest...`
  ## (proj = "snd", or "fst" member-first) rewrites to `ihName rest...`.
  ## Container element patterns (#581): the element variable denotes
  ## `fst recVar` for a package `recVar : Sig(q, C q)` bound by
  ## splitting the container field's package IH, so
  ## `fname (fst recVar) rest...` (proj = "pkg") rewrites to
  ## `(snd recVar) rest...`.
  case rhs.kind
  of pkApp:
    # Check if this is `f recVar ...` — flatten the spine
    var spine: seq[PreTerm] = @[]
    var h = rhs
    while h.kind == pkApp:
      spine.add(h.c2)
      h = h.c1
    var rspine: seq[PreTerm] = @[]
    for i in countdown(spine.high, 0): rspine.add(spine[i])
    spine = rspine
    if h.kind == pkVar and h.name == fname and spine.len > prefix:
      let a0 = spine[prefix]
      var ihArgs: seq[PreTerm] = @[]
      var matched = false
      if a0.kind == pkVar and a0.name == recVar and hoArity == 0 and
          proj.len == 0:
        matched = true
      elif proj.len > 0 and a0.c1 != nil and a0.c1.kind == pkVar and
          a0.c1.name == recVar and
          ((proj == "snd" and a0.kind == pkSnd) or
           (proj == "fst" and a0.kind == pkFst) or
           (proj == "pkg" and a0.kind == pkFst)):
        matched = true
      elif hoArity > 0:
        var aSpine: seq[PreTerm] = @[]
        var ah = a0
        while ah.kind == pkApp:
          aSpine.add(ah.c2)
          ah = ah.c1
        if ah.kind == pkVar and ah.name == recVar and
            aSpine.len == hoArity:
          matched = true
          for i in countdown(aSpine.high, 0):
            ihArgs.add(aSpine[i])
      if matched:
        # Build `ihName` applied to the telescope args (higher-order
        # shape) and then the args after the scrutinee. The package
        # shape's hypothesis is the package's second projection.
        var res = if proj == "pkg": mkSnd(mkVar(recVar, rhs.loc), rhs.loc)
                  else: mkVar(ihName, rhs.loc)
        for a in ihArgs:
          res = mkApp(res, replaceRecCalls(a, fname, recVar, ihName,
                                           dropRest, hoArity, proj, prefix),
                      rhs.loc)
        if not dropRest:
          for j in prefix + 1 ..< spine.len:
            res = mkApp(res, replaceRecCalls(spine[j], fname, recVar, ihName,
                                             dropRest, hoArity, proj, prefix),
                        rhs.loc)
        return res
    # Not a structural recursive call; recurse into children
    result = rhs
    result.c1 = replaceRecCalls(rhs.c1, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
    result.c2 = replaceRecCalls(rhs.c2, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
  of pkLam:
    result = rhs
    result.c2 = replaceRecCalls(rhs.c2, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
    if rhs.c1 != nil:
      result.c1 = replaceRecCalls(rhs.c1, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
  of pkPi:
    result = rhs
    result.c1 = replaceRecCalls(rhs.c1, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
    result.c2 = replaceRecCalls(rhs.c2, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
  of pkPair:
    result = rhs
    result.c1 = replaceRecCalls(rhs.c1, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
    result.c2 = replaceRecCalls(rhs.c2, fname, recVar, ihName, dropRest,
                              hoArity, proj, prefix)
  else:
    result = rhs

proc checkClauseTermination(rhs: PreTerm, fname: string, loc: Loc) =
  ## Issue #36: clause-level structural recursion check.
  ## After `replaceRecCalls` has rewritten structural self-calls on direct
  ## pattern subterms into IH applications, any remaining reference to
  ## `fname` is a non-structurally-recursive self-call (on the original
  ## scrutinee, a constructed/growing value, or an unrelated argument).
  ## Reject it here with a located, name-aware error instead of letting
  ## elaboration fail later with a confusing "unbound variable".
  var bound: seq[string] = @[]
  proc walk(t: PreTerm) =
    case t.kind
    of pkVar:
      if t.name == fname and t.name notin bound:
        raise elabErr(t.loc,
          "non-structurally-recursive call in 'def " & fname & "': '" &
          fname & "' referenced outside a structural recursive call; " &
          "recursive calls must be on direct subterms of the clause pattern")
    of pkApp:
      let spine = flattenAppSpine(t)
      if spine[0].kind == pkVar and spine[0].name == fname and
         spine[0].name notin bound:
        let badArg = if spine.len > 1: $spine[1] else: $t
        raise elabErr(t.loc,
          "non-structurally-recursive call in 'def " & fname & "': '" &
          fname & "' applied to '" & badArg &
          "', which is not a direct subterm of the clause pattern")
      for s in spine: walk(s)
    of pkLam, pkPi:
      if t.c1 != nil: walk(t.c1)
      bound.add(t.name)
      walk(t.c2)
      discard bound.pop()
    of pkLet:
      if t.c1 != nil: walk(t.c1)
      walk(t.c2)
      bound.add(t.name)
      walk(t.c3)
      discard bound.pop()
    of pkSigma:
      if t.c1 != nil: walk(t.c1)
      bound.add(t.name)
      walk(t.c2)
      discard bound.pop()
    of pkPair:
      walk(t.c1)
      walk(t.c2)
    of pkFst, pkSnd, pkProj:
      walk(t.c1)
    of pkAnn:
      walk(t.c1)
      walk(t.c2)
    else:
      discard
  walk(rhs)

proc ctorHeadNamePre(t: PreTerm, ctorToData: Table[string, string],
                     bound: HashSet[string]): string =
  ## Head constructor name of a PreTerm application spine, or "" when the
  ## head is not a known data constructor. `bound` holds the in-scope
  ## variable names (telescope binders, pattern variables): a variable
  ## shadowing a constructor name is not a constructor.
  var cur = t
  while cur.kind == pkApp: cur = cur.c1
  if cur.kind == pkVar and cur.name notin bound and
     ctorToData.hasKey(cur.name):
    cur.name
  else: ""

proc noConfusionConflictPre(t1, t2: PreTerm,
                            ctorToData: Table[string, string],
                            bound: HashSet[string]): tuple[bad: bool,
    reason: string] =
  ## Issue #80: rigid noConfusion check on surface preterms. Returns
  ## bad=true with a named reason when t1/t2 are constructor-headed
  ## (possibly under applications) with distinct heads from the same
  ## datatype — or, when the heads agree, when some argument pair
  ## recursively conflicts (injectivity). Anything else (variables,
  ## defined functions, non-constructor heads) counts as compatible:
  ## the check fires only on positive rigid evidence, so it can never
  ## reject a well-typed clause.
  let h1 = ctorHeadNamePre(t1, ctorToData, bound)
  let h2 = ctorHeadNamePre(t2, ctorToData, bound)
  if h1.len > 0 and h2.len > 0:
    if h1 != h2:
      if ctorToData[h1] == ctorToData[h2]:
        return (true, "noConfusion: '" & h1 & "' and '" & h2 &
          "' are distinct constructors of '" & ctorToData[h1] & "'")
    else:
      var a1: seq[PreTerm] = @[]
      var c1 = t1
      while c1.kind == pkApp: a1.add(c1.c2); c1 = c1.c1
      var a2: seq[PreTerm] = @[]
      var c2 = t2
      while c2.kind == pkApp: a2.add(c2.c2); c2 = c2.c1
      if a1.len == a2.len:
        for i in 0 ..< a1.len:
          let r = noConfusionConflictPre(a1[i], a2[i], ctorToData, bound)
          if r.bad: return r
  (false, "")
# --- Issue #78: clause-matrix compilation (nested patterns) -------------------
# `elabClausesDecl` compiles clause matrices to nested case splits
# (Maranget/Augustsson style): each split node is one eliminator
# application reusing #32's clause-to-eliminator construction; nested
# constructor patterns in argument positions compile to nested splits
# inside method bodies. Multi-column (multi-argument) matching: the
# first column with a constructor pattern is split, so match columns
# (post-scrutinee explicit arguments) split inside the top methods.

type
  MatrixCol = object
    ## One column under match: the scrutinee term plus its data type.
    term: PreTerm
    dataName: string
    isData: bool
    matchCol: bool    # a post-scrutinee explicit-argument column (vs the
                      # scrutinee or a constructor-argument column)
    explicitPos: int        # explicit-argument position this column's
                            # subterms occupy in a recursive call
    params: seq[PreTerm]    # actual parameter terms for the eliminator
    idxTerms: seq[PreTerm]  # scrutinee index terms (variables)
    argTy: PreTerm          # the scrutinee's type (for nested columns)
  MatrixRow = object
    ## One clause row: patterns for the active columns (the scrutinee
    ## column first, then one column per post-scrutinee explicit
    ## argument, in telescope order) and the right-hand side.
    pats: seq[PreTerm]
    rhs: PreTerm
    cloc: Loc
    src: int          # index into cd.clauses
    catchVar: string  # catch-all variable replaced by the ctor app ("" if none)
  TailCtx = object
    ## The fixed method tail for one outer constructor: canonical rest
    ## binders, their types, the motive-body type `Pi rest. Ret[...]` (with
    ## this constructor's index refinement applied), and `retTy`, the same
    ## body with the `Pi rest` prefix stripped. The top split's methods bind
    ## the rest binders in their lambda nest (`restBound = false`); nested
    ## splits sit under those binders (`restBound = true`), use `retTy` for
    ## their motive/IH types, and do not re-bind.
    restNames: seq[string]
    restTys: seq[PreTerm]
    tailTy: PreTerm
    retTy: PreTerm
    restBound: bool
  ClauseCtx = ref object
    ## Everything the recursive compiler needs from `elabClausesDecl`.
    cdName: string
    loc: Loc
    dataInfos: Table[string, SurfDecl]
    ctorToData: Table[string, string]
    tele: seq[tuple[name: string, ty: PreTerm, impl: bool]]
    teleNames: HashSet[string]
    sPos: int
    paramSubst: seq[(string, PreTerm)]
    motiveIdxNames: seq[string]
    cBody: PreTerm
    cBodyRet: PreTerm  # cBody with the `Pi rest` prefix stripped
    scrIdxVars: seq[string]
    usedNames: HashSet[string]
    allPatVars: HashSet[string]
    fresh: int
    ihFresh: int
    recPairs: seq[tuple[fname: string, rv: string, ihn: string,
                        nested: bool, hoArity: int, proj: string,
                        prefix: int]]
      # (def name whose call rewrites, pattern var, IH name, nested?)
    jointGroup: seq[SurfDecl]
      # Joint mutual clause compilation (#581): the mutual data
      # group being compiled jointly (empty for a single def).
      # Fields targeting any member take that member's clause
      # motive for their IH type, and recursive calls to that
      # member's def rewrite to the IH.
    jointDefs: Table[string, tuple[defName: string,
                                   motiveIdxNames: seq[string],
                                   cBody: PreTerm, scrPrefix: int]]
      # family name -> its clause def's name, motive index
      # binders, motive body, and scrutinee explicit position
    argBinderNames: HashSet[string]
      # constructor-argument binder names already used in this def:
      # sibling constructors reusing a pattern name (e.g. `k` in
      # three higher-order constructors) must freshen, or IH
      # rewriting by name crosses into the wrong method
    mutualFamilies: HashSet[string]
      # families whose eliminator is a mutual-group eliminator
      # (more motives/methods than the single-family shape):
      # a nested pattern split over one rejects by name (the
      # nested group application would need methods for every
      # member at the nested motive); top-level joint compilation
      # goes through jointGroup/jointDefs instead
      # (pattern var, IH name, nested?) per method. A nested IH has the
      # stripped tail type `Ret` (the rest binders are already bound by an
      # enclosing method), so a recursive call `f v rest...` on it rewrites
      # to just `ihn` (the rest arguments are dropped); a top-level IH has
      # type `Pi rest. Ret` and keeps them.

type PkgTransform = ref object
  ## State for rewriting one container field's nested element
  ## patterns onto its package induction hypothesis (#581): the
  ## split column becomes the IH binder (`Option`/`List` of
  ## `Sig(q: Target idx, C idx q)` packages), an element variable
  ## denotes the package's first projection, and a recursive call
  ## on it rewrites to the second projection. Package binder names
  ## are shared by pattern path across rows, so the split branch's
  ## canonical binder is the name the rewritten right-hand sides
  ## and recPairs mention. A constructor pattern on the element
  ## itself becomes an extra column scrutinizing `fst pkg`.
  ctx: ClauseCtx
  occ: ContainerOcc
  elemTy: PreTerm
  packageTy: PreTerm
  fname: string
  prefix: int
  nested: bool
  explicitPos: int
  pkgNames: Table[string, string]
  recPaths: HashSet[string]
  extraCols: seq[tuple[path: string, col: MatrixCol]]

proc copyPre(t: PreTerm): PreTerm =
  ## Deep copy. PreTerm is a ref object and `replaceRecCalls` mutates in
  ## place, so rows fanning out to several constructors need owned copies.
  if t.isNil: return nil
  PreTerm(loc: t.loc, kind: t.kind, name: t.name, impl: t.impl,
          erased: t.erased, qty: t.qty, intVal: t.intVal,
          c1: copyPre(t.c1), c2: copyPre(t.c2), c3: copyPre(t.c3))

proc copyPres(ts: seq[PreTerm]): seq[PreTerm] =
  result = @[]
  for t in ts: result.add(copyPre(t))

proc patKindOf(pat: PreTerm, ctorToData: Table[string, string]):
    tuple[isCtor: bool, name: string, args: seq[PreTerm]] =
  ## Like patHeadName, but nested constructor heads are classified against
  ## every known datatype (a nested `suc` is a constructor even when the
  ## node being split is over a different datatype). A bare variable
  ## naming a known constructor is a nullary constructor pattern.
  if pat.kind == pkVar:
    if ctorToData.hasKey(pat.name):
      return (true, pat.name, @[])
    return (false, pat.name, @[])
  var h = pat
  var args: seq[PreTerm] = @[]
  while h.kind == pkApp:
    args.add(h.c2)
    h = h.c1
  if h.kind == pkVar and ctorToData.hasKey(h.name):
    var rargs: seq[PreTerm] = @[]
    for i in countdown(args.high, 0): rargs.add(args[i])
    return (true, h.name, rargs)
  (false, "", @[])

proc collectPatVarSeq(pat: PreTerm, ctorToData: Table[string, string],
                      acc: var seq[string]) =
  ## Pattern variable names at every nesting depth (constructor heads are
  ## not variables, even bare nullary ones).
  let (isCtor, _, args) = patKindOf(pat, ctorToData)
  if isCtor:
    for a in args: collectPatVarSeq(a, ctorToData, acc)
  elif pat.kind == pkVar:
    acc.add(pat.name)
  # wildcards and ill-shaped patterns: handled by the coverage check

proc subsumesPat(p, q: PreTerm, ctorToData: Table[string, string]): bool
  ## Does pattern p subsume pattern q (every value matched by q is matched
  ## by p)? A variable/wildcard subsumes anything; a constructor pattern
  ## subsumes the same head with recursively subsuming arguments.

proc subsumesNests(ps, qs: seq[PreTerm],
                   ctorToData: Table[string, string]): bool =
  if ps.len != qs.len: return false
  for k in 0 ..< ps.len:
    if not subsumesPat(ps[k], qs[k], ctorToData): return false
  true

proc subsumesPat(p, q: PreTerm, ctorToData: Table[string, string]): bool =
  let (ip, hp, ap) = patKindOf(p, ctorToData)
  if not ip:
    # A genuine variable/wildcard subsumes anything (a bare pkVar naming
    # a constructor was classified as a constructor above).
    return p.kind == pkVar or p.kind == pkDiscard
  let (iq, hq, aq) = patKindOf(q, ctorToData)
  iq and hp == hq and subsumesNests(ap, aq, ctorToData)

proc subsumesAll(p: PreTerm, dataInfos: Table[string, SurfDecl],
                 ctorToData: Table[string, string]): bool =
  ## The pattern matches every value of its type: variables/wildcards, or
  ## a constructor pattern whose datatype has exactly this one constructor
  ## (so every value is headed by it) applied to recursively match-all
  ## patterns. (A bare `zero` is *not* match-all for Nat: it misses `suc`.)
  let (isCtor, head, args) = patKindOf(p, ctorToData)
  if not isCtor:
    return p.kind == pkVar or p.kind == pkDiscard
  let d2 = ctorToData.getOrDefault(head, "")
  if d2 == "" or not dataInfos.hasKey(d2): return false
  if dataInfos[d2].ctors.len != 1: return false
  for a in args:
    if not subsumesAll(a, dataInfos, ctorToData): return false
  true

proc ctorNamesOf(dd: SurfDecl): seq[string] =
  result = @[]
  for c in dd.ctors: result.add(c.name)

proc checkMatrixCoverage(rows: seq[MatrixRow], dd: SurfDecl,
                         dataInfos: Table[string, SurfDecl],
                         ctorToData: Table[string, string], ctxMsg: string,
                         loc: Loc): seq[seq[MatrixRow]] =
  ## Per-constructor row lists (in dd.ctors order) for one split node.
  ## Overlap is by subsumption: a constructor-headed row overlaps iff an
  ## earlier row for the same head subsumes its nested patterns (so
  ## `| (suc zero)` then `| (suc (suc n))` is fine, but `| (suc x)` then
  ## `| (suc zero)` is an overlap). A variable/wildcard row is redundant
  ## iff every constructor is already fully covered. Raises on overlap,
  ## redundancy, missing cases, unknown constructors, bad arities, and
  ## ill-shaped patterns.
  result = newSeq[seq[MatrixRow]](dd.ctors.len)
  let ctorNames = ctorNamesOf(dd)
  var covered = initTable[string, seq[int]]()
  for cn in ctorNames: covered[cn] = @[]
  proc ctorIndex(nm: string): int =
    for i, c in dd.ctors:
      if c.name == nm: return i
    -1
  proc allWildNests(nested: seq[PreTerm]): bool =
    for p in nested:
      if not subsumesAll(p, dataInfos, ctorToData): return false
    true
  for ri, row in rows:
    let (isCtor, headName, nargs) = patKindOf(row.pats[0], ctorToData)
    if isCtor:
      let ci = ctorIndex(headName)
      if ci < 0:
        raise elabErr(row.cloc, "'" & headName & "' is not a constructor of '" &
          dd.dname & "'" & ctxMsg)
      if nargs.len != dd.ctors[ci].tele.len:
        raise elabErr(row.cloc, "constructor '" & headName & "' takes " &
          $dd.ctors[ci].tele.len & " arguments but pattern has " & $nargs.len)
      # Overlap against every earlier row. A constructor-headed earlier row
      # overlaps iff it subsumes this row's nested patterns *and* every
      # other column; a variable/wildcard earlier row overlaps iff it
      # subsumes this row on all columns. (For a single column this is the
      # old per-constructor check.)
      for qj in 0 ..< ri:
        let q = rows[qj]
        let (qIsCtor, qHead, qNargs) = patKindOf(q.pats[0], ctorToData)
        var subsumed = false
        if qIsCtor and qHead == headName:
          subsumed = subsumesNests(qNargs, nargs, ctorToData) and
            subsumesNests(q.pats[1 .. ^1], row.pats[1 .. ^1], ctorToData)
        elif not qIsCtor:
          subsumed = subsumesNests(q.pats, row.pats, ctorToData)
        if subsumed:
          raise elabErr(row.cloc, "overlapping clauses: '" & headName &
            "' already covered by the clause at " & $q.cloc.line & ":" &
            $q.cloc.col & ctxMsg)
      covered[headName].add(ri)
    else:
      if row.pats[0].kind != pkVar and row.pats[0].kind != pkDiscard:
        raise elabErr(row.cloc, "pattern must be a constructor pattern, a " &
          "variable, or a wildcard `_`" & ctxMsg)
      # A variable/wildcard row is redundant iff every constructor is
      # already covered *for the values this row matches*: a constructor
      # counts as covered when an earlier row covers its head with
      # match-all nested patterns (or is itself a catch-all) and subsumes
      # this row on every other column. Single-column subsumption on the
      # other columns is vacuous, recovering the old check.
      var newCover = 0
      for cn in ctorNames:
        var full = false
        for qj in 0 ..< ri:
          let q = rows[qj]
          let (qIsCtor, qHead, qNargs) = patKindOf(q.pats[0], ctorToData)
          let coversHead = (not qIsCtor) or
            (qHead == cn and allWildNests(qNargs))
          if coversHead and
             subsumesNests(q.pats[1 .. ^1], row.pats[1 .. ^1], ctorToData):
            full = true
            break
        if not full:
          covered[cn].add(ri)
          inc newCover
      if newCover == 0:
        raise elabErr(row.cloc, "redundant clause: every constructor is " &
          "already covered by an earlier clause" & ctxMsg)
  for ci, ctor in dd.ctors:
    if covered[ctor.name].len == 0:
      raise elabErr(loc, "missing case for constructor '" & ctor.name &
        "' of '" & dd.dname & "'" & ctxMsg)
    for qj in covered[ctor.name]:
      result[ci].add(rows[qj])

proc specializeRows(rows: seq[MatrixRow], dd: SurfDecl, ci: int,
                    ctorToData: Table[string, string],
                    loc: Loc): seq[MatrixRow] =
  ## Rows for constructor dd.ctors[ci]: constructor-headed rows contribute
  ## their nested argument patterns; variable/wildcard rows contribute
  ## fresh wildcards and record a catch-all substitution.
  let ctor = dd.ctors[ci]
  for row in rows:
    let (isCtor, headName, nargs) = patKindOf(row.pats[0], ctorToData)
    if isCtor:
      doAssert headName == ctor.name
      doAssert nargs.len == ctor.tele.len  # checked by coverage
      var npats = nargs
      for p in row.pats[1 .. ^1]: npats.add(p)
      result.add(MatrixRow(pats: npats,
                           rhs: copyPre(row.rhs), cloc: row.cloc,
                           src: row.src, catchVar: ""))
    else:
      var npats: seq[PreTerm] = @[]
      for _ in ctor.tele: npats.add(mkDiscard(loc))
      for p in row.pats[1 .. ^1]: npats.add(p)
      let cv = if row.pats[0].kind == pkVar: row.pats[0].name else: ""
      result.add(MatrixRow(pats: npats,
                           rhs: copyPre(row.rhs), cloc: row.cloc,
                           src: row.src, catchVar: cv))

proc analyzeColType(ctx: ClauseCtx, col: MatrixCol): tuple[params: seq[PreTerm],
    idxTerms: seq[PreTerm]] =
  ## Decompose a nested column's scrutinee type `D params idxs`. Index
  ## terms must be variables (rigid indices under a nested match are
  ## rejected with a clear error rather than miscompiled).
  let dd = ctx.dataInfos[col.dataName]
  let spine = flattenAppSpine(col.argTy)
  let nParams = dd.params.len
  let (indexTele, _) = flattenPiPre(dd.indexTy)
  if spine.len == 0 or spine[0].kind != pkVar or
     spine[0].name != col.dataName or
     spine.len - 1 != nParams + indexTele.len:
    raise elabErr(ctx.loc, "'def' clauses: nested match scrutinee has " &
      "malformed type (expected '" & col.dataName & "' applied to " &
      $nParams & " parameter(s) and " & $indexTele.len & " indice(s))")
  var params: seq[PreTerm] = @[]
  for i in 1 .. nParams: params.add(spine[i])
  var idxTerms: seq[PreTerm] = @[]
  for i in 1 + nParams ..< spine.len:
    if spine[i].kind != pkVar:
      raise elabErr(ctx.loc, "'def' clauses: nested match on '" &
        col.dataName & "' requires variable indices")
    idxTerms.add(spine[i])
  (params, idxTerms)

proc buildNestedMotive(ctx: ClauseCtx, dd: SurfDecl,
                       paramSubstI: seq[(string, PreTerm)],
                       paramsI: seq[PreTerm], tail: TailCtx): PreTerm =
  ## Motive for a nested split: `lam(idxs: I) => lam(_ : D params idxs) => BODY`.
  ## Nested splits are always under a method that already binds the rest
  ## (`tail.restBound`), so BODY is the stripped `tail.retTy`. The body is
  ## constant in the indices (the outer constructor's index refinement is
  ## already applied), but the eliminator still takes them.
  let (indexTele, _) = flattenPiPre(dd.indexTy)
  var midxNames: seq[string] = @[]
  for i in 0 ..< indexTele.len:
    var nm = "midxn" & $i
    var k = 0
    while nm in ctx.usedNames:
      nm = "midxn" & $i & "_" & $k
      inc k
    ctx.usedNames.incl(nm)
    midxNames.add(nm)
  var scrTy = mkVar(dd.dname, ctx.loc)
  for pt in paramsI: scrTy = mkApp(scrTy, pt, ctx.loc)
  for mn in midxNames: scrTy = mkApp(scrTy, mkVar(mn, ctx.loc), ctx.loc)
  result = mkLam("_motive", scrTy, tail.retTy, ctx.loc)
  # Issue #112: dependent index telescopes substitute old->new in order.
  var idxSubst: seq[(string, PreTerm)] = @[]
  var indexTysSub: seq[PreTerm] = @[]
  for j in 0 ..< indexTele.len:
    indexTysSub.add(substPreN(substPreN(indexTele[j].ty, paramSubstI,
                                        ctx.fresh), idxSubst, ctx.fresh))
    idxSubst.add((indexTele[j].name, mkVar(midxNames[j], ctx.loc)))
  for j in countdown(midxNames.high, 0):
    result = mkLam(midxNames[j], indexTysSub[j], result, ctx.loc)

proc freshIhName(ctx: ClauseCtx, loc: Loc): string =
  ## A globally fresh IH binder name; a user pattern variable with the
  ## generated shape is a hard error (it would be silently misread).
  while true:
    let nm = "ih" & $ctx.ihFresh
    inc ctx.ihFresh
    if nm in ctx.allPatVars:
      raise elabErr(loc, "pattern variable '" & nm &
        "' clashes with a generated induction hypothesis name; " &
        "rename the pattern variable")
    if nm notin ctx.usedNames:
      ctx.usedNames.incl(nm)
      return nm

proc freshPkgName(tr: PkgTransform, path, base: string): string =
  if path in tr.pkgNames:
    return tr.pkgNames[path]
  var k = 0
  while true:
    let nm = "__eponym_" & base & $k
    if nm notin tr.ctx.usedNames and nm notin tr.ctx.allPatVars:
      tr.ctx.usedNames.incl(nm)
      tr.pkgNames[path] = nm
      return nm
    inc k

proc mapFstListTerm(tr: PkgTransform, pkgsName: string,
                    loc: Loc): PreTerm =
  ## `List Target` value denoted by a tail pattern variable bound
  ## against the package list: map first projection over it.
  let pkg = freshPkgName(tr, "mapfst-pkg", "map_pkg")
  let pkgs = freshPkgName(tr, "mapfst-pkgs", "map_pkgs")
  let ih = freshPkgName(tr, "mapfst-ih", "map_ih")
  let listPkgTy = mkApp(mkVar("List", loc), tr.packageTy, loc)
  let listElemTy = mkApp(mkVar("List", loc), tr.elemTy, loc)
  let motive = mkLam(pkgs, listPkgTy, listElemTy, loc)
  let consMethod = mkLam(pkg, tr.packageTy,
    mkLam(pkgs, listPkgTy,
      mkLam(ih, listElemTy,
        mkApp(mkApp(mkApp(mkVar("cons", loc), tr.elemTy, loc),
                    mkFst(mkVar(pkg, loc), loc), loc),
              mkVar(ih, loc), loc), loc), loc), loc)
  result = mkVar(elimNameFor("List"), loc)
  for arg in [tr.packageTy, motive,
              mkApp(mkVar("nil", loc), tr.elemTy, loc), consMethod,
              mkVar(pkgsName, loc)]:
    result = mkApp(result, arg, loc)

proc transformElemPat(tr: PkgTransform, pat: PreTerm, path: string,
                      rhs: var PreTerm,
                      rowExtra: var Table[string, PreTerm]): PreTerm =
  ## Element pattern -> package pattern (see PkgTransform).
  let (isCtor, _, _) = patKindOf(pat, tr.ctx.ctorToData)
  if isCtor:
    let pkg = freshPkgName(tr, path, "pkg")
    var known = false
    for (p, _) in tr.extraCols:
      if p == path: known = true
    if not known:
      tr.extraCols.add((path, MatrixCol(
        term: mkFst(mkVar(pkg, pat.loc), pat.loc),
        dataName: tr.occ.target, isData: true,
        explicitPos: tr.explicitPos, argTy: tr.elemTy)))
    rowExtra[path] = pat
    return mkVar(pkg, pat.loc)
  if pat.kind == pkVar:
    let pkg = freshPkgName(tr, path, "pkg")
    rhs = substPre(rhs, pat.name, mkFst(mkVar(pkg, pat.loc), pat.loc),
                   tr.ctx.fresh)
    if path notin tr.recPaths:
      tr.recPaths.incl(path)
      tr.ctx.recPairs.add((fname: tr.fname, rv: pkg, ihn: "",
        nested: tr.nested, hoArity: 0, proj: "pkg", prefix: tr.prefix))
    return mkVar(pkg, pat.loc)
  if pat.kind == pkDiscard:
    return mkDiscard(pat.loc)
  raise elabErr(pat.loc, "'def' clauses: cannot pattern-match on '" &
    $pat & "': the argument type is not a data type")

proc transformTailPat(tr: PkgTransform, pat: PreTerm, path: string,
                      rhs: var PreTerm,
                      rowExtra: var Table[string, PreTerm]): PreTerm =
  ## List-of-element pattern -> list-of-package pattern.
  let (isCtor, head, args) = patKindOf(pat, tr.ctx.ctorToData)
  if isCtor:
    if head == "nil":
      if args.len != 0:
        raise elabErr(pat.loc, "constructor 'nil' takes 0 arguments " &
          "but pattern has " & $args.len)
      return mkVar("nil", pat.loc)
    if head == "cons":
      if args.len != 2:
        raise elabErr(pat.loc, "constructor 'cons' takes 2 arguments " &
          "but pattern has " & $args.len)
      let headPat = transformElemPat(tr, args[0], path & ".head", rhs,
                                     rowExtra)
      let tailPat = transformTailPat(tr, args[1], path & ".tail", rhs,
                                     rowExtra)
      return mkApp(mkApp(mkVar("cons", pat.loc), headPat, pat.loc),
                   tailPat, pat.loc)
    raise elabErr(pat.loc, "'" & head &
      "' is not a constructor of 'List'")
  if pat.kind == pkVar:
    let pkgs = freshPkgName(tr, path, "pkgs")
    rhs = substPre(rhs, pat.name, mapFstListTerm(tr, pkgs, pat.loc),
                   tr.ctx.fresh)
    return mkVar(pkgs, pat.loc)
  if pat.kind == pkDiscard:
    return mkDiscard(pat.loc)
  raise elabErr(pat.loc, "'def' clauses: cannot pattern-match on '" &
    $pat & "': the argument type is not a data type")

proc transformContainerElementPatterns(ctx: ClauseCtx, fieldIdx: int,
    occ: ContainerOcc, ihName: string, ihTy: PreTerm, fname: string,
    prefix: int, nested: bool, cols: var seq[MatrixCol],
    rows: var seq[MatrixRow]) =
  ## Rewrite nested `Option`/`List` element patterns on one
  ## container field onto the field's package IH column (#581).
  ## The field binder itself stays bound (a variable/wildcard row
  ## keeps denoting the field value); only constructor-pattern
  ## rows split, and they split the package IH, whose shape
  ## correlates element and hypothesis by construction.
  let tr = PkgTransform(ctx: ctx, occ: occ,
    elemTy: containerElemTy(occ, ctx.loc),
    packageTy: flattenAppSpine(ihTy)[1],
    fname: fname, prefix: prefix, nested: nested,
    explicitPos: cols[fieldIdx].explicitPos,
    pkgNames: initTable[string, string](),
    recPaths: initHashSet[string](), extraCols: @[])
  var rowExtras: seq[Table[string, PreTerm]] = @[]
  for ri in 0 ..< rows.len:
    var extra = initTable[string, PreTerm]()
    let pat = rows[ri].pats[fieldIdx]
    let (isCtor, head, args) = patKindOf(pat, ctx.ctorToData)
    if isCtor:
      if occ.kind == "Option":
        if head == "none":
          if args.len != 0:
            raise elabErr(pat.loc, "constructor 'none' takes 0 " &
              "arguments but pattern has " & $args.len)
          rows[ri].pats[fieldIdx] = mkVar("none", pat.loc)
        elif head == "some":
          if args.len != 1:
            raise elabErr(pat.loc, "constructor 'some' takes 1 " &
              "argument but pattern has " & $args.len)
          rows[ri].pats[fieldIdx] = mkApp(mkVar("some", pat.loc),
            transformElemPat(tr, args[0], "elem", rows[ri].rhs, extra),
            pat.loc)
        else:
          raise elabErr(pat.loc, "'" & head &
            "' is not a constructor of 'Option'")
      else:
        rows[ri].pats[fieldIdx] = transformTailPat(tr, pat, "list",
                                                   rows[ri].rhs, extra)
    elif pat.kind in {pkVar, pkDiscard}:
      rows[ri].pats[fieldIdx] = mkDiscard(pat.loc)
    else:
      raise elabErr(pat.loc, "'def' clauses: cannot pattern-match " &
        "on '" & $pat & "': the argument type is not a data type")
    rowExtras.add(extra)
  cols[fieldIdx].term = mkVar(ihName, ctx.loc)
  cols[fieldIdx].dataName = occ.kind
  cols[fieldIdx].isData = true
  cols[fieldIdx].argTy = ihTy
  for ei, (path, col) in tr.extraCols:
    cols.insert(col, fieldIdx + 1 + ei)
    for ri in 0 ..< rows.len:
      rows[ri].pats.insert(
        rowExtras[ri].getOrDefault(path, mkDiscard(ctx.loc)),
        fieldIdx + 1 + ei)

proc assembleLeaf(ctx: ClauseCtx, cols: seq[MatrixCol], rows: seq[MatrixRow],
                  tail: TailCtx): PreTerm =
  ## No column has a constructor pattern: the first row matches everything
  ## left in this branch (later rows are shadowed here). Substitute variable
  ## patterns by their column terms. The rest arguments are bound by the
  ## enclosing method (see compileBranch), so no binding happens here.
  let row = rows[0]
  var rhs = row.rhs
  for i, col in cols:
    let p = row.pats[i]
    if p.kind == pkVar:
      rhs = substPre(rhs, p.name, col.term, ctx.fresh)
    elif p.kind != pkDiscard:
      raise elabErr(row.cloc, "'def' clauses: cannot pattern-match on '" &
        $p & "': the argument type is not a data type")
  result = rhs

proc compileMatrixNode(ctx: ClauseCtx, cols: seq[MatrixCol],
                       rows: seq[MatrixRow], tail: TailCtx,
                       ctxMsg: string): PreTerm
  ## Compile one split node: the first column with a constructor pattern
  ## becomes one eliminator application; otherwise assemble the leaf.

proc compileBranch(ctx: ClauseCtx, dd: SurfDecl, ci: int,
                   cols: seq[MatrixCol], rows: seq[MatrixRow], tail: TailCtx,
                   hasTail: bool, ctxMsg: string): PreTerm =
  ## Compile the method(s) for constructor dd.ctors[ci] of the split on
  ## cols[0]. `hasTail=false` only for the top split: then the rest
  ## binders are canonicalized and the tail type computed here; nested
  ## splits inherit the enclosing constructor's tail.
  let ctor = dd.ctors[ci]
  var sub0 = specializeRows(rows, dd, ci, ctx.ctorToData, ctx.loc)
  # Parameter substitution for this data type.
  var paramSubstI: seq[(string, PreTerm)] = @[]
  for i, p in dd.params: paramSubstI.add((p.name, cols[0].params[i]))
  # Canonical constructor-argument binders. Positions where every row
  # agrees on one variable keep the user's name; anything else (nested
  # patterns, wildcards, disagreement) gets a fresh name, with each row's
  # pattern variable substituted accordingly.
  var argNames: seq[string] = @[]
  var chosen = initHashSet[string]()
  for i, te in ctor.tele:
    var agreeName = ""
    var ok = true
    for r in sub0:
      let p = r.pats[i]
      if p.kind == pkVar:
        if agreeName == "": agreeName = p.name
        elif agreeName != p.name: ok = false
      else: ok = false
    var nm: string
    if ok and agreeName != "" and agreeName notin chosen and
        agreeName notin ctx.argBinderNames:
      nm = agreeName
      ctx.argBinderNames.incl(nm)
    else:
      let base = if te.name.len > 0: te.name else: "carg"
      nm = base
      var k = 0
      while nm in ctx.usedNames or isIhName(nm) or nm in chosen:
        nm = base & "'" & $k
        inc k
      ctx.usedNames.incl(nm)
      ctx.argBinderNames.incl(nm)
    chosen.incl(nm)
    argNames.add(nm)
  # Name substitution: constructor tele names := argument binders.
  var nameSubst: seq[(string, PreTerm)] = @[]
  for i, te in ctor.tele:
    nameSubst.add((te.name, mkVar(argNames[i], ctx.loc)))
  # Constructor return indices, with params and tele names substituted.
  var retIdx = substPreSeq(extractIndices(ctor.retTy, dd.dname,
                                          dd.params.len, ctor.cloc),
                           paramSubstI, ctx.fresh)
  retIdx = substPreSeq(retIdx, nameSubst, ctx.fresh)
  # Issue #80: impossible-clause check — the constructor's return indices
  # must be compatible with the scrutinee's indices.
  var bound80 = ctx.teleNames
  for an in argNames: bound80.incl(an)
  for j in 0 ..< min(cols[0].idxTerms.len, retIdx.len):
    let nc = noConfusionConflictPre(retIdx[j], cols[0].idxTerms[j],
                                    ctx.ctorToData, bound80)
    if nc.bad:
      raise elabErr(sub0[0].cloc, "impossible clause for constructor '" &
        ctor.name & "': " & nc.reason & ctxMsg)
  # Constructor argument types with params/names substituted.
  var argTys: seq[PreTerm] = @[]
  for te in ctor.tele:
    argTys.add(substPreN(substPreN(te.ty, paramSubstI, ctx.fresh),
                         nameSubst, ctx.fresh))
  # The tail: computed here for the top split, inherited for nested ones.
  # The rest binders are bound at the method level (see below): nested
  # splits scrutinize the rest binders, so they must be in scope at the
  # split site rather than bound at the leaves.
  var tailOut = tail
  var matchCols: seq[MatrixCol] = @[]
  var idxSubst: seq[(string, PreTerm)] = @[]
  if not hasTail:
    for j, v in ctx.scrIdxVars: idxSubst.add((v, retIdx[j]))
    # Explicit argument positions after the scrutinee: the match columns.
    var expTis: seq[int] = @[]
    for ti in ctx.sPos + 1 .. ctx.tele.high:
      if not ctx.tele[ti].impl: expTis.add(ti)
    # Canonical rest binders, freshened against every name in sight. Base
    # name: this constructor's first row's variable pattern for the column
    # when it has one, else the telescope binder name. (Pattern variables
    # are substituted by these binders per row at the leaves, so no eager
    # per-row substitution is needed here.)
    var canonNames: seq[string] = @[]
    for ep_i, ti in expTis:
      let p0 = sub0[0].pats[ctor.tele.len + ep_i]
      var base = if p0.kind == pkVar and p0.name.len > 0: p0.name
                 elif ctx.tele[ti].name.len > 0: ctx.tele[ti].name
                 else: "marg" & $ep_i
      var nm = base
      var k = 0
      while nm in ctx.usedNames or isIhName(nm):
        nm = base & "'" & $k
        inc k
      ctx.usedNames.incl(nm)
      canonNames.add(nm)
    # Rest binders in telescope order (implicits keep their tele names).
    # Telescope names are rewritten to the canonical ones so dependent
    # rest types stay well-scoped.
    var restNames: seq[string] = @[]
    var restTys: seq[PreTerm] = @[]
    var teleToCanon: seq[(string, PreTerm)] = @[]
    var ep_i = 0
    for ti in ctx.sPos + 1 .. ctx.tele.high:
      var bn: string
      if ctx.tele[ti].impl:
        bn = if ctx.tele[ti].name.len > 0: ctx.tele[ti].name else: "x" & $ti
      else:
        bn = canonNames[ep_i]
        inc ep_i
      restNames.add(bn)
      restTys.add(substPreN(substPreN(substPreN(ctx.tele[ti].ty,
                                                ctx.paramSubst, ctx.fresh),
                                     idxSubst, ctx.fresh),
                            teleToCanon, ctx.fresh))
      if ctx.tele[ti].name.len > 0 and ctx.tele[ti].name != bn:
        teleToCanon.add((ctx.tele[ti].name, mkVar(bn, ctx.loc)))
    # Build the match columns (one per explicit post-scrutinee argument):
    # their terms are the canonical rest binders, bound by this method's
    # lambda nest below, so nested splits on them are well-scoped. The
    # rows' pattern vectors already carry the rest patterns (merged at
    # the top level), aligned with `newCols & matchCols`.
    ep_i = 0
    var ri = 0
    for ti in ctx.sPos + 1 .. ctx.tele.high:
      if not ctx.tele[ti].impl:
        var h = restTys[ri]
        while h.kind == pkApp: h = h.c1
        let isD = h.kind == pkVar and ctx.dataInfos.hasKey(h.name)
        var expPos = 0
        for tj in 0 ..< ti:
          if not ctx.tele[tj].impl: inc expPos
        matchCols.add(MatrixCol(term: mkVar(restNames[ri], ctx.loc),
                                dataName: (if isD: h.name else: ""),
                                isData: isD, matchCol: true,
                                explicitPos: expPos,
                                argTy: restTys[ri]))
        inc ep_i
      inc ri
    var midxToRet: seq[(string, PreTerm)] = @[]
    for j, mn in ctx.motiveIdxNames: midxToRet.add((mn, retIdx[j]))
    # The tail's Pi binders use canonical rest names, so the motive body
    # gets the tele->canonical rewrite as well.
    tailOut = TailCtx(restNames: restNames, restTys: restTys,
                      tailTy: substPreN(substPreN(ctx.cBody, teleToCanon,
                                                 ctx.fresh),
                                        midxToRet, ctx.fresh),
                      retTy: substPreN(substPreN(ctx.cBodyRet, teleToCanon,
                                                ctx.fresh),
                                       midxToRet, ctx.fresh),
                      restBound: false)
  else:
    # Nested split: the rest binders are bound by the enclosing method's
    # lambda nest, so this method must not re-bind them.
    tailOut.restBound = true
  # Catch-all and pattern-variable substitutions per row.
  var ctorApp = mkVar(ctor.name, ctx.loc)
  for an in argNames: ctorApp = mkApp(ctorApp, mkVar(an, ctx.loc), ctx.loc)
  for r in sub0.mitems:
    if r.catchVar != "":
      r.rhs = substPre(r.rhs, r.catchVar, ctorApp, ctx.fresh)
    for i in 0 ..< ctor.tele.len:
      let p = r.pats[i]
      if p.kind == pkVar and p.name != argNames[i]:
        r.rhs = substPre(r.rhs, p.name, mkVar(argNames[i], ctx.loc),
                         ctx.fresh)
  # Induction hypotheses for recursive arguments. Direct, higher-order
  # (Pi telescope), and container/wrapper occurrences (#581) all take
  # the eliminator's IH type, with the clause motive in place of the
  # eliminator's named motive: at the top split the motive body with
  # its index binders substituted; at a nested split the constant
  # stripped tail `Ret` (the rest binders are bound by the enclosing
  # method). Recursive calls rewrite to IH applications in
  # replaceRecCalls: direct subterm, higher-order application
  # `f (k a...)`, and Sigma projection `f (snd s)` / `f (fst s)`.
  let clauseMotive: MotiveFn =
    proc(indices: seq[PreTerm], elem: PreTerm): PreTerm =
      if hasTail:
        result = copyPre(tailOut.retTy)
      else:
        result = ctx.cBody
        for j, mn in ctx.motiveIdxNames:
          if j < indices.len:
            result = substPre(result, mn, indices[j], ctx.fresh)
  var ihTys = newSeq[PreTerm](ctor.tele.len)
  var ihNames = newSeq[string](ctor.tele.len)
  # Direct-leaf Option/List container fields whose nested element
  # patterns rewrite onto the package IH column (#581).
  var fieldPkg = newSeq[tuple[occ: ContainerOcc, fname: string,
                              prefix: int]](ctor.tele.len)
  for ti, te in ctor.tele:
    # Joint mutual compilation (#581): a field targeting any group
    # member takes that member's clause motive and rewrites calls
    # to that member's def. Single-def compilation (and a nested
    # split's own-family fields) keep the splitCtorArg path.
    var jointTarget = ""
    var hoTele: seq[tuple[name: string, ty: PreTerm]] = @[]
    var argIndices: seq[PreTerm] = @[]
    var container = ContainerOcc()
    var isRecField = false
    if ctx.jointGroup.len > 0:
      let (target, jHoTele, childIndex, jContainer) =
        mutualRecursiveField(te.ty, ctx.jointGroup, ctor.name, te.name,
          ctor.cloc, unsafeAddr ctx.dataInfos)
      if target.len > 0:
        jointTarget = target
        hoTele = jHoTele
        container = jContainer
        if not childIndex.isNil: argIndices = @[childIndex]
        isRecField = true
    if not isRecField and mentionsFam(te.ty, dd.dname):
      (hoTele, argIndices, container) = splitCtorArg(te.ty, dd.dname,
        ctor.name, te.name, dd.params.len, ctor.cloc, unsafeAddr ctx.dataInfos)
      isRecField = true
    if isRecField:
      let fieldMotive: MotiveFn =
        if jointTarget.len == 0 or hasTail: clauseMotive
        else:
          let jd = ctx.jointDefs[jointTarget]
          proc(indices: seq[PreTerm], elem: PreTerm): PreTerm =
            result = copyPre(jd.cBody)
            for j, mn in jd.motiveIdxNames:
              if j < indices.len:
                result = substPre(result, mn, indices[j], ctx.fresh)
      let ihN = freshIhName(ctx, sub0[0].cloc)
      var taken: seq[string] = @[]
      for nm in ctx.usedNames: taken.add(nm)
      for nm in argNames: taken.add(nm)
      var ihTy: PreTerm
      var hoArity = 0
      var proj = ""
      var occSub = ContainerOcc()
      if container.kind.len > 0:
        # Container/wrapper occurrence: substitute parameters and
        # earlier constructor binders into the occurrence, then take
        # the eliminator's container IH type at the clause motive.
        var occ = container
        for (nm, repl) in paramSubstI & nameSubst:
          if repl.kind != pkVar or repl.name != nm:
            occ = substContainerOcc(occ, nm, repl)
        ihTy = containerIhTyM(occ, fieldMotive,
                              mkVar(argNames[ti], ctx.loc), taken, ctx.loc)
        occSub = occ
        if occ.kind == "Sigma" and occ.inner.isNil and
            occ.hoTele.len == 0:
          proj = if occ.sigmaMemberFirst: "fst" else: "snd"
      elif hoTele.len > 0:
        hoArity = hoTele.len
        let (freshTele, hoNames, hoSubst) =
          freshenHoTele(hoTele, taken, ctor.cloc)
        var argIdx = substPreSeq(argIndices, paramSubstI, ctx.fresh)
        argIdx = substPreSeq(argIdx, nameSubst, ctx.fresh)
        argIdx = substPreSeq(argIdx, hoSubst, ctx.fresh)
        var kApp = mkVar(argNames[ti], ctx.loc)
        for hn in hoNames:
          kApp = mkApp(kApp, mkVar(hn, ctor.cloc), ctx.loc)
        ihTy = fieldMotive(argIdx, kApp)
        for j in countdown(freshTele.high, 0):
          ihTy = mkPi(freshTele[j].name,
                      substPreN(substPreN(freshTele[j].ty, paramSubstI,
                                          ctx.fresh),
                                nameSubst, ctx.fresh),
                      ihTy, ctor.cloc)
      else:
        var argIdx = substPreSeq(argIndices, paramSubstI, ctx.fresh)
        argIdx = substPreSeq(argIdx, nameSubst, ctx.fresh)
        ihTy = fieldMotive(argIdx, mkVar(argNames[ti], ctx.loc))
      ihTys[ti] = ihTy
      ihNames[ti] = ihN
      let recFname = if jointTarget.len > 0:
                       ctx.jointDefs[jointTarget].defName
                     else: ctx.cdName
      let recPrefix = if jointTarget.len > 0:
                        ctx.jointDefs[jointTarget].scrPrefix
                      else: cols[0].explicitPos
      # A nested split's IH binders are supplied by the nested
      # eliminator at the constant stripped-tail motive: they
      # denote the nested match function, not this def, so a
      # recursive call on a nested pattern's subterm must not
      # rewrite to them (it previously miscompiled, e.g.
      # `clause([suc(suc(n))], f(n))`). Only top-split fields --
      # and container elements matched by a variable pattern,
      # whose package IH comes from the top eliminator -- rewrite;
      # nested recursive calls reject by name in
      # checkClauseTermination.
      if not hasTail:
        ctx.recPairs.add((
          fname: recFname,
          rv: argNames[ti], ihn: ihN, nested: hasTail,
          hoArity: hoArity, proj: proj,
          prefix: recPrefix))
        if occSub.kind in ["Option", "List"] and occSub.inner.isNil and
            occSub.hoTele.len == 0:
          fieldPkg[ti] = (occSub, recFname, recPrefix)
  # Columns for the constructor arguments; recurse into nested patterns.
  var newCols: seq[MatrixCol] = @[]
  for i, te in ctor.tele:
    let aty = argTys[i]
    var h = aty
    while h.kind == pkApp: h = h.c1
    var isD = false
    var dn = ""
    if h.kind == pkVar and ctx.dataInfos.hasKey(h.name):
      isD = true
      dn = h.name
    newCols.add(MatrixCol(term: mkVar(argNames[i], ctx.loc), dataName: dn,
                          isData: isD, explicitPos: cols[0].explicitPos,
                          argTy: aty))
  let restCols = if hasTail: cols[1 .. ^1] else: matchCols
  var allCols = newCols & restCols
  # Nested container element patterns split the package IH, not
  # the field (#581). Right-to-left so inserted extra columns do
  # not shift the field indices still to process.
  for ti in countdown(ctor.tele.high, 0):
    if fieldPkg[ti].occ.kind.len > 0:
      var splits = false
      for r in sub0:
        if patKindOf(r.pats[ti], ctx.ctorToData).isCtor:
          splits = true
      if splits:
        transformContainerElementPatterns(ctx, ti, fieldPkg[ti].occ,
          ihNames[ti], ihTys[ti], fieldPkg[ti].fname,
          fieldPkg[ti].prefix, hasTail, allCols, sub0)
  let inner = compileMatrixNode(ctx, allCols, sub0, tailOut,
                                ctxMsg & " (under '" & ctor.name & "')")
  # Lambda nest: args, then IHs (in tele order, IH after its var), then
  # the rest binders — unless the rest is already bound by an enclosing
  # split node (`tailOut.restBound`), in which case nested splits see the
  # enclosing binders and use the stripped tail `retTy`. Each mkLam wraps
  # outside the previous, so the rest binders are wrapped first.
  result = inner
  if not tailOut.restBound:
    for ri in countdown(tailOut.restNames.high, 0):
      result = mkLam(tailOut.restNames[ri], tailOut.restTys[ri], result,
                     ctx.loc)
  for ti in countdown(ctor.tele.high, 0):
    if not ihTys[ti].isNil:
      result = mkLam(ihNames[ti], ihTys[ti], result, ctx.loc)
    result = mkLam(argNames[ti], argTys[ti], result, ctx.loc)

proc compileMatrixNode(ctx: ClauseCtx, cols: seq[MatrixCol],
                       rows: seq[MatrixRow], tail: TailCtx,
                       ctxMsg: string): PreTerm =
  ## Compile one split node: the first column with a constructor pattern
  ## becomes one eliminator application; otherwise assemble the leaf.
  var j = -1
  for cji in 0 ..< cols.len:
    for row in rows:
      let (isCtor, headName, _) = patKindOf(row.pats[cji], ctx.ctorToData)
      if isCtor:
        if not cols[cji].isData:
          raise elabErr(row.cloc,
            "'def' clauses: cannot pattern-match on '" & headName &
            "': the argument type is not a data type" & ctxMsg)
        j = cji
        break
    if j >= 0: break
  if j < 0:
    return assembleLeaf(ctx, cols, rows, tail)
  # Swap the split column to the front (patterns move with it).
  var cols2 = cols
  cols2[0] = cols[j]
  cols2[j] = cols[0]
  var rows2 = rows
  if j != 0:
    for r in rows2.mitems:
      let t = r.pats[0]
      r.pats[0] = r.pats[j]
      r.pats[j] = t
  let dd = ctx.dataInfos[cols2[0].dataName]
  if cols2[0].dataName in ctx.mutualFamilies:
    raise elabErr(rows2[0].cloc, "'def' clauses: nested pattern split " &
      "over mutual-group family '" & cols2[0].dataName &
      "' is not yet supported (use the '" &
      elimNameFor(cols2[0].dataName) & "' eliminator directly)" & ctxMsg)
  # Analyze the column type once for this split.
  let (paramsI, idxTermsI) = analyzeColType(ctx, cols2[0])
  cols2[0].params = paramsI
  cols2[0].idxTerms = idxTermsI
  let perCtor = checkMatrixCoverage(rows2, dd, ctx.dataInfos, ctx.ctorToData,
                                ctxMsg, ctx.loc)
  # The motive: constant in the indices, body is the inherited tail.
  var paramSubstI: seq[(string, PreTerm)] = @[]
  for i, p in dd.params: paramSubstI.add((p.name, paramsI[i]))
  let motive = buildNestedMotive(ctx, dd, paramSubstI, paramsI, tail)
  var methods: seq[PreTerm] = @[]
  for ci, ctor in dd.ctors:
    methods.add(compileBranch(ctx, dd, ci, cols2, perCtor[ci], tail, true,
                              ctxMsg))
  result = mkVar(elimNameFor(dd.dname), ctx.loc)
  for i, p in dd.params:
    if not p.impl:
      result = mkApp(result, paramsI[i], ctx.loc)
  result = mkApp(result, motive, ctx.loc)
  for m in methods: result = mkApp(result, m, ctx.loc)
  for it in idxTermsI: result = mkApp(result, it, ctx.loc)
  result = mkApp(result, cols2[0].term, ctx.loc)



type ClausePrep = object
  ## Per-def clause-compilation preparation (#581 joint mutual):
  ## everything compileBranch and the eliminator-application
  ## assembly need from one clause def, so a mutual block can
  ## prepare every member's def first and then compile methods
  ## jointly against all members' motives.
  cd: ClausesDef
  loc: Loc
  dataName: string
  dataDecl: SurfDecl
  ctorToData: Table[string, string]
  mutualFamilies: HashSet[string]
  perCtorTop: seq[seq[MatrixRow]]
  tele: seq[tuple[name: string, ty: PreTerm, impl: bool]]
  teleNames: HashSet[string]
  sPos: int
  scrPrefix: int  # explicit-argument position of the scrutinee
  retTy: PreTerm
  paramTerms: seq[PreTerm]
  scrIdxTerms: seq[PreTerm]
  scrIdxVars: seq[string]
  paramSubst: seq[(string, PreTerm)]
  motive: PreTerm
  motiveIdxNames: seq[string]
  cBody: PreTerm
  cBodyRet: PreTerm
  usedNames: HashSet[string]
  allPatVars: HashSet[string]
  fresh: int
  domS: PreTerm

proc prepClauseDef(cd: ClausesDef, globals: var Globals,
                   ms: var MetaStore,
                   dataInfos: var Table[string, SurfDecl],
                   allowMutualFamily: bool): ClausePrep =
  ## Validate one clause def (coverage, patterns, scrutinee
  ## analysis) and build its clause motive. A def over a
  ## mutual-group family is admitted only when the caller is
  ## compiling the whole group jointly (`allowMutualFamily`).
  profilePhase(epClause):
      let loc = cd.loc
      resetQVars(ms)  # Issue #66: fresh quantity-variable scope per declaration
      # 1. Find the scrutinee's data type from the type signature.
      #    Explicit index/parameter binders before the scrutinee
      #    (#581) form a prefix: their patterns are wildcard/variable
      #    only and drop out of the matrix, so the lowering is the
      #    implicit-index form's.
      let (dataName, selSPos, scrPrefix0, prefixNames) =
        clauseScrutinee(cd, dataInfos)
      if dataName == "":
        raise elabErr(loc, "'def' clauses require the first explicit argument " &
          "to have a data type; none found in the type signature")
      let dataDecl = dataInfos[dataName]
      # Issue #80: constructor -> datatype map for the impossible-clause check.
      var ctorToData = initTable[string, string]()
      for dn, dd in dataInfos:
        for ctor in dd.ctors: ctorToData[ctor.name] = dn
      let elimName = elimNameFor(dataName)
      if not globals.hasKey(elimName):
        raise elabErr(loc, "eliminator '" & elimName & "' not found for data '" &
          dataName & "'")
      # Mutual-group families: their eliminator takes every member's
      # motive and methods, so clause compilation over one member
      # would need every member's clauses jointly. Detect by binder
      # count against the single-family eliminator shape and reject
      # by name (previously a garbage conversion error).
      var mutualFamilies = initHashSet[string]()
      for dn, dd in dataInfos:
        let en = elimNameFor(dn)
        if globals.hasKey(en):
          var nBinders = 0
          var ety = globals[en].ty
          while ety != nil and ety.kind == tPi:
            inc nBinders
            ety = ety.scope.bdy
          let (idxTele, _) = flattenPiPre(dd.indexTy)
          if nBinders != dd.params.len + 1 + dd.ctors.len + idxTele.len + 1:
            mutualFamilies.incl(dn)
      if dataName in mutualFamilies and not allowMutualFamily:
        raise elabErr(loc, "'def' clauses over '" & dataName &
          "': clause-style definitions over mutual-group families " &
          "need every member's clauses jointly (define one clause " &
          "def per member in a 'mutual' block, or use the '" &
          elimName & "' eliminator directly)")
      # 2. Count explicit Pis in the type to validate clause arity.
      var nExplicit = 0
      var cur = cd.ty
      while cur.kind == pkPi:
        if not cur.impl: inc nExplicit
        cur = cur.c2
      # 3. Build the top-level clause matrix: coverage + overlap over the
      #    first-pattern column. Issue #78: the first pattern may be a
      #    constructor pattern (possibly nested), a variable, or a wildcard
      #    `_`. A variable/wildcard covers every constructor not already
      #    covered; a clause covering nothing new is redundant.
      for cl in cd.clauses:
        if cl.pats.len != nExplicit:
          raise elabErr(cl.cloc, "clause has " & $cl.pats.len & " patterns but " &
            "the type has " & $nExplicit & " explicit arguments")
      var topRows: seq[MatrixRow] = @[]
      for si, cl in cd.clauses:
        var rhs = copyPre(cl.rhs)
        if scrPrefix0 > 0:
          # A prefix variable pattern under a different name aliases
          # the prefix binder; rewrite it (two-phase, so swapped
          # prefix names cannot capture each other).
          var freshP = 0
          var renames: seq[(int, string)] = @[]
          for p in 0 ..< scrPrefix0:
            let pat = cl.pats[p]
            if pat.kind == pkVar and pat.name != prefixNames[p]:
              var tmp = pat.name & "'prefix" & $p
              while tmp in allNamesPre(rhs):
                tmp = tmp & "'"
              renames.add((p, tmp))
              rhs = substPre(rhs, pat.name, mkVar(tmp, cl.cloc), freshP)
          for (p, tmp) in renames:
            rhs = substPre(rhs, tmp, mkVar(prefixNames[p], cl.cloc),
                           freshP)
        topRows.add(MatrixRow(
          pats: copyPres(cl.pats[scrPrefix0 .. ^1]),
          rhs: rhs, cloc: cl.cloc, src: si, catchVar: ""))
      let perCtorTop = checkMatrixCoverage(topRows, dataDecl, dataInfos, ctorToData,
                                      "", loc)
      # 4. Build the eliminator application as a PreTerm, then elaborate as a def.
      #    Supports indexed families: the scrutinee's type may be
      #    `D params idxs...` with variable indices.
      #    Motive C := lam (i0:Idx0)... . lam (_:D params i0..). Pi (rest...). Ret[i:=idx]
      #    Def:  proc name ... =
      #            elimD params C m_0 ... m_(k-1) idxs... x_s rest...
      #    The motive's trailing Pi and the methods' rest lambdas are all
      #    explicit (the elaborator rejects explicit application to an implicit
      #    Pi); the user-facing proc type keeps the declared implicit flags.
      var tele: seq[tuple[name: string, ty: PreTerm, impl: bool]] = @[]
      var tcur = cd.ty
      while tcur.kind == pkPi:
        tele.add((tcur.name, tcur.c1, tcur.impl))
        tcur = tcur.c2
      let retTy = tcur
      # Issue #80: telescope binder names for the impossible-clause check's
      # shadowing guard (a binder named like a constructor is not one).
      var teleNames = initHashSet[string]()
      for b in tele:
        if b.name.len > 0: teleNames.incl(b.name)
      # Binder hygiene: the compiler generates references to telescope binders
      # (scrutinee, rest args) by name, so duplicate names would misresolve.
      # "_" binders (from `->`) are unreferenceable — `_` is a discard —
      # so freshening them is semantics-preserving and needs no substitution.
      # Any other duplicate is rejected with a clear error.
      var seenTele = initHashSet[string]()
      var freshTele = 0
      for i in 0 ..< tele.len:
        let bn = tele[i].name
        if bn.len == 0 or bn == "_":
          if bn in seenTele:
            var nn = "_'c" & $freshTele
            inc freshTele
            while nn in seenTele:
              nn = "_'c" & $freshTele
              inc freshTele
            tele[i].name = nn
          seenTele.incl(tele[i].name)
        else:
          if bn in seenTele:
            raise elabErr(loc, "'def' clauses: duplicate binder name '" & bn &
              "' in the type; rename one of them")
          seenTele.incl(bn)
      # Scrutinee position: first explicit argument, or the data
      # argument after an explicit index/parameter prefix (#581).
      let sPos = selSPos
      if sPos < 0:
        raise elabErr(loc, "'def' clauses need at least one explicit argument " &
          "(the scrutinee)")
      # Issue #78: per-clause pattern validation. Patterns (scrutinee and
      # rest columns, at any nesting depth) must be constructor patterns,
      # variables, or wildcards; pattern variables must be unique per clause
      # and must not shadow telescope binders (the method body rebinds rest
      # implicits by their tele names, so a colliding pattern variable would
      # be misread).
      var allPatVars = initHashSet[string]()
      for cl in cd.clauses:
        var pvars: seq[string] = @[]
        collectPatVarSeq(cl.pats[scrPrefix0], ctorToData, pvars)
        var pi = scrPrefix0 + 1
        # Issue #32 (kept through the #165 rewrite): a rest-column variable
        # pattern may reuse the name of the telescope binder it binds (an
        # identity pattern, e.g. what the LSP case-split generates); it must
        # not shadow any *other* telescope binder. A prefix column
        # (#581) may likewise reuse its binder's name.
        var identRest = initHashSet[string]()
        for p in 0 ..< scrPrefix0:
          collectPatVarSeq(cl.pats[p], ctorToData, pvars)
          if cl.pats[p].kind == pkVar and
              cl.pats[p].name == prefixNames[p]:
            identRest.incl(cl.pats[p].name)
        for ti in sPos + 1 .. tele.high:
          if not tele[ti].impl:
            let rp = cl.pats[pi]
            let (rpIsCtor, _, _) = patKindOf(rp, ctorToData)
            if not rpIsCtor and rp.kind != pkVar and rp.kind != pkDiscard:
              raise elabErr(cl.cloc, "'def' clauses: pattern must be a " &
                "constructor pattern, a variable, or a wildcard `_`")
            collectPatVarSeq(rp, ctorToData, pvars)
            if rp.kind == pkVar and rp.name == tele[ti].name:
              identRest.incl(rp.name)
            inc pi
        var seen = initHashSet[string]()
        for v in pvars:
          if v in seen:
            raise elabErr(cl.cloc, "duplicate pattern variable '" & v & "'")
          seen.incl(v)
          allPatVars.incl(v)
        for v in pvars:
          if v in teleNames and v != tele[sPos].name and v notin identRest:
            raise elabErr(cl.cloc, "pattern variable '" & v &
              "' shadows argument '" & v & "'; rename the pattern variable")
      # Scrutinee domain analysis: `D params... idxs...`
      let domS = tele[sPos].ty
      let domSpine = flattenAppSpine(domS)
      if domSpine.len == 0 or domSpine[0].kind != pkVar or
         domSpine[0].name != dataName:
        raise elabErr(loc, "scrutinee type must be '" & dataName &
          "' applied to parameters and indices")
      let (indexTele, _) = flattenPiPre(dataDecl.indexTy)
      let nParams = dataDecl.params.len
      if domSpine.len - 1 != nParams + indexTele.len:
        raise elabErr(loc, "scrutinee type must apply '" & dataName & "' to " &
          $nParams & " parameter(s) and " & $indexTele.len & " index/indices")
      var paramTerms: seq[PreTerm] = @[]
      for i in 1 .. nParams:
        paramTerms.add(domSpine[i])
      var scrIdxTerms: seq[PreTerm] = @[]
      var scrIdxVars: seq[string] = @[]
      for i in 1 + nParams ..< domSpine.len:
        let t = domSpine[i]
        if t.kind != pkVar:
          raise elabErr(loc, "'def' clauses: scrutinee index must be a " &
            "variable (found '" & $t & "')")
        if t.name in scrIdxVars:
          raise elabErr(loc, "'def' clauses: duplicate scrutinee index " &
            "variable '" & t.name & "'")
        scrIdxTerms.add(t)
        scrIdxVars.add(t.name)
      # Parameter substitution: data-decl param names := actual param terms
      # (from the scrutinee's type; identity in the common case where the
      # def type binds the same names).
      var paramSubst: seq[(string, PreTerm)] = @[]
      for i, p in dataDecl.params:
        paramSubst.add((p.name, paramTerms[i]))
      var fresh = 0
      # Fresh motive index binder names, avoiding every name in sight.
      var usedNames = allNamesPre(cd.ty)
      for cl0 in cd.clauses:
        for p in cl0.pats: usedNames = usedNames + allNamesPre(p)
        usedNames = usedNames + allNamesPre(cl0.rhs)
      for ctor0 in dataDecl.ctors:
        for t in ctor0.tele: usedNames = usedNames + allNamesPre(t.ty)
        usedNames = usedNames + allNamesPre(ctor0.retTy)
      var motiveIdxNames: seq[string] = @[]
      for i in 0 ..< indexTele.len:
        var nm = "midx" & $i
        while nm in usedNames:
          nm = "midx" & $i & "_" & $fresh
          inc fresh
        usedNames.incl(nm)
        motiveIdxNames.add(nm)
      # Build motive C := lam (i0:Idx0)... . lam (_:D params i0..). cBody
      # where cBody = Pi (rest...). Ret with scrutinee index vars := i0...
      var midxSubst: seq[(string, PreTerm)] = @[]
      for j, v in scrIdxVars:
        midxSubst.add((v, mkVar(motiveIdxNames[j], loc)))
      var cBody = substPreN(retTy, midxSubst, fresh)
      let cBodyRet = copyPre(cBody)  # cBody with the `Pi rest` prefix stripped
      for ti in countdown(tele.high, sPos + 1):
        let bn = if tele[ti].name.len > 0: tele[ti].name else: "x" & $ti
        cBody = mkPi(bn, substPreN(tele[ti].ty, midxSubst, fresh), cBody, loc)
      var scrTyMotive = mkVar(dataName, loc)
      for pt in paramTerms: scrTyMotive = mkApp(scrTyMotive, pt, loc)
      for mn in motiveIdxNames: scrTyMotive = mkApp(scrTyMotive, mkVar(mn, loc), loc)
      var motive = mkLam("_motive", scrTyMotive, cBody, loc)
      # Issue #112: later index domains may mention earlier index binders
      # (dependent index telescopes); the motive binds midx0, midx1, ...,
      # so substitute old->new across the telescope in dependency order
      # (a no-op for non-dependent telescopes).
      var idxSubst: seq[(string, PreTerm)] = @[]
      var indexTysSub: seq[PreTerm] = @[]
      for j in 0 ..< indexTele.len:
        indexTysSub.add(substPreN(substPreN(indexTele[j].ty, paramSubst, fresh),
                                  idxSubst, fresh))
        idxSubst.add((indexTele[j].name, mkVar(motiveIdxNames[j], loc)))
      for j in countdown(motiveIdxNames.high, 0):
        motive = mkLam(motiveIdxNames[j], indexTysSub[j], motive, loc)
      var scrPrefix = 0
      for tj in 0 ..< sPos:
        if not tele[tj].impl: inc scrPrefix
      result = ClausePrep(cd: cd, loc: loc, dataName: dataName,
        dataDecl: dataDecl, ctorToData: ctorToData,
        mutualFamilies: mutualFamilies, perCtorTop: perCtorTop,
        tele: tele, teleNames: teleNames, sPos: sPos,
        scrPrefix: scrPrefix, retTy: retTy, paramTerms: paramTerms,
        scrIdxTerms: scrIdxTerms, scrIdxVars: scrIdxVars,
        paramSubst: paramSubst, motive: motive,
        motiveIdxNames: motiveIdxNames, cBody: cBody,
        cBodyRet: cBodyRet, usedNames: usedNames,
        allPatVars: allPatVars, fresh: fresh, domS: domS)

proc clauseCtxFor(prep: ClausePrep,
                  dataInfos: Table[string, SurfDecl],
                  usedNames: HashSet[string],
                  allPatVars: HashSet[string],
                  jointGroup: seq[SurfDecl] = @[],
                  jointDefs: Table[string, tuple[defName: string,
                    motiveIdxNames: seq[string], cBody: PreTerm,
                    scrPrefix: int]] =
                    initTable[string, tuple[defName: string,
                      motiveIdxNames: seq[string], cBody: PreTerm,
                      scrPrefix: int]]()): ClauseCtx =
  ClauseCtx(cdName: prep.cd.name, loc: prep.loc, dataInfos: dataInfos,
    ctorToData: prep.ctorToData, tele: prep.tele,
    teleNames: prep.teleNames, sPos: prep.sPos,
    paramSubst: prep.paramSubst, motiveIdxNames: prep.motiveIdxNames,
    cBody: prep.cBody, cBodyRet: prep.cBodyRet,
    scrIdxVars: prep.scrIdxVars, usedNames: usedNames,
    allPatVars: allPatVars, fresh: prep.fresh, ihFresh: 0,
    recPairs: @[], mutualFamilies: prep.mutualFamilies,
    jointGroup: jointGroup, jointDefs: jointDefs)

proc compileClauseMethods(prep: ClausePrep, ctx: ClauseCtx,
                          termNames: seq[string]): seq[PreTerm] =
  ## Methods for prep's family constructors via the clause-matrix
  ## compiler (issue #78). Structural recursive calls rewrite to
  ## IH applications; any surviving reference to a name in
  ## `termNames` (the def itself, or every joint def) is a
  ## non-structural recursive call and rejects (issue #36).
  let scrutBinder = if prep.tele[prep.sPos].name.len > 0:
                      prep.tele[prep.sPos].name
                    else: "x" & $prep.sPos
  let topCol = MatrixCol(term: mkVar(scrutBinder, prep.loc),
                         dataName: prep.dataName, isData: true,
                         explicitPos: prep.scrPrefix,
                         params: prep.paramTerms,
                         idxTerms: prep.scrIdxTerms, argTy: prep.domS)
  for ci, ctor in prep.dataDecl.ctors:
    ctx.recPairs = @[]
    var body = compileBranch(ctx, prep.dataDecl, ci, @[topCol],
                             prep.perCtorTop[ci], TailCtx(), false, "")
    for rp in ctx.recPairs:
      body = replaceRecCalls(body, rp.fname, rp.rv, rp.ihn, rp.nested,
                             rp.hoArity, rp.proj, rp.prefix)
    let fc = if prep.perCtorTop[ci].len > 0:
               prep.perCtorTop[ci][0].cloc else: prep.loc
    for tn in termNames:
      checkClauseTermination(body, tn, fc)
    result.add(body)

proc finishClauseSurfDef(prep: ClausePrep, app0: PreTerm): SurfDef =
  ## Append the scrutinee and rest arguments to an eliminator
  ## application and wrap it as the def's SurfDef.
  var app = app0
  var procTele: seq[tuple[name: string, ty: PreTerm, impl: bool,
                          erased: bool, qty: Qty]] = @[]
  var restVars: seq[string] = @[]
  for i, b in prep.tele:
    let bn = if b.name.len > 0: b.name else: "x" & $i
    procTele.add((bn, b.ty, b.impl, false,
                  Qty(isVar: false, q: qOmega)))
    if i > prep.sPos:
      restVars.add(bn)
  app = mkApp(app, mkVar(procTele[prep.sPos].name, prep.loc), prep.loc)
  for rv in restVars:
    app = mkApp(app, mkVar(rv, prep.loc), prep.loc)
  SurfDef(name: prep.cd.name, tele: procTele, retTy: prep.retTy,
          body: app, loc: prep.loc)

proc compileClausesToSurfDef(cd: ClausesDef, globals: var Globals,
                             supply: var Supply, ms: var MetaStore,
                             dataInfos: var Table[string, SurfDecl]): SurfDef =
  ## Issue #42: the clause-matrix compilation half of elabClausesDecl:
  ## compile `def name : Ty` + `|` clauses to the eliminator-application
  ## SurfDef, without elaborating or registering it. The caller elaborates
  ## the SurfDef (single: elabDefDecl; mutual: elabMutualDecl's knot-tying
  ## finalization).
  let prep = prepClauseDef(cd, globals, ms, dataInfos, false)
  let ctx = clauseCtxFor(prep, dataInfos, prep.usedNames,
                         prep.allPatVars)
  let methods = compileClauseMethods(prep, ctx, @[cd.name])
  # elimD params... C m_0 ... m_(k-1) idxs... x_s rest...
  var app = mkVar(elimNameFor(prep.dataName), prep.loc)
  for i, p in prep.dataDecl.params:
    if not p.impl:
      app = mkApp(app, prep.paramTerms[i], prep.loc)
    # implicit params: the elaborator inserts metas, solved by
    # unification against the motive/method types below
  app = mkApp(app, prep.motive, prep.loc)
  for m in methods: app = mkApp(app, m, prep.loc)
  for it in prep.scrIdxTerms: app = mkApp(app, it, prep.loc)
  finishClauseSurfDef(prep, app)

proc eqPreTerm(a, b: PreTerm): bool =
  ## Structural PreTerm equality (locations ignored), for checking
  ## that joint clause defs instantiate the group parameters
  ## identically.
  if a.isNil or b.isNil: return a.isNil and b.isNil
  a.kind == b.kind and a.name == b.name and a.impl == b.impl and
    a.intVal == b.intVal and eqPreTerm(a.c1, b.c1) and
    eqPreTerm(a.c2, b.c2) and eqPreTerm(a.c3, b.c3)

proc compileJointMutualClauseDefs(cds: seq[ClausesDef],
    groupNames: seq[string], globals: var Globals,
    ms: var MetaStore,
    dataInfos: var Table[string, SurfDecl]): Table[string, SurfDef] =
  ## Joint mutual clause compilation (#581 Gate 3 remainder):
  ## `cds` holds exactly one clause def per member of the mutual
  ## data group `groupNames` (declaration order). Each member's
  ## motive is its def's clause motive; methods for every
  ## member's constructors compile against all members' motives,
  ## so cross-family recursive calls (direct, higher-order
  ## application, Sigma projection, container package) rewrite to
  ## the target member's induction hypothesis. Each def's body is
  ## its family eliminator applied to the shared motives (in
  ## mutualMotiveOrder) and methods.
  result = initTable[string, SurfDef]()
  var groupDecls: seq[SurfDecl] = @[]
  for gn in groupNames: groupDecls.add(dataInfos[gn])
  var prepByFamily = initTable[string, ClausePrep]()
  for cd in cds:
    let prep = prepClauseDef(cd, globals, ms, dataInfos, true)
    prepByFamily[prep.dataName] = prep
  # The shared motives/methods mention the group parameter
  # instantiation, so every joint def must instantiate the
  # shared parameters identically (same terms, same binder
  # names); anything else fails closed by name rather than
  # miscompiling under a sibling's instantiation.
  let canonPrep = prepByFamily[groupNames[0]]
  for gn in groupNames:
    let prep = prepByFamily[gn]
    var identical = prep.paramTerms.len == canonPrep.paramTerms.len
    if identical:
      for i in 0 ..< prep.paramTerms.len:
        if not eqPreTerm(canonPrep.paramTerms[i], prep.paramTerms[i]):
          identical = false
    if not identical:
      raise elabErr(prep.loc, "'def' clauses over '" & gn &
        "': joint clause defs must instantiate the group " &
        "parameters identically (same parameter terms and binder " &
        "names in every member's def)")
  # Name hygiene across the joint compilation: a method body may
  # mention sibling defs' telescope names through their motive
  # bodies, so every ctx starts from the union of all names.
  var usedNames = initHashSet[string]()
  var allPatVars = initHashSet[string]()
  for gn in groupNames:
    usedNames = usedNames + prepByFamily[gn].usedNames
    allPatVars = allPatVars + prepByFamily[gn].allPatVars
  var jointDefs = initTable[string, tuple[defName: string,
    motiveIdxNames: seq[string], cBody: PreTerm, scrPrefix: int]]()
  var termNames: seq[string] = @[]
  for gn in groupNames:
    let prep = prepByFamily[gn]
    jointDefs[gn] = (defName: prep.cd.name,
                     motiveIdxNames: prep.motiveIdxNames,
                     cBody: prep.cBody, scrPrefix: prep.scrPrefix)
    termNames.add(prep.cd.name)
  # Methods in declaration constructor order across the group,
  # matching the group eliminator's method telescope.
  var methods: seq[PreTerm] = @[]
  for gn in groupNames:
    let prep = prepByFamily[gn]
    let ctx = clauseCtxFor(prep, dataInfos, usedNames, allPatVars,
                           groupDecls, jointDefs)
    methods.add(compileClauseMethods(prep, ctx, termNames))
  let motiveOrder = mutualMotiveOrder(groupDecls)
  for gn in groupNames:
    let prep = prepByFamily[gn]
    var app = mkVar(elimNameFor(gn), prep.loc)
    for i, p in groupDecls[0].params:
      if not p.impl:
        app = mkApp(app, prep.paramTerms[i], prep.loc)
    for oi in motiveOrder:
      app = mkApp(app,
        copyPre(prepByFamily[groupNames[oi]].motive), prep.loc)
    for m in methods:
      app = mkApp(app, copyPre(m), prep.loc)
    for it in prep.scrIdxTerms: app = mkApp(app, it, prep.loc)
    result[prep.cd.name] = finishClauseSurfDef(prep, app)

proc elabClausesDecl(cd: ClausesDef, globals: var Globals, supply: var Supply,
                     ms: var MetaStore,
                     dataInfos: var Table[string, SurfDecl]): ElabDef =
  ## Single (non-mutual) clause def: compile then elaborate as a plain def.
  let sdef = compileClausesToSurfDef(cd, globals, supply, ms, dataInfos)
  elabDefDecl(sdef, globals, supply, ms)

# --- Issue #42: mutual blocks -------------------------------------------

proc explicitFormalNames(ty: PreTerm): seq[string] =
  ## Explicit formal names of a clause-def type (index 0 = scrutinee).
  var cur = ty
  while cur.kind == pkPi:
    if not cur.impl:
      result.add(cur.name)
    cur = cur.c2

proc strictSubtermVars(pat: PreTerm,
                       ctorToData: Table[string, string]): seq[string] =
  ## Variables bound *strictly inside* a constructor pattern (not the head,
  ## not a bare-variable pattern itself).
  let (isCtor, _, args) = patKindOf(pat, ctorToData)
  if isCtor:
    for a in args:
      var vs: seq[string] = @[]
      collectPatVarSeq(a, ctorToData, vs)
      result.add(vs)

proc sctArcsForCall(args: seq[PreTerm], nTgt: int,
                    ltVars, leVars: seq[seq[string]]): seq[SctArc] =
  ## Size-change arcs for one call: arg i against the caller's formals.
  ## Strict when the argument is a strict subterm of the formal's pattern;
  ## non-strict when it is the formal itself (or a bare-variable alias).
  for i, a in args:
    if i >= nTgt: break  # over-applied: extra args are not formals
    if a.kind != pkVar: continue
    for j in 0 ..< ltVars.len:
      if a.name in ltVars[j]:
        result.add((src: j, strict: true, tgt: i))
      elif a.name in leVars[j]:
        result.add((src: j, strict: false, tgt: i))

proc collectSctCalls(rhs: PreTerm, caller: string, group: HashSet[string],
                     ltVars, leVars: seq[seq[string]],
                     nTgtOf: Table[string, int],
                     bound: seq[string],
                     calls: var seq[SctCall]) =
  ## Walk a clause RHS, recording one SctCall per application headed by a
  ## group member. `bound` tracks shadowing binders (a shadowed head is not
  ## a global call — recording it would add spurious arcs).
  case rhs.kind
  of pkApp:
    var spine: seq[PreTerm] = @[]
    var h = rhs
    while h.kind == pkApp:
      spine.add(h.c2)
      h = h.c1
    if h.kind == pkVar and h.name in group and h.name notin bound:
      var args: seq[PreTerm] = @[]
      for i in countdown(spine.high, 0): args.add(spine[i])
      calls.add(SctCall(caller: caller, callee: h.name,
                      nSrc: ltVars.len, nTgt: nTgtOf[h.name],
                      arcs: sctArcsForCall(args, nTgtOf[h.name], ltVars, leVars),
                      loc: rhs.loc))
    collectSctCalls(h, caller, group, ltVars, leVars, nTgtOf, bound, calls)
    for s in spine:
      collectSctCalls(s, caller, group, ltVars, leVars, nTgtOf, bound, calls)
  of pkLam, pkPi:
    if rhs.c1 != nil:
      collectSctCalls(rhs.c1, caller, group, ltVars, leVars, nTgtOf, bound, calls)
    collectSctCalls(rhs.c2, caller, group, ltVars, leVars, nTgtOf,
                    bound & @[rhs.name], calls)
  of pkSigma, pkPair, pkLet, pkAnn:
    if rhs.c1 != nil:
      collectSctCalls(rhs.c1, caller, group, ltVars, leVars, nTgtOf, bound, calls)
    if rhs.c2 != nil:
      let bound2 = if rhs.kind == pkLet: bound & @[rhs.name] else: bound
      collectSctCalls(rhs.c2, caller, group, ltVars, leVars, nTgtOf, bound2, calls)
    if rhs.c3 != nil:
      collectSctCalls(rhs.c3, caller, group, ltVars, leVars, nTgtOf, bound, calls)
  of pkFst, pkSnd, pkProj:
    collectSctCalls(rhs.c1, caller, group, ltVars, leVars, nTgtOf, bound, calls)
  else:
    discard

proc elabMutualDecl(cds: seq[ClausesDef], blocLoc: Loc, globals: var Globals,
                    supply: var Supply, ms: var MetaStore,
                    dataInfos: var Table[string, SurfDecl]): seq[ElabDef] =
  ## Issue #42: elaborate a `mutual` block of clause-style defs.
  ##
  ## 1. Compile each def's clauses to a SurfDef (pure PreTerm work; also
  ##    validates arity/coverage per def).
  ## 2. Size-change termination check over the group's call sites (fail
  ##    fast: no elaboration is wasted on a non-terminating group).
  ## 3. Forward-declare every name as an opaque R node (postulate-like).
  ## 4. Elaborate each body with all siblings in scope, kernel-check it,
  ##    then *tie the knot*: flip the forward R node into a real definition
  ##    (refIsDefn=true, refVal filled). Sound: bodies were checked with
  ##    siblings opaque (conservative — opacity only removes reductions),
  ##    and clause-def bodies are lambda nests, so filling needs no
  ##    unfolding of siblings.
  ##
  ## Limitation (MVP): a def's *type* may only reference earlier siblings
  ## or globals (forward declarations are sequential); bodies may reference
  ## any sibling.
  for cd in cds:
    if cd.name in globals:
      raise elabErr(cd.loc, "duplicate definition '" & cd.name & "'")
  # 1. compile clauses. Joint mutual clause compilation (#581):
  # defs whose scrutinee family belongs to a mutual data group
  # compile jointly through the group eliminator, which needs
  # exactly one def per member; other defs compile singly.
  var jointByDef = initTable[string, SurfDef]()
  var jointDefNames = initHashSet[string]()
  block:
    var cdsByGroup = initTable[string, seq[ClausesDef]]()
    var groupOrder: seq[seq[string]] = @[]
    for cd in cds:
      let dn = clauseScrutinee(cd, dataInfos).dataName
      if dn.len > 0 and ms.mutualGroups.hasKey(dn):
        let members = ms.mutualGroups[dn]
        let key = members.join("\x00")
        if not cdsByGroup.hasKey(key):
          cdsByGroup[key] = @[]
          groupOrder.add(members)
        cdsByGroup[key].add(cd)
    for members in groupOrder:
      let groupCds = cdsByGroup[members.join("\x00")]
      var covered = initHashSet[string]()
      for cd in groupCds:
        let dn = clauseScrutinee(cd, dataInfos).dataName
        if dn in covered:
          raise elabErr(cd.loc, "'def' clauses over '" & dn &
            "': joint clause compilation takes exactly one def " &
            "per mutual-group member; '" & dn & "' already has one")
        covered.incl(dn)
      for member in members:
        if member notin covered:
          raise elabErr(blocLoc, "joint clause compilation over " &
            "the mutual group (" & members.join(", ") & ") needs " &
            "one clause def per member; no def over '" & member &
            "' in this 'mutual' block")
      for name, sdef in compileJointMutualClauseDefs(groupCds, members,
          globals, ms, dataInfos):
        jointByDef[name] = sdef
        jointDefNames.incl(name)
  var sdefs: seq[SurfDef] = @[]
  for cd in cds:
    if jointByDef.hasKey(cd.name):
      sdefs.add(jointByDef[cd.name])
    else:
      sdefs.add(compileClausesToSurfDef(cd, globals, supply, ms,
                                        dataInfos))
  # 2. size-change termination check
  var ctorToData = initTable[string, string]()
  for dn, dd in dataInfos:
    for ctor in dd.ctors: ctorToData[ctor.name] = dn
  var group = initHashSet[string]()
  var nTgtOf = initTable[string, int]()
  var formalNamesOf = initTable[string, seq[string]]()
  for cd in cds:
    group.incl(cd.name)
    let fnames = explicitFormalNames(cd.ty)
    formalNamesOf[cd.name] = fnames
    nTgtOf[cd.name] = fnames.len
  var sctCalls: seq[SctCall] = @[]
  for cd in cds:
    let fnames = formalNamesOf[cd.name]
    for cl in cd.clauses:
      var ltVars, leVars: seq[seq[string]] = @[]
      for j in 0 ..< fnames.len:
        ltVars.add(strictSubtermVars(cl.pats[j], ctorToData))
        var le: seq[string] = @[]
        if fnames[j].len > 0: le.add(fnames[j])
        if cl.pats[j].kind == pkVar and cl.pats[j].name notin le:
          # bare-variable pattern aliases the formal
          le.add(cl.pats[j].name)
        leVars.add(le)
      collectSctCalls(cl.rhs, cd.name, group, ltVars, leVars, nTgtOf, @[],
                      sctCalls)
  # Calls between jointly compiled defs (#581) are exempt from
  # size-change checking: they rewrite to induction hypotheses
  # (or reject as non-structural), so termination is by
  # construction -- and higher-order/container recursive calls
  # (`g (k zero)`, `g (snd s)`) carry no size-change arc.
  sctCalls = sctCalls.filterIt(
    not (it.caller in jointDefNames and it.callee in jointDefNames))
  try:
    checkSct(sctCalls)
  except SctError as e:
    raise elabErr(e.loc, e.msg)
  # 3. forward declarations (opaque R nodes)
  for sdef in sdefs:
    elabPostulateDecl(sdef.name, sdef.desugarTy(), sdef.loc,
                      globals, supply, ms, false)
  # 4. elaborate bodies; tie the knot
  for sdef in sdefs:
    let extBefore = ms.extDischarges  # Experiment 41: see elabDefDecl
    resetQVars(ms)  # Issue #66: fresh quantity-variable scope per declaration
    let g = globals[sdef.name]
    let tyT = g.ty
    let tyV = g.tm.refTyp
    let ab = g.peg
    let tyPre = sdef.desugarTy()
    let tmPre = sdef.desugarTm()
    # Issue #66: quantity-first order when the type mentions qty vars.
    # The forward type was elaborated type-first; here we mirror
    # elabDefDecl exactly (infer body, re-elaborate type, convert) and
    # update the forward entry — inference quality for qty-var types in
    # mutual blocks is best-effort (documented limitation).
    let qtyFirst = pretermHasQtyVar(tyPre)
    var tmT0: Term
    var tmTy0: Term
    var tyT2 = tyT
    var tyV2 = tyV
    if qtyFirst:
      let inferred = inferTm(tmPre, @[], globals, ms, supply, ab)
      tmT0 = inferred.tm
      tmTy0 = zonk(ms, inferred.ty)
      let (tyTm0, tyTy) = inferTm(tyPre, @[], globals, ms, supply, ab)
      unifyElab(ms, tyTy, tmC(cStar), sdef.loc)
      tyT2 = zonk(ms, tyTm0)
      let ru = findUnsolved(ms, tyT2)
      if ru.found and not ms.allowHoles:
        raise elabErr(ru.loc, "unsolved metavariable ?m" & $ru.id &
          " in the type of '" & sdef.name & "'" & unsolvedMetaHint())
      tyV2 =
        if ru.found: vStar()
        else:
          try: check(supply, vStar(), tyT2)
          except ValueError as e:
            raise elabErr(sdef.loc, "ill-formed type of '" & sdef.name &
              "': " & sanitizeKernelMsg(e.msg))
      discard convElab(ms, supply, tmTy0, tyT2, sdef.loc, @[], globals,
                       tmC(cStar), tyPre.loc)
    else:
      tmT0 = checkTm(tmPre, @[], globals, ms, supply, tyT, ab, tyPre.loc)
    let tmT = zonk(ms, tmT0)
    let ru2 = findUnsolved(ms, tmT)
    if ru2.found and not ms.allowHoles:
      raise elabErr(ru2.loc, "unsolved metavariable ?m" & $ru2.id &
        " in the definition of '" & sdef.name & "'" & unsolvedMetaHint())
    if ms.allowHoles and ru2.found:
      # Issue #58: keep the opaque forward declaration; skip the fill.
      result.add(ElabDef(name: sdef.name, tyTm: tyT2, tmTm: tmT, loc: sdef.loc))
      continue
    let tmV =
      if ms.extDischarges != extBefore:
        eval(tmT, @[])
      else:
        try: check(supply, tyV2, tmT)
        except ValueError as e:
          raise elabErr(sdef.loc, "definition '" & sdef.name &
            "' does not check against its declared type: " &
            sanitizeKernelMsg(e.msg))
    # Tie the knot: the forward R node becomes a real definition. All
    # previously elaborated references (same refId) see the filled value.
    let rNode = globals[sdef.name].tm
    rNode.refTyp = tyV2
    rNode.refIsDefn = true
    rNode.refVal = tmV
    globals[sdef.name] = GEntry(tm: rNode, ty: tyT2, peg: ab)
    result.add(ElabDef(name: sdef.name, tyTm: tyT2, tmTm: tmT, loc: sdef.loc))

proc elabInterfaceDecl(name: string, loc: Loc,
                       globals: var Globals, supply: var Supply,
                       ms: var MetaStore) =
  ## Issue #177: `interface Name` — registers an ability interface marker.
  ## Interfaces are not terms; resolveVar rejects them as such.
  if name in globals:
    raise elabErr(loc, "duplicate declaration '" & name & "'")
  globals[name] = GEntry(isIface: true)
  # No refId: interfaces never appear in terms, so refNames skips them.

proc elabCommandDecl(name: string, ty: PreTerm, iface: string, loc: Loc,
                     globals: var Globals, supply: var Supply,
                     ms: var MetaStore) =
  ## Issue #177: `command c : A -> B in I` — declares a command of
  ## interface I. The command is a global operator; the Command rule
  ## (in resolveVar) checks `I` against the ambient at each use and pegs
  ## the operator type at the ambient.
  resetQVars(ms)
  if name in globals:
    raise elabErr(loc, "duplicate declaration '" & name & "'")
  if iface notin globals or not globals[iface].isIface:
    raise elabErr(loc, "unknown interface '" & iface & "'")
  let ab: Ability = nil  # the command's *type* elaborates purely
  let (tyTm0, tyTy) = inferTm(ty, @[], globals, ms, supply, ab)
  ensureIsUniverse(ms, supply, tyTy, loc, "the type of command '" & name & "'")
  let tyT = zonk(ms, tyTm0)
  flushDeferredElab(ms, loc)  # Issue #56: report stuck pre-unification goals
  let ru = findUnsolved(ms, tyT)
  if ru.found and not ms.allowHoles:
    raise elabErr(ru.loc, "unsolved metavariable ?m" & $ru.id &
      " in the type of command '" & name & "'" & unsolvedMetaHint())
  if headTy(ms, tyT).kind != tPi:
    raise elabErr(loc, "command '" & name & "' must have a function type")
  let tyV =
    # Issue #84: the command's type is elaborator output, so the
    # well-formedness audit uses the subsumption relation.
    try: check(supply, vStar(), tyT, qtySubsumption = true)
    except ValueError as e:
      raise elabErr(loc, "ill-formed type of command '" & name & "': " & sanitizeKernelMsg(e.msg))
  let tm = newPostulateRef(supply, tyV)
  globals[name] = GEntry(tm: tm, ty: tyT, cmdIface: iface)
  ms.refNames[tm.refId] = name

proc elabDecl(d: SurfDecl, globals: var Globals, supply: var Supply,
              ms: var MetaStore,
              dataInfos: var Table[string, SurfDecl]): seq[ElabDef] =
  ## Elaborate one top-level declaration (Experiment 5: data desugars
  ## to postulate/elim/red and goes through the same path).
  ## Returns the defs it produced (only dkDef yields one directly).
  case d.kind
  of dkDef:
    result.add(elabDefDecl(d.def, globals, supply, ms))
    # Indirect occurrences (#581): remember universe-returning
    # definitions as type aliases for later data declarations.
    if d.def.retTy.kind in {pkUniv, pkUnivN}:
      ms.typeAliases[d.def.name] = d.def
  of dkPostulate:
    elabPostulateDecl(d.name, d.ty, d.dloc, globals, supply, ms, false)
  of dkElim:
    elabPostulateDecl(d.name, d.ty, d.dloc, globals, supply, ms, true)
  of dkRed:
    elabRedDecl(d.lhs, d.rhs, d.rloc, globals, supply, ms)
    when ElabProfile and ProfileArithEvidenceCacheCandidates:
      # Red declarations extend an eliminator's reduction behavior in place;
      # only compare candidate keys within the same reduction environment.
      ms.arithEvidenceGoalKeys.clear()
      ms.arithEvidencePairKeys.clear()
      ms.arithEvidenceNormalizedKeys.clear()
  of dkData:
    elabDataDecl(d, globals, supply, ms, dataInfos)
  of dkRecord:
    result = elabRecordDecl(d, globals, supply, ms)
  of dkClauses:
    result.add(elabClausesDecl(d.clausesDef, globals, supply, ms, dataInfos))
  of dkMutual:
    for ed in elabMutualDecl(d.mutualDefs, d.mutualLoc, globals, supply, ms,
                             dataInfos):
      result.add(ed)
  of dkMutualData:
    elabMutualDataDecl(d.mutualDataDecls, d.mutualDataLoc, globals, supply,
      ms, dataInfos)
  of dkInterface:
    elabInterfaceDecl(d.ifname, d.ifloc, globals, supply, ms)
  of dkCommand:
    elabCommandDecl(d.cname, d.cty, d.ciface, d.cloc, globals, supply, ms)
  of dkImport:
    # Issue #49: `import` needs a file context (base directory for path
    # resolution); the ModuleDriver below handles it. A bare elabCheck
    # over a source string has no directory to resolve against.
    raise elabErr(d.iloc, "import \"" & d.ipath &
      "\" requires a file context; use elabCheckFile")

proc elabCheckStateG*(src: string, handlers: seq[ConvHandler] = @[]):
    tuple[defs: seq[ElabDef], globals: Globals, ms: MetaStore] =
  profilePhase(epOther):
      ## Issue #62: like elabCheckState, but also returns the elaborator's
      ## global table (name -> GEntry with the tR node and zonked type) so the
      ## independent audit kernel can build its own KernelGlobals over the
      ## same refIds. Raises ParseError (carries loc) or ElabError (carries loc).
      maybeEnableTraceFromEnv()  # Issue #83: EPON_TRACE env var
      let decls = parseProgram(src)
      var globals: Globals = initTable[string, GEntry]()
      var supply = Supply()
      var ms = initMetaStore()  # includes fresh convCache (Experiment 10)
      for h in handlers: ms.convHandlers.add(h)
      var dataInfos: Table[string, SurfDecl] = initTable[string, SurfDecl]()
      var defs: seq[ElabDef] = @[]
      for d in decls:
        let eds = elabDecl(d, globals, supply, ms, dataInfos)
        for ed in eds:
          # Issue #64: verify linear/erased usage in the elaborated term
          try:
            checkUsage(ed.tmTm)
          except UsageError as e:
            raise elabErr(ed.loc, "usage error in '" & ed.name & "': " & e.msg)
          defs.add(ed)
      (defs, globals, ms)

proc elabCheckState*(src: string, handlers: seq[ConvHandler] = @[]):
    tuple[defs: seq[ElabDef], ms: MetaStore] =
  ## Parse, elaborate, and typecheck a surface program, decl by decl,
  ## returning the MetaStore too (for tooling: hole info, issue #58).
  ## Raises ParseError (carries loc) or ElabError (carries loc).
  let st = elabCheckStateG(src, handlers)
  (st.defs, st.ms)

proc elabCheck*(src: string, handlers: seq[ConvHandler] = @[]): seq[ElabDef] =
  ## Parse, elaborate, and typecheck a surface program, decl by decl.
  ## Later decls may mention earlier ones (via closed R nodes).
  ## Raises ParseError (carries loc) or ElabError (carries loc).
  ## Experiment 41: `handlers` installs conversion decision procedures
  ## for the dynamic extent of the whole program (e.g. @[cacheConvHandler]).
  elabCheckState(src, handlers).defs

proc elabCheckHolesStateG*(src: string): tuple[defs: seq[ElabDef],
    globals: Globals, ms: MetaStore, errLoc: Loc, errMsg: string] =
  profilePhase(epOther):
      ## Issue #58: hole-tolerant elaboration for tooling (LSP hover).
      ## Like elabCheckState, but unsolved metavariables (surface `?` holes)
      ## do not fail the declaration: open defs are registered postulate-style
      ## and the core re-check is skipped for them. Elaborates decl by decl
      ## and stops at the first declaration that fails for any *other* reason,
      ## returning the accumulated state so holes from the successful prefix
      ## stay queryable; the first failure is reported via errLoc/errMsg
      ## (both empty when the whole document elaborated). Raises ParseError
      ## as usual (an unparseable document has no meaningful hole state).
      let decls = parseProgram(src)
      var globals: Globals = initTable[string, GEntry]()
      var supply = Supply()
      var ms = initMetaStore()
      ms.allowHoles = true
      var dataInfos: Table[string, SurfDecl] = initTable[string, SurfDecl]()
      var defs: seq[ElabDef] = @[]
      var errLoc = noLoc
      var errMsg = ""
      for d in decls:
        try:
          let eds = elabDecl(d, globals, supply, ms, dataInfos)
          for ed in eds:
            # Open contextual holes leave binder usage unresolved for this
            # tooling pass; strict elaboration rechecks after the hole is
            # filled. Open defs keep their holes in tmTm.
            try:
              checkUsage(ed.tmTm, allowOpenHoles = true)
            except UsageError as e:
              raise elabErr(ed.loc, "usage error in '" & ed.name & "': " & e.msg)
            defs.add(ed)
        except ElabError as e:
          # A partially elaborated decl may have recorded holes before the
          # failure; keep the successful prefix and stop.
          errLoc = e.loc
          errMsg = e.msg
          break
      (defs, globals, ms, errLoc, errMsg)

proc elabCheckHoles*(src: string): tuple[defs: seq[ElabDef], ms: MetaStore,
    errLoc: Loc, errMsg: string] =
  ## Compatibility projection of `elabCheckHolesStateG` for tools that only
  ## need open-hole state. Issue #579 uses the globals as well to resolve a
  ## checked definition's trust dependencies.
  let checked = elabCheckHolesStateG(src)
  (checked.defs, checked.ms, checked.errLoc, checked.errMsg)

# --- Issue #49: multi-file programs via `import` ------------------------------

type
  ModuleDriver* = object
    ## Stateful driver for elaborating multi-file programs. `import "path"`
    ## declarations resolve relative to the importing file's directory and
    ## merge unqualified into one shared environment (decisions.org: flat,
    ## unqualified imports for v1; revisit on first name collision).
    globals*: Globals
    supply*: Supply
    ms*: MetaStore
    dataInfos*: Table[string, SurfDecl]
    loading*: seq[string]        # canonical paths on the import stack
    modHash*: Table[string, Hash] # canonical path -> content hash (skip unchanged)
    elabCount*: Table[string, int] # canonical path -> times elaborated
    allDefs*: Table[string, ElabDef]
      ## Issue #62: every definition elaborated through this driver
      ## (including via `import`), by name. Lets consumers (e.g. the
      ## independent audit kernel) recover definition bodies for globals
      ## that `elabFile`'s return value omits as "imported".

proc initModuleDriver*(handlers: seq[ConvHandler] = @[]): ModuleDriver =
  result.ms = initMetaStore()  # includes fresh convCache (Experiment 10)
  for h in handlers: result.ms.convHandlers.add(h)
  result.globals = initTable[string, GEntry]()
  result.dataInfos = initTable[string, SurfDecl]()
  result.allDefs = initTable[string, ElabDef]()

proc elabFile*(drv: var ModuleDriver, path: string,
               importLoc: Loc = noLoc): seq[ElabDef]
  ## Forward: elaborates one file (defined below); elabDeclsDir recurses
  ## through it for nested imports.

proc elabDeclsDirInner(drv: var ModuleDriver, decls: seq[SurfDecl],
                       baseDir: string, srcLabel: string,
                       holeTolerant: bool):
    tuple[defs: seq[ElabDef], errLoc: Loc, errMsg: string] =
  ## Inner driver loop (issues #49/#131/#133). With `holeTolerant=false`
  ## the first ElabError propagates to the caller. With `holeTolerant=true`
  ## (issue #133) decls elaborate one at a time and the loop stops at the
  ## first *non-hole* failure, reporting it via errLoc/errMsg (both empty =
  ## full success) while holes from the successful prefix stay queryable.
  var defs: seq[ElabDef] = @[]
  var errLoc = noLoc
  var errMsg = ""
  for d in decls:
    try:
      if d.kind == dkImport:
        let target = resolveImportTarget(d.ipath, baseDir)
        if target.len == 0:
          raise elabErr(d.iloc, "import \"" & d.ipath & "\": file not found " &
            "(searched source-relative and package prelude paths, imported from '" &
            srcLabel & "')")
        discard drv.elabFile(target, d.iloc)
      else:
        let eds = elabDecl(d, drv.globals, drv.supply, drv.ms, drv.dataInfos)
        for ed in eds:
          # Issue #64: verify linear/erased usage in the elaborated term
          try:
            checkUsage(ed.tmTm, allowOpenHoles = holeTolerant)
          except UsageError as e:
            raise elabErr(ed.loc, "usage error in '" & ed.name & "': " & e.msg)
          # Record declarations elaborate to internal type, constructor, and
          # projection definitions. Keep those available to codegen and the
          # audit kernel, but don't expose extra Nim wrappers: only the
          # explicit surface definitions form the block's host API.
          if d.kind != dkRecord:
            defs.add(ed)
          drv.allDefs[ed.name] = ed  # issue #62: log imported defs too
    except ElabError as e:
      if not holeTolerant:
        # Issue #199: explicit `raise e`, NOT bare `raise`. A bare re-raise
        # here segfaults the Nim VM at compile time (exit 139) instead of
        # propagating the exception, turning every user type error inside
        # eponymBlock into a compiler crash.
        raise e
      errLoc = e.loc
      errMsg = e.msg
      break
  (defs, errLoc, errMsg)

proc elabDeclsDir*(drv: var ModuleDriver, decls: seq[SurfDecl],
                   baseDir: string, srcLabel: string): seq[ElabDef] =
  profilePhase(epOther):
    ## Elaborate `decls` into the driver's environment, recursively
    ## elaborating `import` declarations first. Import paths resolve relative
    ## to `baseDir` (the importing source's directory); `srcLabel` names the
    ## importing source in error messages (a file path, or "<eponymBlock>").
    ## Returns the defs declared by `decls` themselves; imported definitions
    ## live in `drv.globals`. Raises ElabError on cycles, missing files, or
    ## elaboration failures.
    maybeEnableTraceFromEnv()  # Issue #83: EPON_TRACE env var
    let (defs, _, errMsg) = drv.elabDeclsDirInner(decls, baseDir, srcLabel, false)
    assert errMsg == "",
      "elabDeclsDirInner(holeTolerant=false) raises instead of reporting"
    defs

proc elabCheckHolesDir*(src: string, baseDir: string,
                        handlers: seq[ConvHandler] = @[]):
    tuple[defs: seq[ElabDef], ms: MetaStore, errLoc: Loc, errMsg: string] =
  ## Issue #133: hole-tolerant elaboration (issue #58 semantics) with
  ## `import` support (issue #131 semantics): `import "path.ep"` resolves
  ## relative to `baseDir`. Used by the eponymBlock macro (issue #478) and
  ## the LSP refine paths: each shed becomes
  ## a hole, so the surrounding program must elaborate hole-tolerantly
  ## while still resolving prelude imports. Raises ParseError as usual.
  profilePhase(epOther):
    let decls = parseProgram(src)  # ParseError propagates
    var drv = initModuleDriver(handlers)
    drv.ms.allowHoles = true
    let (defs, errLoc, errMsg) =
      drv.elabDeclsDirInner(decls, baseDir, "<eponymBlock>", true)
    (defs, drv.ms, errLoc, errMsg)

proc elabFile*(drv: var ModuleDriver, path: string,
               importLoc: Loc = noLoc): seq[ElabDef] =
  ## Elaborate the file at `path`, recursively elaborating its `import`
  ## declarations first. Returns the defs declared by this file itself;
  ## imported definitions live in `drv.globals`.
  ## Raises ElabError (located) on import cycles, missing files, parse
  ## errors, or elaboration failures. Files already elaborated with
  ## identical content are skipped via the content-hash cache.
  maybeEnableTraceFromEnv()  # Issue #83: EPON_TRACE env var
  let cpath =
    try:
      when nimvm:
        # Issue #131: expandFilename needs realpath/getcwd (importc), which
        # the Nim VM cannot call. Imports elaborated at compile time (via
        # eponymBlock) always resolve to absolute paths (callerDir is absolute),
        # so lexical normalization suffices there; symlinks are resolved
        # only at runtime.
        normalizedPath(path)
      else:
        expandFilename(path)
    except OSError:
      raise elabErr(importLoc, "import '" & path & "': file not found at '" &
        path & "'" &
        (if drv.loading.len > 0: " (imported from '" & drv.loading[^1] & "')"
         else: ""))
  if cpath in drv.loading:
    raise elabErr(importLoc, "import cycle detected: " &
      (drv.loading & @[cpath]).join(" -> "))
  let src =
    try: readFile(cpath)
    except IOError as e:
      raise elabErr(importLoc, "cannot read '" & cpath & "': " & e.msg)
  let h = hash(src)
  if drv.modHash.getOrDefault(cpath, 0) == h:
    return @[]  # unchanged since this driver elaborated it: skip
  let decls =
    try: parseProgram(src, cpath)
    except ParseError as e:
      var loc = e.loc
      loc.source = cpath
      raise elabErr(loc, e.msg)
  drv.loading.add(cpath)
  try:
    result = drv.elabDeclsDir(decls, parentDir(cpath), cpath)
  finally:
    discard drv.loading.pop()
  drv.modHash[cpath] = h
  drv.elabCount[cpath] = drv.elabCount.getOrDefault(cpath, 0) + 1

proc elabCheckDir*(src: string, baseDir: string,
                   handlers: seq[ConvHandler] = @[]): seq[ElabDef] =
  ## Issue #131: like elabCheck, but `import "path.ep"` declarations resolve
  ## relative to `baseDir` instead of failing with "requires a file context".
  ## For embedded sources (e.g. eponymBlock) that live in a Nim file rather
  ## than an .ep file on disk. Returns the defs declared by `src` itself;
  ## raises ParseError or ElabError on failure.
  let decls = parseProgram(src)  # ParseError propagates
  var drv = initModuleDriver(handlers)
  drv.elabDeclsDir(decls, baseDir, "<eponymBlock>")

proc elabCheckDirStateAll*(src: string, baseDir: string,
                        handlers: seq[ConvHandler] = @[]):
    tuple[defs: seq[ElabDef], globals: Globals, allDefs: seq[ElabDef]] =
  ## Directory-aware elaboration result for runtime/code-generation clients
  ## that need the exact global reference identities and imported definition
  ## bodies used by checking.
  ## Kept separate from elabCheckDir so existing callers retain their API.
  let decls = parseProgram(src)
  var drv = initModuleDriver(handlers)
  let defs = drv.elabDeclsDir(decls, baseDir, "<eponymBlock>")
  var allDefs: seq[ElabDef] = @[]
  for _, definition in drv.allDefs:
    allDefs.add(definition)
  (defs, drv.globals, allDefs)

proc elabCheckDirStateAllHoles*(src: string, baseDir: string,
                        handlers: seq[ConvHandler] = @[],
                        hostPostulates: HashSet[string] = initHashSet[string]()):
    tuple[defs: seq[ElabDef], globals: Globals, allDefs: seq[ElabDef],
          ms: MetaStore, supply: Supply, errLoc: Loc, errMsg: string] =
  ## Issue #478: hole-tolerant variant of elabCheckDirStateAll for the
  ## unified eponymBlock macro. Like elabCheckHolesDir it elaborates
  ## decl-by-decl and reports the first *non-hole* failure via
  ## errLoc/errMsg instead of raising, while holes from the successful
  ## prefix stay queryable in ms; unlike elabCheckHolesDir it also returns
  ## globals, allDefs, and the driver's supply, which the macro needs for
  ## wrapper generation, codegen, and macro-time draft checking.
  ## Issue #519: hostPostulates names postulates bound to host values
  ## (the block's `bindPostulate*` statements); checkErasedArg warns when
  ## one appears inside an erased argument. Empty for `.ep` sources.
  ## Raises ParseError as usual.
  profilePhase(epOther):
    let decls = parseProgram(src)  # ParseError propagates
    var drv = initModuleDriver(handlers)
    drv.ms.allowHoles = true
    drv.ms.hostPostulates = hostPostulates
    let (defs, errLoc, errMsg) =
      drv.elabDeclsDirInner(decls, baseDir, "<eponymBlock>", true)
    var allDefs: seq[ElabDef] = @[]
    for _, definition in drv.allDefs:
      allDefs.add(definition)
    (defs, drv.globals, allDefs, drv.ms, drv.supply, errLoc, errMsg)

proc elabCheckDirState*(src: string, baseDir: string,
                        handlers: seq[ConvHandler] = @[]):
    tuple[defs: seq[ElabDef], globals: Globals] =
  ## Directory-aware elaboration with the legacy local-definitions result.
  let checked = elabCheckDirStateAll(src, baseDir, handlers)
  (checked.defs, checked.globals)

proc elabCheckFile*(path: string,
                    handlers: seq[ConvHandler] = @[]): seq[ElabDef] =
  ## Issue #49: elaborate a file on disk with `import` support (fresh driver).
  ## Like elabCheck, but `import "rel/path.ep"` declarations resolve relative
  ## to the file's directory. Raises ElabError (located) on failure.
  var drv = initModuleDriver(handlers)
  drv.elabFile(path)

proc elabPrelude*(src: string): tuple[globals: Globals, ms: MetaStore,
                                      supply: Supply] =
  ## Elaborate a prelude program once; returns reusable state so per-term
  ## benchmarks (issue #19) don't re-elaborate the prelude every iteration.
  let decls = parseProgram(src)
  var globals: Globals = initTable[string, GEntry]()
  var supply = Supply()
  var ms = initMetaStore()  # includes fresh convCache (Experiment 10)
  var dataInfos: Table[string, SurfDecl] = initTable[string, SurfDecl]()
  for d in decls:
    discard elabDecl(d, globals, supply, ms, dataInfos)
  (globals, ms, supply)

proc checkTermElab*(pre: PreTerm, ctx: Ctx, globals: Globals,
                    ms: var MetaStore, supply: var Supply,
                    expTy: Term, ab: Ability = nil): Term =
  ## Check a single pre-term against an expected type (benchmark hook for
  ## issue #19). Returns the elaborated term; raises ElabError if ill-typed.
  ## Issue #177: ambient ability (default [] = pure).
  checkTm(pre, ctx, globals, ms, supply, expTy, ab)

when isMainModule:
  import times
  # --- Experiment 2's programs still elaborate --------------------------------
  let defs = elabCheck("""
proc twice (A : Univ) (f : A -> A) (x : A) : A =
  f (f x)
proc constFn (A : Univ) (B : Univ) (x : A) (y : B) : A =
  x
proc pairSwap (A : Univ) (B : Univ) (p : Sig(u: A, B)) : Sig(v: B, A) =
  (snd p, fst p)
""")
  assert defs.len == 3
  echo "ok: twice, constFn, pairSwap elaborate and check"

  let defs2 = elabCheck("""
proc myId (A : Univ) (x : A) : A =
  x
proc useId (A : Univ) (x : A) : A =
  myId A x
""")
  assert defs2.len == 2
  for defn in defs2:
    assert defn.tyTm.kind == tPi and defn.tyTm.qty == q0
    assert defn.tyTm.scope.bdy.kind == tPi and
      defn.tyTm.scope.bdy.qty == q1
  echo "ok: later defs can mention earlier defs"
  echo "ok: generic type arguments are erased while value arguments infer q1 (#371)"

  let defs3 = elabCheck("""
proc withLet (A : Univ) (x : A) : A =
  let y : A = x in y
""")
  assert defs3.len == 1
  echo "ok: annotated let elaborates"

  # --- Experiment 3: implicit arguments inferred -------------------------------
  let defs4 = elabCheck("""
proc polyId {A : Univ} (x : A) : A =
  x
proc usePolyId : unitTy =
  polyId unitv
proc constI {A : Univ} {B : Univ} (x : A) (y : B) : A =
  x
proc useConstI : unitTy =
  constI unitv unitv
proc pairSwapI {A : Univ} {B : Univ} (p : Sig(u: A, B)) : Sig(v: B, A) =
  (snd p, fst p)
proc usePairSwapI : Sig(v: unitTy, unitTy) =
  pairSwapI ((unitv, unitv))
""")
  assert defs4.len == 6
  echo "ok: implicit arguments inferred for polyId, constI, pairSwapI"

  # --- Experiment 3: unannotated lambdas and lets infer ------------------------
  let defs5 = elabCheck("""
proc idU : Pi(A: Univ, A -> A) =
  lam(A) => lam(x) => x
proc letU : unitTy =
  let f = lam(x) => x in f unitv
""")
  assert defs5.len == 2
  echo "ok: unannotated lambda and unannotated let infer"

  # --- failures carry surface locations ---------------------------------------
  proc expectElabErr(src: string, frag: string) =
    try:
      discard elabCheck(src)
      assert false, "expected ElabError for: " & src
    except ElabError as e:
      assert frag in e.msg, "missing '" & frag & "' in: " & e.msg
      assert e.loc.line > 0
      echo "ok: ElabError [" & frag & "] at line " & $e.loc.line &
        ", col " & $e.loc.col & ": " & e.msg.splitLines()[0]

  # Single syntax: `1` is now an integer literal (it needs Int/Nat in
  # scope), so the mismatch case uses the unit value instead.
  expectElabErr("proc bad (A : Univ) (x : A) : A =\n  unitv\n",
    "does not match expected type")
  expectElabErr("proc bad : Univ =\n  x\n", "unbound variable 'x'")
  expectElabErr("proc bad : unitTy =\n  ((unitv, unitv))\n",
    "checked against a non-Sigma type")
  expectElabErr("proc bad (A : Univ) (p : Sig(u: A, A)) : Univ =\n  fst (snd p, fst p)\n",
    "not convertible")
  expectElabErr("proc bad (A : Univ) : Univ =\n  _\n",
    "unsolved metavariable")
  expectElabErr("proc bad : Univ =\n  lam(x) => x x\n",
    "expected a function type")
  expectElabErr("proc bad : unitTy =\n  polyIdBad unitv\n",
    "unbound variable 'polyIdBad'")

  # --- annotated surface lambdas elaborate; mismatches caught by check --------
  let defs6 = elabCheck("""
proc constLam : Pi(A: Univ, A -> A) =
  lam(A: Univ) => lam(x: A) => x
""")
  assert defs6.len == 1
  echo "ok: annotated surface lambda elaborates"
  expectElabErr("proc bad : Univ =\n  lam(x: Univ) => x\n",
    "expected a function type")

  # --- Issue #65: Pi binders in type annotations are in scope ---------------
  let defs65 = elabCheck("""
postulate(foo65, Pi(A: Univ, A -> A))
proc bar65 : Pi(A: Univ, A -> A) =
  lam(A: Univ) => lam(x: A) => x
proc useFoo65 : unitTy =
  foo65 unitTy unitv
""")
  assert defs65.len == 2  # postulates elaborate but return no ElabDef
  echo "ok: inline Pi binders in type annotations (#65)"

  # --- parse errors propagate with locations ----------------------------------
  try:
    discard elabCheck("proc bad (A : Univ) : =\n  x\n")
    assert false, "expected ParseError"
  except ParseError as e:
    assert e.loc.line > 0
    echo "ok: ParseError at line " & $e.loc.line & ": " & e.msg.splitLines()[0]

  # --- Experiment 4: postulate / elim / red; reduction fires ------------------
  let boolDefs = elabCheck("""
postulate(Bool, Univ)
postulate(true, Bool)
postulate(false, Bool)
elim(boolElim, Pi(C: Bool -> Univ, C(true) -> C(false) -> Pi(b: Bool, C(b))))
red(boolElim C t f true, t)
red(boolElim C t f false, f)
proc not (b : Bool) : Bool =
  boolElim (lam(u: Bool) => Bool) false true b
proc notTrue : Bool = not true
proc notFalse : Bool = not false
""")
  assert boolDefs.len == 3
  # not true reduces to false; not false reduces to true.
  # The postulate refIds come from the argument positions: `not true`
  # is tApp(R_not, R_true), `not false` is tApp(R_not, R_false).
  let trueId = boolDefs[1].tmTm.arg.refId
  let falseId = boolDefs[2].tmTm.arg.refId
  assert trueId != falseId
  let notTrueV = eval(boolDefs[1].tmTm, @[])
  assert notTrueV.whnfKind == wRef and notTrueV.whnfRefId == falseId and
    notTrueV.whnfSpineLen == 0, "not true should reduce to false"
  let notFalseV = eval(boolDefs[2].tmTm, @[])
  assert notFalseV.whnfKind == wRef and notFalseV.whnfRefId == trueId and
    notFalseV.whnfSpineLen == 0, "not false should reduce to true"
  echo "ok: Bool eliminator reduces (not true = false, not false = true)"

  # Nat: constructor with arguments; recursive rule; stuck scrutinee
  let natDefs = elabCheck("""
postulate(Nat, Univ)
postulate(zero, Nat)
postulate(suc, Nat -> Nat)
elim(natElim, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(natElim C z s zero, z)
red(natElim C z s (suc n), s n (natElim C z s n))
proc two : Nat = suc (suc zero)
proc add (m : Nat) (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) m (lam(p: Nat) => lam(ih: Nat) => suc(ih)) n
proc four : Nat = add two two
proc stuckTest (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) zero (lam(p: Nat) => lam(ih: Nat) => p) n
""")
  assert natDefs.len == 4
  let twoTm = natDefs[0].tmTm  # suc (suc zero)
  let sucId = twoTm.fn.refId
  let zeroId = twoTm.arg.arg.refId
  proc sucDepth(v: Value): int =
    if v.whnfKind == wRef and v.whnfRefId == sucId and v.whnfSpineLen == 1:
      1 + sucDepth(v.whnfSpineArg(0))
    elif v.whnfKind == wRef and v.whnfRefId == zeroId and v.whnfSpineLen == 0:
      0
    else: -1000
  let depth4 = sucDepth(eval(natDefs[2].tmTm, @[]))
  assert depth4 == 4, "add two two should reduce to suc^4 zero, got depth " & $depth4
  echo "ok: Nat eliminator reduces (add two two = 4); neutral scrutinee stays stuck"

  # red errors: duplicate rule, non-eliminator, wrong arity
  expectElabErr("""
postulate(Bool, Univ)
postulate(true, Bool)
elim(boolElim, Pi(C: Bool -> Univ, C(true) -> Pi(b: Bool, C(b))))
red(boolElim C t true, t)
red(boolElim C t true, t)
""", "duplicate reduction rule")
  expectElabErr("""
postulate(Bool, Univ)
postulate(true, Bool)
postulate(notElim, Bool -> Bool)
red(notElim x true, x)
""", "not an eliminator")
  expectElabErr("""
postulate(Bool, Univ)
postulate(true, Bool)
elim(boolElim, Pi(C: Bool -> Univ, C(true) -> Pi(b: Bool, C(b))))
red(boolElim C true, true)
""", "takes 3 arguments")

  # --- Experiment 5: data declarations --------------------------------------
  # data Nat: non-indexed, desugars to postulate/elim/red
  let dataNatDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
proc two : Nat = suc (suc zero)
proc add (m : Nat) (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) m (lam(p: Nat) => lam(ih: Nat) => suc(ih)) n
proc four : Nat = add two two
""")
  assert dataNatDefs.len == 3
  let dataTwoTm = dataNatDefs[0].tmTm
  let dataSucId = dataTwoTm.fn.refId
  let dataZeroId = dataTwoTm.arg.arg.refId
  proc dataSucDepth(v: Value): int =
    if v.whnfKind == wRef and v.whnfRefId == dataSucId and v.whnfSpineLen == 1:
      1 + dataSucDepth(v.whnfSpineArg(0))
    elif v.whnfKind == wRef and v.whnfRefId == dataZeroId and v.whnfSpineLen == 0:
      0
    else: -1000
  assert dataSucDepth(eval(dataNatDefs[2].tmTm, @[])) == 4
  echo "ok: data Nat desugars; eliminator computes (add two two = 4)"

  # data Vec: indexed family; the eliminator computes over indices
  let dataVecDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
proc v2 : Vec Nat (suc (suc zero)) =
  cons Nat (suc zero) (suc zero) (cons Nat zero zero (nil Nat))
proc lenIsTwo : Nat =
  vecElim Nat (lam(i: Nat) => lam(v: Vec Nat i) => Nat)
            zero
            (lam(i: Nat) => lam(x: Nat) => lam(xs: Vec Nat i) => lam(ih: Nat) => suc(ih))
            (suc (suc zero)) v2
""")
  assert dataVecDefs.len == 2
  assert dataSucDepth(eval(dataVecDefs[1].tmTm, @[])) == 2
  echo "ok: data Vec (indexed) desugars; eliminator computes (length = 2)"

  # --- Issue #113: higher-order constructor arguments -----------------------
  # A strictly-positive higher-order argument (k : A -> Session) gets an
  # induction hypothesis under binders: ih : Pi (x:A). C (k x), and the
  # computation rule pushes the recursive call under the binders.
  let hoDefs = elabCheck("""
data(HNat, Univ) where
| hzero : HNat
| hsuc (n : HNat) : HNat
data(HTree, Univ) where
| hleaf : HTree
| hnode (k : HNat -> HTree) : HTree
proc hdepth (t : HTree) : HNat =
  hTreeElim (lam(u: HTree) => HNat)
    hzero
    (lam(k: HNat -> HTree) => lam(ih: Pi(x: HNat, HNat)) => hsuc (ih hzero))
    t
proc sampleTree : HTree =
  hnode (lam(x: HNat) => hnode(lam(y: HNat) => hleaf))
proc sampleDepth : HNat = hdepth sampleTree
proc hone : HNat = hsuc hzero
proc htwo : HNat = hsuc (hsuc hzero)
""")
  assert hoDefs.len == 5
  let hsucId = hoDefs[4].tmTm.fn.refId
  let hzeroId = hoDefs[4].tmTm.arg.arg.refId
  proc hoDepth(v: Value): int =
    if v.whnfKind == wRef and v.whnfRefId == hsucId and v.whnfSpineLen == 1:
      1 + hoDepth(v.whnfSpineArg(0))
    elif v.whnfKind == wRef and v.whnfRefId == hzeroId and v.whnfSpineLen == 0:
      0
    else: -1000
  assert hoDepth(eval(hoDefs[2].tmTm, @[])) == 2,
    "hdepth should reduce to hsuc (hsuc hzero)"
  echo "ok: higher-order constructor argument elaborates; eliminator " &
    "computes under binders (#113)"

  # Genuinely non-positive argument: family in a domain position.
  expectElabErr("""
data(HNat113, Univ) where
| hzero113 : HNat113
data(Bad, Univ) where
| bad (k : (Bad -> HNat113) -> Bad) : Bad
""", "not strictly positive")
  # Nested-inductive occurrence under a positive uniform-parameter
  # wrapper datatype admits (#581): the IH maps the wrapper.
  discard elabCheck("""
data(Box113, [A: Univ], Univ) where
| box113 (x : A) : Box113 A
data(Nest, Univ) where
| nnil : Nest
| ncons (b : Box113 Nest) : Nest
""")
  # A wrapper whose parameter sits under a container inside the
  # wrapper stays rejected by name.
  expectElabErr("""
data(Opt113, [A: Univ], Univ) where
| none113 : Opt113 A
| some113 (x : A) : Opt113 A
data(BadBox113, [A: Univ], Univ) where
| badBox113 (x : Opt113 A) : BadBox113 A
data(NestBad, Univ) where
| nnilBad : NestBad
| nconsBad (b : BadBox113 NestBad) : NestBad
""", "indirect occurrences are not supported")
  echo "ok: positivity violations rejected with accurate messages (#113)"

  # --- Issue #33: family occurrences in index positions ---------------------
  # Return-type index mentioning the family (otherwise well-formed).
  expectElabErr("""
proc idPoly33 (A : Univ) (x : A) : A = x
data(U33, Univ -> Univ) where
| umk33 (A : Univ) (x : U33 A) : U33 (idPoly33 Univ (U33 A))
""", "an index of the return type")
  # Family-headed argument type with the family inside an index.
  expectElabErr("""
data(T33, Univ -> Univ) where
| tmk33 (A : Univ) (x : T33 (T33 A)) : T33 A
""", "an index of argument 'x'")
  # The acceptance example shape: negative occurrence, located, naming the
  # constructor and the offending argument.
  expectElabErr("""
data(Bad33, Univ) where
| bad33 (k : (Bad33 -> emptyTy) -> Bad33) : Bad33
""", "constructor 'bad33' argument 'k'")
  echo "ok: family occurrences in index positions rejected (#33)"

  # --- Experiment 5b: conversion in checkTm -------------------------
  # The inferred-vs-expected check now compares up to reduction: `add`
  # (recursing on its first argument here) fires in types, so
  # `Vec A (add zero n)` is accepted where `Vec A n` is expected.
  # Before this change, syntactic unification rejected it — the
  # documented gap in Experiment 5's decision-log entry.
  let convDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
proc add (m : Nat) (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) n (lam(p: Nat) => lam(ih: Nat) => suc(ih)) m
proc vnil : Vec Nat (add zero zero) =
  nil Nat
proc constNil (A : Univ) (x : A) : Vec A (add zero zero) =
  nil A
proc append {A : Univ} {m : Nat} {n : Nat} (xs : Vec A m) (ys : Vec A n)
    : Vec A (add m n) =
  vecElim A (lam(i: Nat) => lam(v: Vec A i) => Vec A (add i n))
            ys
            (lam(i: Nat) => lam(x: A) => lam(xs: Vec A i) => lam(ih: Vec A (add i n)) => cons A (add i n) x ih)
            m xs
""")
  assert convDefs.len == 4
  echo "ok: checkTm converts up to reduction (vnil, constNil, Vec append)"
  # ...but genuinely different indices are still rejected
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
proc add (m : Nat) (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) n (lam(p: Nat) => lam(ih: Nat) => suc(ih)) m
proc bad : Vec Nat (add (suc zero) zero) =
  nil Nat
""", "not convertible")

  # data errors: constructor return must be the family
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bad, Univ) where
| mk : Nat
""", "must be the family")

  # --- Experiment 12: propositional equality -------------------------
  # Eq as an indexed family; refl, J (eqElim), cong, plusReducesZ.
  # refl typechecks up to conversion (Experiment 5b), not just
  # syntactic equality.
  let eqDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
proc two : Nat = suc (suc zero)
proc add (m : Nat) (n : Nat) : Nat =
  natElim (lam(u: Nat) => Nat) n (lam(p: Nat) => lam(ih: Nat) => suc(ih)) m
proc four : Nat = suc (suc (suc (suc zero)))
proc r1 : Eq Nat zero zero = refl Nat zero
proc r2 : Eq Nat (add two two) four = refl Nat (add two two)
proc cong (A : Univ) (B : Univ) (f : A -> B) (x : A) (y : A) (p : Eq A x y)
    : Eq B (f x) (f y) =
  eqElim A x (lam(z: A) => lam(q: Eq A x z) => Eq B (f x) (f z))
         (refl B (f x)) y p
proc plusReducesZ (n : Nat) : Eq Nat n (add n zero) =
  natElim (lam(m: Nat) => Eq Nat m (add m zero))
          (refl Nat zero)
          (lam(k: Nat) => lam(ih: Eq Nat k (add k zero)) => cong Nat Nat (lam(x: Nat) => suc(x)) k (add k zero) ih)
          n
""")
  assert eqDefs.len == 7
  echo "ok: Eq/refl/J/cong/plusReducesZ (Experiment 12)"
  # refl rejects genuinely unequal terms — with a named noConfusion
  # reason (issue #80) instead of the old generic "not convertible".
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
proc bad : Eq Nat zero (suc zero) = refl Nat zero
""", "noConfusion")

  # --- Experiment 11: primitive efficient types ----------------------
  # postulate Int with integer literals and primitive ops (+, -, *)
  # that reduce via host computation (not unary s(s(z))).
  let intDefs = elabCheck("""
postulate(Int, Univ)
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
proc fortyTwo : Int = 42
proc sum : Int = addInt 42 17
proc pf : Eq Int sum 59 = refl Int sum
proc diff : Int = subInt 100 58
proc pf2 : Eq Int diff 42 = refl Int diff
proc prod : Int = mulInt 6 7
proc pf3 : Eq Int prod 42 = refl Int prod
""")
  assert intDefs.len == 7
  echo "ok: primitive Int literals and ops compute (Experiment 11)"
  # data Nat still works for proofs alongside primitive Int
  let bothDefs = elabCheck("""
postulate(Int, Univ)
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
proc n : Nat = suc (suc zero)
proc i : Int = 42
""")
  assert bothDefs.len == 2
  echo "ok: data Nat and primitive Int coexist"

  # --- Experiment 6: tactics and reflection -------------------------
  # `by` blocks run Nim tactics against the expected type.
  let tacDefs = elabCheck("""
postulate(Int, Univ)
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
proc pf1 : Eq Int 42 42 = byTac(refl)
proc id (x : Int) : Int = byTac("assumption")
proc pf2 : Eq Int (addInt 20 22) 42 = byTac(refl)
""")
  assert tacDefs.len == 3
  echo "ok: by refl and by assumption tactics (Experiment 6)"
  # unknown tactic is an error
  expectElabErr("""
postulate(Int, Univ)
proc bad : Int = byTac(nosuchtac)
""", "unknown tactic")

  # --- Experiment 9: QTT-lite erasure (basic) ------------------------
  # (0 x : T) marks an erased binder. The flag threads through to the
  # core Term; full usage checking and codegen erasure are future work.
  let erasedDefs = elabCheck("""
proc const (0 A : Univ) (x : A) : A = x
proc id2 (0 A : Univ) : A -> A = lam(x: A) => x
""")
  assert erasedDefs.len == 2
  echo "ok: erased binders (0 x : T) elaborate (Experiment 9)"

  # --- Issue #66: quantity-aware judgments (in-elaboration enforcement) ----
  # Binder quantities are enforced at each lambda during elaboration, with
  # the binder's source location — not just in the #64 post-pass, which
  # reports at the declaration. Type annotations don't count as uses
  # (QTT: types are checked in the all-0 context).
  let qttDefs = elabCheck("""
proc linId (A : Univ) : Pi(1 x: A, A) =
  lam(1 x: A) => x
""")
  assert qttDefs.len == 1
  echo "ok: linear binder used exactly once elaborates (#66)"
  let qttDistinctPairProjections = elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc distinctProjection (1 j : N) : Sig(u: N, N) =
  let p = (j, n0) in (fst p, snd p)
""")
  assert qttDistinctPairProjections.len == 1
  echo "ok: distinct projections through a let preserve component usage (#487)"
  expectElabErr("""
postulate(N, Univ)
postulate(n0, N)
proc duplicateProjection (1 j : N) : Sig(u: N, N) =
  let p = (j, n0) in (fst p, fst p)
""", "expected exactly once")
  echo "ok: repeating one projected component through a let is rejected (#487)"
  expectElabErr("""
proc linDup (A : Univ) (f : A -> A -> A) : Pi(1 x: A, A) =
  lam(1 x: A) => f x x
""", "used 2 times (expected exactly once)")
  expectElabErr("""
proc linUnused (A : Univ) (y : A) : Pi(1 x: A, A) =
  lam(1 x: A) => y
""", "linear variable 'x' not used")
  expectElabErr("""
proc erasedUse (A : Univ) : Pi(0 x: A, A) =
  lam(0 x: A) => x
""", "erased variable 'x' used")
  # Pi binders are NOT enforced in-judgment (#66 design): a postulate's
  # linear Pi declares use-site linearity; its codomain need not mention it
  let qttPiDefs = elabCheck("""
postulate(B, Univ)
postulate(useB, Pi(1 b: B, B))
proc useBClient (b : B) : B = useB b
""")
  assert qttPiDefs.len == 1
  echo "ok: linear Pi binders not enforced at declaration (#66)"

  # --- Issue #66: conversion respects binder quantities ----------------
  # (1 x : A) -> B is not convertible with (ω x : A) -> B (or (0 x : A)
  # -> B): the quantity is part of the Pi/Sigma type, checked in
  # structuralEq on wPi/wSi.
  let qttQtyConvOk = elabCheck("""
postulate(N, Univ)
postulate(idN0, Pi(0 x: N, N))
proc sameQty : Pi(1 x: N, N) = lam(1 x: N) => x
proc sameQty0 : Pi(0 x: N, N) = idN0
""")
  assert qttQtyConvOk.len == 2
  echo "ok: Pi conversion accepts matching quantities (#66)"
  let qttLinearInferred = elabCheck("""
postulate(N, Univ)
proc idN (x : N) : N = x
proc qtyExact : Pi(1 x: N, N) = idN
proc qtyWide : N -> N = idN
""")
  assert qttLinearInferred[0].tyTm.kind == tPi and
    qttLinearInferred[0].tyTm.qty == q1
  assert qttLinearInferred.len == 3
  echo "ok: exactly-once use infers q1 and fits both linear and omega contracts (#371)"
  # Issue #84: an unused (q0) implementation may satisfy a qOmega contract.
  let qttSubOk = elabCheck("""
postulate(N, Univ)
postulate(idN0, Pi(0 x: N, N))
proc subOk : Pi(x: N, N) = idN0
""")
  assert qttSubOk.len == 1
  echo "ok: q0 ≤ ω subsumption in conversion (#84)"
  # The reverse direction stays rejected: an unrestricted function is not
  # usable where an erasing one is expected.
  expectElabErr("""
postulate(N, Univ)
postulate(idNW, Pi(x: N, N))
proc revMismatch : Pi(0 x: N, N) = idNW
""", "quantity mismatch")
  echo "ok: Pi conversion rejects mismatched quantities (#66); q0 ≤ ω subsumed (#84)"

  # Quantity subsumption must not leak into a contravariant function domain.
  expectElabErr("""
postulate(N, Univ)
postulate(n0, N)
proc takesLinearFunction (f : Pi(1 x: N, N)) : N = f n0
proc domainVariance : Pi(f: Pi(x: N, N), N) = takesLinearFunction
""", "quantity mismatch")
  echo "ok: quantity subsumption stays out of Pi domains (#371)"

  # --- Issue #66: application-site quantity enforcement ------------------
  # A linear variable must not be passed to an erased (q0) parameter: the
  # 0-binder cannot consume it, so it would be silently discarded. The
  # binder-side check (countVarUses = 1) cannot catch this.
  let qttErasedAppOk = elabCheck("""
postulate(N, Univ)
postulate(z0, Pi(0 x: N, N))
proc useErased (y : N) : N = z0 y
""")
  assert qttErasedAppOk.len == 1
  echo "ok: unrestricted var into erased parameter accepted (#66)"
  expectElabErr("""
postulate(N, Univ)
postulate(z0, Pi(0 x: N, N))
proc badDrop (1 y : N) : N = z0 y
""", "silently discarded")
  expectElabErr("""
postulate(N, Univ)
proc badDrop2 (1 y : N) (z : N) : N = (lam(0 w: N) => z) y
""", "silently discarded")
  echo "ok: linear var into erased parameter rejected (#66)"

  # --- Issue #66: quantity polymorphism ----------------------------------
  # Surface `(q x : A)` binds a quantity variable, solved at the binding
  # lambda from the bound variable's use count: 0 -> q0, 1 -> q1, 2+ ->
  # qOmega. The core language only ever sees concrete quantities.
  let qttQVarDefs = elabCheck("""
postulate(N, Univ)
proc qid {A : Univ} (q x : A) : A =
  x
proc qconst {A : Univ} {B : Univ} (q x : A) (y : B) : A =
  x
proc qdup {A : Univ} (q x : A) : Sig(u: A, A) =
  (x, x)
proc qunused {A : Univ} (q x : A) : unitTy =
  unitv
""")
  assert qttQVarDefs.len == 4
  echo "ok: quantity variables solve from use count (#66)"
  # One variable shared by two binders must agree on the solution.
  expectElabErr("""
postulate(N, Univ)
proc qconf (q x : N) (q y : N) : Sig(u: N, N) =
  (x, (y, y))
""", "requires quantity")
  echo "ok: conflicting quantity-variable solutions rejected (#66)"
  # A variable used only as a q0 argument has no runtime use and can infer q0.
  let qttQVarErasedOnly = elabCheck("""
postulate(N, Univ)
postulate(z0, Pi(0 x: N, N))
proc erasedOnly (q y : N) : N = z0 y
""")
  assert qttQVarErasedOnly.len == 1 and
    qttQVarErasedOnly[0].tyTm.kind == tPi and
    qttQVarErasedOnly[0].tyTm.qty == q0
  echo "ok: qvar used only as erased argument infers q0 (#371)"
  let qttQVarDirectLambda = elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc erasedByLambda (q y : N) : N = (lam(x: N) => n0) y
""")
  assert qttQVarDirectLambda.len == 1 and
    qttQVarDirectLambda[0].tyTm.kind == tPi and
    qttQVarDirectLambda[0].tyTm.qty == q0
  echo "ok: direct lambda q0 arguments do not infer q1 (#371)"
  # But the same shape with 2+ uses solves to qOmega: discarding an
  # unrestricted variable is fine.
  let qttQVarOmegaDrop = elabCheck("""
postulate(N, Univ)
postulate(z0, Pi(0 x: N, N))
proc okQDrop (q y : N) : N = snd (z0 y, y)
""")
  assert qttQVarOmegaDrop.len == 1 and
    qttQVarOmegaDrop[0].tyTm.kind == tPi and
    qttQVarOmegaDrop[0].tyTm.qty == qOmega
  echo "ok: qty-var solved unrestricted into erased parameter accepted (#66)"

  # --- Issue #66: subject-side quantity tracking (Gamma |- t :^q A) ------
  # In checking mode the lambda's binder quantity is reconciled with the
  # expected Pi's *before* the body elaborates: a quantity variable is
  # solved from the expected type, an unannotated binder inherits it, and
  # an explicit mismatch is an error.
  let qttSubjDefs = elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc linId : Pi(1 x: N, N) = lam(1 x: N) => x
proc inheritLin : Pi(1 x: N, N) = lam(x: N) => x
proc qidLin : Pi(1 x: N, N) = lam(q x: N) => x
proc inheritErased : Pi(0 x: N, N) = lam(x: N) => n0
""")
  assert qttSubjDefs.len == 4
  echo "ok: checking-mode quantity reconciliation (#66)"
  # The documented gap: an explicitly linear lambda against an
  # unrestricted Pi is now rejected (was silently accepted).
  expectElabErr("""
postulate(N, Univ)
proc badQtyLam : Pi(x: N, N) = lam(1 x: N) => x
""", "does not match the expected quantity")
  # An inherited linear binder is still use-once: dropping it is an error.
  expectElabErr("""
postulate(N, Univ)
postulate(n0, N)
proc badInheritDrop : Pi(1 x: N, N) = lam(x: N) => n0
""", "not used")
  expectElabErr("""
postulate(N, Univ)
proc badInheritDup : Pi(1 x: N, Sig(u: N, N)) = lam(x: N) => (x, x)
""", "used 2 times")
  # A quantity variable solved from the expected type is enforced, not
  # re-solved: double use under a linear Pi is an error.
  expectElabErr("""
postulate(N, Univ)
proc qbadLinDup : Pi(1 x: N, Sig(u: N, N)) = lam(q x: N) => (x, x)
""", "used 2 times")
  # An inherited erased binder must not be used in term position.
  expectElabErr("""
postulate(N, Univ)
proc badInheritErased : Pi(0 x: N, N) = lam(x: N) => x
""", "erased variable 'x' used")
  # A variable shared by two binders must also agree with the expected
  # types it is checked against.
  expectElabErr("""
postulate(N, Univ)
postulate(n0, N)
proc qconfTy : N =
  let f : Pi(1 x: N, N) = lam(q x: N) => x in
  let g : Pi(x: N, N) = lam(q x: N) => x in
  f (g n0)
""", "requires quantity")
  echo "ok: checking-mode quantity mismatches rejected (#66)"

  # --- Issues #84/#371: quantity-first reconciliation -------------------
  # Unannotated binders parse to fresh quantity variables; in the
  # quantity-first order the body's every-path usage profile solves them
  # (0 -> q0, exactly once on every path -> q1, otherwise -> qOmega), and
  # the ascribed type is reconciled before the generic conversion check.
  # An unshared ascribed quantity variable (unannotated binder written only
  # in the ascribed type) is solved positionally from the inference.
  let q84Pos = elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc p (A : Univ) : Pi(x: A, N) = lam(x: A) => n0
""")
  let pTy = q84Pos[^1].tyTm
  assert pTy.kind == tPi and pTy.scope.bdy.kind == tPi
  assert pTy.scope.bdy.qty == q0
  echo "ok: unshared ascribed quantity variable solved positionally (#84)"
  # Ascribed qOmega never conflicts: `A -> B` desugars to an omega Pi, and
  # an inferred q0 widens to it after its use has been checked.
  discard elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc w (A : Univ) : N -> N = lam(x: N) => n0
""")
  echo "ok: inferred q0 widens to ascribed qOmega (#84)"
  # Plain inference: unused binders infer q0, exactly-once binders q1,
  # and other usage profiles qOmega.
  let q84Inf = elabCheck("""
postulate(N, Univ)
postulate(n0, N)
proc k (A : Univ) (x : A) : N = n0
proc u (A : Univ) (x : A) : A = x
""")
  let kTy = q84Inf[^2].tyTm
  assert kTy.kind == tPi and kTy.qty == q0
  assert kTy.scope.bdy.kind == tPi and kTy.scope.bdy.qty == q0
  let uTy = q84Inf[^1].tyTm
  assert uTy.kind == tPi and uTy.qty == q0
  assert uTy.scope.bdy.kind == tPi and uTy.scope.bdy.qty == q1
  echo "ok: unannotated binders infer 0, 1, or omega from usage (#371)"
  # An explicit ascribed 0/1 disagreeing with the inference is an error
  # naming the binder and the usage sites that forced the inference.
  expectElabErr("""
postulate(N, Univ)
proc h2 (A : Univ) : Pi(0 x: A, A) = lam(x: A) => x
""", "quantity mismatch for binder 'x'")
  expectElabErr("""
postulate(N, Univ)
proc h2 (A : Univ) : Pi(0 x: A, A) = lam(x: A) => x
""", "the body uses 'x' 1 time(s) at line 2")
  expectElabErr("""
postulate(N, Univ)
postulate(n0, N)
proc g2 (A : Univ) : Pi(1 x: A, N) = lam(x: A) => n0
""", "the body never uses 'x', inferring quantity q0")
  discard elabCheck("""
postulate(N, Univ)
proc g (A : Univ) : Pi(1 x: A, A) = lam(x: A) => x
""")
  echo "ok: explicit quantity conflicts name the binder and use sites (#84)"

  # --- Experiment 41: conversion cache as a scoped handler ---------
  # The Experiment 10 cache is no longer a global switch: it is probed
  # only when cacheConvHandler is installed for a dynamic extent.
  # Elaborate a Vec-heavy corpus with and without the handler and check
  # identical results; wall-clock is reported for both.
  let vecCorpus = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
def(vappend, Pi{A : Univ, Pi{m : Nat, Pi{n : Nat, Vec A m -> Vec A n -> Vec A (add m n)}}}):
  clause([nil, ys], ys)
  clause([cons(k, x, xs), ys], cons A (add k n) x (vappend xs ys))
proc v1 : Vec Nat (suc (suc zero)) =
  vappend (cons Nat zero zero (nil Nat)) (cons Nat zero zero (nil Nat))
proc v2 : Vec Nat (suc (suc zero)) =
  vappend (cons Nat zero zero (nil Nat)) (cons Nat zero zero (nil Nat))
proc v3 : Vec Nat (suc (suc (suc (suc zero)))) =
  vappend v1 v2
proc v4 : Vec Nat (suc (suc (suc (suc zero)))) =
  vappend v1 v2
"""
  let tCache0 = cpuTime()
  let noCacheDefs = elabCheck(vecCorpus)
  let tCache1 = cpuTime()
  let cacheDefs = elabCheck(vecCorpus, @[cacheConvHandler()])
  let tCache2 = cpuTime()
  assert noCacheDefs.len == cacheDefs.len
  for i in 0 ..< noCacheDefs.len:
    assert noCacheDefs[i].name == cacheDefs[i].name,
      "cache handler changed declaration names"
  # Note: elaborated terms are alpha-equivalent but not string-identical:
  # a cache hit skips NbE, which skips freshPara calls, so later fresh
  # IDs are numbered differently. Accept/reject is identical, which is
  # the criterion that matters.
  echo "ok: cache handler identical results (" & $cacheDefs.len & " decls); " &
    "default=" & formatFloat(tCache1 - tCache0, ffDecimal, 3) & "s " &
    "cache=" & formatFloat(tCache2 - tCache1, ffDecimal, 3) & "s"
  # Issue #4: honest cache measurement — report probes/hits/hit-rate so
  # the wall-clock numbers above can be interpreted (a 1.0x with 0 hits
  # and a 1.0x with 90% hits are very different findings).
  let (cachedDefs2, cachedMs) = elabCheckState(vecCorpus, @[cacheConvHandler()])
  assert cachedDefs2.len == cacheDefs.len
  let probes = cachedMs.convCacheProbes
  let hits = cachedMs.convCacheHits
  let hitRate = if probes > 0: 100.0 * hits.float / probes.float else: 0.0
  echo "cache stats: probes=" & $probes & " hits=" & $hits &
    " hit-rate=" & formatFloat(hitRate, ffDecimal, 1) & "%"

  # --- Experiment 41: Nat arithmetic as a scoped decision procedure --
  # `by arith` installs natArithHandler for the dynamic extent of the
  # tactic and the inferred-vs-expected check. It discharges open goals
  # the default conversion cannot: the eliminator is stuck on the
  # neutral first argument, while the handler normalizes linear
  # polynomials.
  # --- Issue #45: natArithHandler returns evidence, extends no trust ----
  # The four synthesized lemmas verify with the bare core at handler
  # construction (no handlers installed — no circularity with `by arith`).
  block:
    var drv = initModuleDriver()
    discard drv.elabDeclsDir(parseProgram("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
"""), ".", "<lemma-test>")
    # NB: use drv.supply, not a fresh Supply(): the core allocates
    # freshPara ids from the supply counter, and a fresh counter restarts
    # at 0, colliding with the global refIds this driver allocated.
    let lem = buildArithLemmas(drv.globals, drv.supply)
    assert lem.ok, "lemma synthesis failed: " & lem.failReason
    echo "ok: arith lemmas synthesize and check with the bare core"
  let (arithDefs, arithMs) = elabCheckState("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
proc addSucRight (n : Nat) (m : Nat)
    : Eq Nat (add n (suc m)) (suc (add n m)) =
  byTac(arith)
proc addZeroRight (n : Nat) : Eq Nat (add n zero) n =
  byTac(arith)
proc addComm (n : Nat) (m : Nat) : Eq Nat (add n m) (add m n) =
  byTac(arith)
proc addAssoc (a : Nat) (b : Nat) (c : Nat)
    : Eq Nat (add a (add b c)) (add (add a b) c) =
  byTac(arith)
""")
  assert arithDefs.len == 5
  assert arithMs.extDischarges == 0,
    "by arith must not extend trust: evidence discharge leaves extDischarges at 0"
  echo "ok: arith handler discharges open Nat goals with validated evidence"
  # The same open goal fails with the default `refl` tactic — the gap is
  # real — and a false goal still fails under `by arith` (no overreach).
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
proc bad (n : Nat) (m : Nat) : Eq Nat (add n (suc m)) (suc (add n m)) =
  byTac(refl)
""", "not convertible")
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
proc bad : Eq Nat zero (suc zero) =
  byTac(arith)
""", "not convertible")
  echo "ok: arith handler is scoped (default still rejects; false goals rejected)"

  # --- Issue #45: evidence-returning handlers ---------------------------
  # A mock handler returning `refl`-evidence for one closed goal, built
  # against a ModuleDriver's globals so refIds line up with the elaborated
  # goal. Positive: the evidence validates with the bare core, the
  # definition elaborates, and extDischarges stays 0 (trust not extended —
  # the bare-core re-check in elabDefDecl stays in force). Negative:
  # bogus evidence for a false goal is rejected with a located error.
  let evPrelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Eq, [A: Univ, x: A], A -> Univ) where
| refl : Eq A x x
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
"""
  proc mockEvHandler(g: Globals, bogus: bool, fired: ref bool): ConvHandler =
    ## Fires on one closed goal only (shape-matched by refId):
    ## good mode: `add zero zero === zero` with `refl Nat zero` evidence
    ## (valid: `add zero zero` unfolds definitionally to `zero`);
    ## bogus mode: `zero === suc zero` with `refl Nat zero` evidence
    ## (invalid: the core must reject it).
    let zeroId = g["zero"].tm.refId
    let sucId = g["suc"].tm.refId
    let addId = g["add"].tm.refId
    let natT = g["Nat"].tm
    let reflT = g["refl"].tm
    let zeroT = g["zero"].tm
    let decide: ConvDecide =
      proc(ms: var MetaStore, s: var Supply, a, b: Term, loc: Loc,
           ctxLen: int, goalTy: Term): ConvResult {.closure.} =
        let (ha, aa) = spineOf(a)
        let isAddZeroZero =
          ha.kind == tR and ha.refId == addId and aa.len == 2 and
          aa[0].kind == tR and aa[0].refId == zeroId and
          aa[1].kind == tR and aa[1].refId == zeroId and
          b.kind == tR and b.refId == zeroId
        let isZeroSucZero =
          a.kind == tR and a.refId == zeroId and
          b.kind == tApp and b.fn.kind == tR and b.fn.refId == sucId and
          b.arg.kind == tR and b.arg.refId == zeroId
        if not bogus and isAddZeroZero:
          fired[] = true
          ConvResult(verdict: cvDischargedEv,
                     evidence: tmApp(tmApp(reflT, natT), zeroT))
        elif bogus and isZeroSucZero:
          fired[] = true
          ConvResult(verdict: cvDischargedEv,
                     evidence: tmApp(tmApp(reflT, natT), zeroT))
        else:
          ConvResult(verdict: cvDeclined)
    ConvHandler(decide: decide, coreValid: false)
  var evDrv = initModuleDriver()
  discard evDrv.elabDeclsDir(parseProgram(evPrelude), ".", "<ev-test>")
  var evFired = new(bool)
  evDrv.ms.convHandlers.add(mockEvHandler(evDrv.globals, false, evFired))
  let evDefs = evDrv.elabDeclsDir(parseProgram(
    "proc evOk : Eq Nat (add zero zero) zero =\n  byTac(refl)\n"), ".", "<ev-test>")
  assert evDefs.len == 1
  assert evFired[], "mock evidence handler never fired on the positive goal"
  assert evDrv.ms.extDischarges == 0,
    "evidence discharge must not extend trust"
  echo "ok: evidence-returning discharge validated by the bare core"
  var badDrv = initModuleDriver()
  discard badDrv.elabDeclsDir(parseProgram(evPrelude), ".", "<ev-test>")
  var badFired = new(bool)
  badDrv.ms.convHandlers.add(mockEvHandler(badDrv.globals, true, badFired))
  try:
    discard badDrv.elabDeclsDir(parseProgram(
      "proc evBad : Eq Nat zero (suc zero) =\n  byTac(refl)\n"), ".", "<ev-test>")
    assert false, "expected ElabError for bogus evidence"
  except ElabError as e:
    assert "evidence rejected" in e.msg, "missing 'evidence rejected' in: " & e.msg
  echo "ok: bogus handler evidence rejected by the core"

  # --- Issue #32: clause-style definitions ---------------------------
  let clauseDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat

data(Bool, Univ) where
| true : Bool
| false : Bool

def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))

def(not, Bool -> Bool):
  clause([true], false)
  clause([false], true)

def(isEven, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], not (isEven n))

proc two : Nat = suc (suc zero)
proc four : Nat = add two two
""")
  assert clauseDefs.len == 5
  echo "ok: clause-style defs (add, not, isEven) elaborate"
  # Verify add computes: add two two = 4
  let fourTm = clauseDefs[4].tmTm
  let fourV = eval(fourTm, @[])
  let twoTm2 = clauseDefs[3].tmTm
  let sucId2 = twoTm2.fn.refId
  proc sucDepth2(v: Value): int =
    if v.whnfKind == wRef and v.whnfRefId == sucId2 and v.whnfSpineLen == 1:
      1 + sucDepth2(v.whnfSpineArg(0))
    elif v.whnfKind == wRef and v.whnfSpineLen == 0:
      0
    else: -1000
  assert sucDepth2(fourV) == 4, "clause-defined add should compute 2+2=4"
  echo "ok: clause-defined add computes (add two two = 4)"
  # Regression: `->` types give every binder the name `_`; the clause
  # compiler must not resolve all of them to the innermost one
  # (add two three was silently computing add three three = 6).
  let add23Defs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
proc two : Nat = suc (suc zero)
proc three : Nat = suc (suc (suc zero))
proc five : Nat = add two three
""")
  let fiveV = eval(add23Defs[3].tmTm, @[])
  let twoTm3 = add23Defs[1].tmTm
  let sucId3 = twoTm3.fn.refId
  proc sucDepth3(v: Value): int =
    if v.whnfKind == wRef and v.whnfRefId == sucId3 and v.whnfSpineLen == 1:
      1 + sucDepth3(v.whnfSpineArg(0))
    elif v.whnfKind == wRef and v.whnfSpineLen == 0:
      0
    else: -1000
  assert sucDepth3(fiveV) == 5, "add two three should be 5"
  echo "ok: clause-defined add distinguishes its arguments (add 2 3 = 5)"

  # Coverage error
  try:
    discard elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(bad, Nat -> Nat):
  clause([zero], zero)
""")
    assert false, "should have raised coverage error"
  except ElabError as e:
    assert "missing case for constructor 'suc'" in e.msg
    echo "ok: missing coverage is a located error"

  # Overlap error
  try:
    discard elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(bad, Nat -> Nat):
  clause([zero], zero)
  clause([zero], zero)
  clause([suc(n)], n)
""")
    assert false, "should have raised overlap error"
  except ElabError as e:
    assert "overlapping clauses" in e.msg
    echo "ok: overlapping clauses are a located error"

  # --- Issue #80: impossible clauses ----------------------------------
  # noConfusionConflictPre unit checks (surface-level rigid conflicts).
  var ctd80 = initTable[string, string]()
  ctd80["zero"] = "Nat"; ctd80["suc"] = "Nat"
  ctd80["nil"] = "Vec"; ctd80["cons"] = "Vec"
  let pz80 = mkVar("zero")
  let psn80 = mkApp(mkVar("suc"), mkVar("n"))
  let pssz80 = mkApp(mkVar("suc"), mkApp(mkVar("suc"), mkVar("zero")))
  let noBound80 = initHashSet[string]()
  let nc1 = noConfusionConflictPre(pz80, psn80, ctd80, noBound80)
  assert nc1.bad and "noConfusion" in nc1.reason, nc1.reason
  assert "'zero' and 'suc'" in nc1.reason, nc1.reason
  assert noConfusionConflictPre(psn80, pz80, ctd80, noBound80).bad  # symmetric
  # injectivity descent: suc (suc zero) vs suc n is fine (n opaque),
  # but suc (suc zero) vs suc zero finds zero-vs-suc under the spine
  assert not noConfusionConflictPre(pssz80, psn80, ctd80, noBound80).bad
  assert noConfusionConflictPre(pssz80,
    mkApp(mkVar("suc"), mkVar("zero")), ctd80, noBound80).bad
  # non-constructor heads and cross-datatype pairs never fire
  assert not noConfusionConflictPre(mkVar("n"), psn80, ctd80, noBound80).bad
  assert not noConfusionConflictPre(mkApp(mkVar("add"), mkVar("n")),
                                   pz80, ctd80, noBound80).bad
  assert not noConfusionConflictPre(pz80, mkVar("nil"), ctd80, noBound80).bad
  # shadowing: a bound variable named like a constructor is not one
  var shadow80 = initHashSet[string]()
  shadow80.incl("suc")
  assert not noConfusionConflictPre(pz80, mkVar("suc"), ctd80, shadow80).bad
  echo "ok: noConfusionConflictPre unit checks"
  # An impossible clause through method checking: the nil branch must
  # produce Vec Nat (suc zero) but `nil Nat : Vec Nat zero` — the
  # downstream unification failure is now a named noConfusion.
  try:
    discard elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
def(badHead, Pi{n : Nat, Vec Nat n -> Vec Nat (suc n)}):
  clause([nil], nil Nat)
  clause([cons(k, x, xs)], cons Nat (suc (suc k)) x (badHead xs))
""")
    assert false, "should have raised noConfusion error"
  except ElabError as e:
    assert "noConfusion" in e.msg, e.msg
    echo "ok: impossible clause fails with named noConfusion"
  # A unification-time noConfusion: the implicit {m} is still a
  # metavariable when `Vec Nat zero` meets `Vec Nat (suc ?m)`, so the
  # conflict goes through unify's rigid-rigid case with the named reason.
  try:
    discard elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
proc k {m : Nat} (x : Vec Nat (suc m)) : Nat = zero
proc bad : Nat = k (nil Nat)
""")
    assert false, "should have raised noConfusion error"
  except ElabError as e:
    assert "noConfusion" in e.msg, e.msg
    echo "ok: unify surfaces named noConfusion through elaboration"
  # ...while a solvable implicit still solves (?m := zero).
  let impDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
proc k {m : Nat} (x : Vec Nat (suc m)) : Nat = zero
proc good : Nat = k (cons Nat zero zero (nil Nat))
""")
  assert impDefs.len == 2
  echo "ok: solvable implicit index still solves"

  # --- Issue #32: indexed patterns ------------------------------------
  # vappend over Vec: the scrutinee's index is refined per constructor
  # (nil: m := zero, cons: m := suc k); the motive abstracts over the index.
  let vappendDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
def(vappend, Pi{A : Univ, Pi{m : Nat, Pi{n : Nat, Vec A m -> Vec A n -> Vec A (add m n)}}}):
  clause([nil, ys], ys)
  clause([cons(k, x, xs), ys], cons A (add k n) x (vappend xs ys))
proc v123 : Vec Nat (suc (suc (suc zero))) =
  vappend (cons Nat zero zero (nil Nat))
          (cons Nat (suc zero) (suc zero) (cons Nat zero zero (nil Nat)))
""")
  assert vappendDefs.len == 3
  echo "ok: indexed clause defs (vappend) elaborate"
  # vappend [0] [1,0] : Vec Nat 3 — must compute to [0,1,0].
  # cons spine: [A, n, x, xs]; nil spine: [A].
  let v123V = eval(vappendDefs[2].tmTm, @[])
  proc vecElems(v: Value): seq[int] =
    if v.whnfKind == wRef and v.whnfSpineLen == 4:
      let x = v.whnfSpineArg(2)
      var d = 0
      var xv = x
      while xv.whnfKind == wRef and xv.whnfSpineLen == 1:
        inc d
        xv = xv.whnfSpineArg(0)
      assert xv.whnfKind == wRef and xv.whnfSpineLen == 0, "vec elem not a Nat lit"
      @[d] & vecElems(v.whnfSpineArg(3))
    elif v.whnfKind == wRef and v.whnfSpineLen == 1:
      @[]
    else:
      assert false, "vappend result not a Vec value"
      @[]
  assert vecElems(v123V) == @[0, 1, 0], "vappend [0] [1,0] should be [0,1,0]"
  echo "ok: clause-defined vappend computes ([0] ++ [1,0] = [0,1,0])"
  # Index refinement is real: a RHS with the wrong index is rejected
  # (here over Vec Nat so the element typechecks and only the index is wrong)
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
def(badAppend, Pi{m : Nat, Pi{n : Nat, Vec Nat m -> Vec Nat n -> Vec Nat (add m n)}}):
  clause([nil, ys], cons Nat n zero ys)
  clause([cons(k, x, xs), ys], cons Nat (add k n) x (badAppend xs ys))
""", "not convertible")
  # Pattern variable shadowing a telescope binder is a located error
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Vec, [A: Univ], Nat -> Univ) where
| nil : Vec A zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (suc n)
def(badShadow, Pi{A : Univ, Pi{m : Nat, Pi{n : Nat, Vec A m -> Vec A n -> Vec A n}}}):
  clause([nil, ys], ys)
  clause([cons(n, x, xs), ys], ys)
""", "shadows argument")

  # --- Issue #78: catch-all (variable/wildcard) first patterns --------
  # A variable/wildcard first pattern covers every constructor not matched
  # by an earlier clause; a variable pattern stands for the scrutinee.
  let catchAllDefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| true : Bool
| false : Bool
def(isZeroV, Nat -> Bool):
  clause([zero], true)
  clause([m], false)
def(constT, Nat -> Bool):
  clause([_], true)
def(idNat, Nat -> Nat):
  clause([x], x)
proc t1 : Bool = isZeroV zero
proc t2 : Bool = isZeroV (suc zero)
proc t3 : Nat = idNat (suc zero)
proc t4 : Bool = constT (suc (suc zero))
proc tru : Bool = true
proc fls : Bool = false
proc one : Nat = suc zero
""")
  proc findDef(nm: string): ElabDef =
    for d in catchAllDefs:
      if d.name == nm: return d
    assert false, "missing def " & nm
  let truId = eval(findDef("tru").tmTm, @[]).whnfRefId
  let flsId = eval(findDef("fls").tmTm, @[]).whnfRefId
  assert eval(findDef("t1").tmTm, @[]).whnfRefId == truId,
    "isZeroV zero should reduce to true"
  assert eval(findDef("t2").tmTm, @[]).whnfRefId == flsId,
    "isZeroV (suc zero) should reduce to false"
  assert eval(findDef("t4").tmTm, @[]).whnfRefId == truId,
    "constT (suc (suc zero)) should reduce to true"
  let t3v = eval(findDef("t3").tmTm, @[])
  let onev = eval(findDef("one").tmTm, @[])
  assert t3v.whnfKind == wRef and onev.whnfKind == wRef and
    t3v.whnfRefId == onev.whnfRefId and
    t3v.whnfSpineLen == onev.whnfSpineLen,
    "idNat (suc zero) should reduce to suc zero"
  echo "ok: catch-all first patterns elaborate and compute (issue #78)"
  # A clause after a catch-all covers nothing new
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| true : Bool
| false : Bool
def(bad, Nat -> Bool):
  clause([_], true)
  clause([zero], false)
""", "already covered")
  # A catch-all after full coverage is redundant
  expectElabErr("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| true : Bool
| false : Bool
def(bad, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], false)
  clause([_], true)
""", "redundant clause")

  # --- Issue #36: termination checking (structural recursion) --------
  # Corpus: terminating definitions accepted, non-terminating rejected.
  var termAccepted = 0
  var termRejected = 0
  template acc36(name, src: string) =
    try:
      discard elabCheck(src)
      inc termAccepted
    except ElabError as e:
      assert false, "termination corpus: " & name & " should be accepted: " & e.msg
  template rej36(name, src: string) =
    try:
      discard elabCheck(src)
      assert false, "termination corpus: " & name & " should be rejected"
    except ElabError:
      inc termRejected
  acc36("data Nat", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
""")
  acc36("clause add", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
""")
  acc36("clause double", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(double, Nat -> Nat):
  clause([zero], zero)
  clause([suc(n)], suc (suc (double n)))
""")
  acc36("clause pred", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(pred, Nat -> Nat):
  clause([zero], zero)
  clause([suc(n)], n)
""")
  acc36("clause mult", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(add, Nat -> Nat -> Nat):
  clause([zero, n], n)
  clause([suc(m), n], suc (add m n))
def(mult, Nat -> Nat -> Nat):
  clause([zero, n], zero)
  clause([suc(m), n], add n (mult m n))
""")
  acc36("clause isEven", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| true : Bool
| false : Bool
def(not, Bool -> Bool):
  clause([true], false)
  clause([false], true)
def(isEven, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], not (isEven n))
""")
  acc36("data Bool", """
data(Bool, Univ) where
| true : Bool
| false : Bool
""")
  acc36("manual structural red", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(dblElim, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(dblElim C z s zero, z)
red(dblElim C z s (suc n), s n (dblElim C z s n))
""")
  acc36("clause idNat", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(idNat, Nat -> Nat):
  clause([zero], zero)
  clause([suc(n)], suc (idNat n))
""")
  acc36("data List", """
data(List, [A: Univ], Univ) where
| nil : List A
| cons (x : A) (xs : List A) : List A
""")
  rej36("growing red rule", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(bad1, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(bad1 C z s (suc n), bad1 C z s (suc (suc n)))
""")
  rej36("self-loop red rule", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(bad2, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(bad2 C z s (suc n), bad2 C z s (suc n))
""")
  rej36("base-case loop", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(bad3, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(bad3 C z s zero, bad3 C z s zero)
""")
  rej36("non-subterm var", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(bad4, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(bad4 C z s (suc n), bad4 C z s zero)
""")
  # Note: bad4's RHS applies bad4 to `zero`, which is not a variable at all,
  # let alone a subterm. The check requires a variable from smallerVars.
  rej36("growing call under step arg", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
elim(bad5, Pi(C: Nat -> Univ, C(zero) -> Pi(n: Nat, C(n) -> C(suc(n))) -> Pi(n: Nat, C(n))))
red(bad5 C z s (suc n), s n (bad5 C z s (suc (suc n))))
""")
  # bad5 exercises the nested-spine traversal: the recursive call sits
  # inside the step argument and the scrutinee grows, so it is rejected.
  rej36("clause-level growing scrutinee", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(badc, Nat -> Nat):
  clause([zero], zero)
  clause([suc(n)], badc (suc (suc n)))
""")
  # Clause-level: self-call on a constructed value, not a pattern subterm.
  rej36("clause-level self-loop", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(loopc, Nat -> Nat):
  clause([zero], zero)
  clause([suc(n)], loopc (suc n))
""")
  # Clause-level: self-call on the original scrutinee pattern.
  rej36("clause-level call on unrelated arg", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
def(badm, Nat -> Nat -> Nat):
  clause([zero, m], m)
  clause([suc(n), m], badm m n)
""")
  # Clause-level: recursive call with the scrutinee in a non-scrutinee
  # position (m, not n). Must be rejected, not silently mis-rewritten.
  assert termAccepted >= 10, "need >= 10 accepted, got " & $termAccepted
  assert termRejected >= 5, "need >= 5 rejected, got " & $termRejected
  echo "ok: termination corpus (", termAccepted, " accepted, ",
    termRejected, " rejected)"

  # --- Issue #42: mutual termination (size-change) ----------------------
  # Corpus: terminating mutual blocks accepted (and compute), looping ones
  # rejected with a named cycle. Uses the same acc/rej template style.
  let mutStart = cpuTime()
  var mutAccepted = 0
  var mutRejected = 0
  template acc42(name, src: string) =
    try:
      discard elabCheck(src)
      inc mutAccepted
    except ElabError as e:
      assert false, "mutual corpus: " & name & " should be accepted: " & e.msg
  template rej42(name, src: string, frag: string) =
    try:
      discard elabCheck(src)
      assert false, "mutual corpus: " & name & " should be rejected"
    except ElabError as e:
      if frag.len > 0:
        assert frag in e.msg, "mutual corpus: " & name &
          " rejected without naming the cycle: " & e.msg
      inc mutRejected
  let natBoolPre = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| true : Bool
| false : Bool
"""
  acc42("mutual even/odd", natBoolPre & """
mutual
def(even, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], odd n)
def(odd, Nat -> Bool):
  clause([zero], false)
  clause([suc(n)], even n)
""")
  acc42("mutual even/odd computes", natBoolPre & """
mutual
def(even, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], odd n)
def(odd, Nat -> Bool):
  clause([zero], false)
  clause([suc(n)], even n)
proc four : Nat = suc (suc (suc (suc zero)))
proc testEven : Bool = even four
proc testOdd : Bool = odd four
""")
  # even 4 / odd 4 must evaluate (knot-tying is sound)
  block:
    let st42 = elabCheckState(natBoolPre & """
mutual
def(even, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], odd n)
def(odd, Nat -> Bool):
  clause([zero], false)
  clause([suc(n)], even n)
proc testEven : Bool = even (suc (suc (suc (suc zero))))
proc testOdd : Bool = odd (suc (suc (suc (suc zero))))
""")
    var gotEven, gotOdd = ""
    for d in st42.defs:
      if d.name == "testEven" or d.name == "testOdd":
        let v = eval(d.tmTm, @[])
        let nm = if v.whnf.kind == wRef: st42.ms.refNames.getOrDefault(whnfRefId(v), "?")
                 else: $v.whnf.kind
        if d.name == "testEven": gotEven = nm else: gotOdd = nm
    assert gotEven == "true", "even 4 should be true, got " & gotEven
    assert gotOdd == "false", "odd 4 should be false, got " & gotOdd
    inc mutAccepted
  acc42("one direction decreases, other passes through", natBoolPre & """
mutual
def(a, Nat -> Bool):
  clause([zero], true)
  clause([suc(m)], b m)
def(b, Nat -> Bool):
  clause([n], a n)
""")
  rej42("non-decreasing ping-pong", natBoolPre & """
mutual
def(ping, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], pong (suc (suc n)))
def(pong, Nat -> Bool):
  clause([zero], false)
  clause([suc(m)], ping (suc (suc m)))
""", "ping -> pong -> ping")
  rej42("decrease-then-constant loop (SCT soundness)", natBoolPre & """
mutual
def(f, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], g n)
def(g, Nat -> Bool):
  clause([zero], false)
  clause([suc(m)], f (suc (suc zero)))
""", "f -> g -> f")
  rej42("self-loop in mutual block (caught by #36 check)", natBoolPre & """
mutual
def(loop, Nat -> Bool):
  clause([zero], true)
  clause([suc(n)], loop (suc (suc n)))
def(ok, Nat -> Bool):
  clause([zero], true)
  clause([suc(k)], ok k)
""", "")
  assert mutAccepted >= 4, "need >= 4 accepted, got " & $mutAccepted
  assert mutRejected >= 3, "need >= 3 rejected, got " & $mutRejected
  echo "ok: mutual termination corpus (", mutAccepted, " accepted, ",
    mutRejected, " rejected) in ", formatFloat(cpuTime() - mutStart, ffDecimal, 3), "s"

  # --- Issue #49: multi-file programs via `import` ---------------------------
  let modDir = getTempDir() / "eponym_import_test"
  createDir(modDir)
  writeFile(modDir / "mynat.ep", """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
proc two : Nat = suc (suc zero)
""")
  writeFile(modDir / "mybool.ep", """
import "mynat.ep"
data(Bool, Univ) where
| true : Bool
| false : Bool
proc twoIsNat : Nat = two
""")
  writeFile(modDir / "client.ep", """
import "mybool.ep"
proc four : Nat = two
proc isTrue (b : Bool) : Bool = b
""")
  writeFile(modDir / "cyc1.ep", "import \"cyc2.ep\"\nproc a : Nat = zero\n")
  writeFile(modDir / "cyc2.ep", "import \"cyc1.ep\"\nproc b : Nat = zero\n")
  writeFile(modDir / "missing.ep", "import \"nope.ep\"\n")

  # Basic: transitive imports, unqualified names in scope.
  var drv = initModuleDriver()
  let clientDefs = drv.elabFile(modDir / "client.ep")
  assert clientDefs.len == 2, "client declares four + isTrue"
  assert "two" in drv.globals and "Bool" in drv.globals and
    "twoIsNat" in drv.globals, "imported names visible unqualified"
  # elabCheckFile convenience entry point.
  let cfDefs = elabCheckFile(modDir / "client.ep")
  assert cfDefs.len == 2

  # Diamond: b and c both import d; d elaborates once.
  writeFile(modDir / "d.ep", "import \"mynat.ep\"\nproc d0 : Nat = zero\n")
  writeFile(modDir / "b.ep", "import \"d.ep\"\nimport \"mynat.ep\"\nproc b0 : Nat = d0\n")
  writeFile(modDir / "c.ep", "import \"d.ep\"\nimport \"mynat.ep\"\nproc c0 : Nat = d0\n")
  writeFile(modDir / "a.ep", "import \"b.ep\"\nimport \"c.ep\"\nproc a0 : Nat = b0\n")
  var drv2 = initModuleDriver()
  discard drv2.elabFile(modDir / "a.ep")
  assert drv2.elabCount[expandFilename(modDir / "d.ep")] == 1,
    "diamond import elaborates d.ep once"

  # Cycle: located error naming the files in the cycle.
  var drv3 = initModuleDriver()
  try:
    discard drv3.elabFile(modDir / "cyc1.ep")
    assert false, "cycle should have raised"
  except ElabError as e:
    assert "import cycle detected" in e.msg, e.msg
    assert "cyc1.ep" in e.msg and "cyc2.ep" in e.msg, e.msg

  # Missing file: located error with the importing chain.
  var drv4 = initModuleDriver()
  try:
    discard drv4.elabFile(modDir / "missing.ep")
    assert false, "missing import should have raised"
  except ElabError as e:
    assert "file not found" in e.msg, e.msg
    assert "nope.ep" in e.msg and "missing.ep" in e.msg, e.msg

  # Content-hash cache: re-elaborating the client on the same driver
  # skips the unchanged library files (elabCount frozen); wall-clock
  # of the second run is small.
  let t1 = cpuTime()
  var drv5 = initModuleDriver()
  discard drv5.elabFile(modDir / "client.ep")
  let tFirst = cpuTime() - t1
  let counts1 = drv5.elabCount
  let t2 = cpuTime()
  discard drv5.elabFile(modDir / "client.ep")
  let tSecond = cpuTime() - t2
  for k, v in counts1:
    assert drv5.elabCount[k] == v, "cache: " & k & " re-elaborated"
  echo "ok: import cache (first ", tFirst.formatFloat(ffDecimal, 3), "s, ",
    "cached ", tSecond.formatFloat(ffDecimal, 3), "s)"

  # elabCheck (string context) rejects import decls with a clear error.
  try:
    discard elabCheck("import \"x.ep\"\nproc p : Nat = zero\n")
    assert false, "string-context import should have raised"
  except ElabError as e:
    assert "elabCheckFile" in e.msg, e.msg

  removeDir(modDir)
  echo "ok: multi-file import (basic, diamond, cycle, missing, cache)"

  # --- Issue #37, step 4: record-aware pretty-printing -----------------------
  # An iterated Sigma whose binder names and unit tail match a registered
  # record prints as `R{f: T, ...}`, never as raw `Si` nesting.
  let rstate = elabCheckState("""
postulate(Nat, Univ)
postulate(zero, Nat)
postulate(Vec, Nat -> Univ -> Univ)
record(Point):
| x : Nat
| y : Nat
record(DepR):
| n : Nat
| v : Vec n Nat
proc asSig : Univ =
  Sig(x: Nat, Sig(y: Nat, unitTy))
proc asSigDep : Univ =
  Sig(n: Nat, Sig(v: Vec n Nat, unitTy))
proc asSigOther : Univ =
  Sig(u: Nat, Sig(v: Nat, unitTy))
""")
  proc findDef(ds: seq[ElabDef], name: string): ElabDef =
    for d in ds:
      if d.name == name: return d
    assert false, "def not found: " & name
  proc prettyRec(t: Term): string =
    prettyTerm(zonk(rstate.ms, t), @[], rstate.ms.refNames,
               rstate.ms.recordFields)
  let pPoint = prettyRec(findDef(rstate.defs, "asSig").tmTm)
  assert pPoint == "Point{x: Nat, y: Nat}", "got: " & pPoint
  echo "ok: record skeleton prints with field names: ", pPoint
  let pDep = prettyRec(findDef(rstate.defs, "asSigDep").tmTm)
  assert pDep == "DepR{n: Nat, v: (Vec n Nat)}", "got: " & pDep
  echo "ok: dependent record fields print with names: ", pDep
  let pOther = prettyRec(findDef(rstate.defs, "asSigOther").tmTm)
  assert pOther.startsWith("Si("), "got: " & pOther
  assert "Point" notin pOther, "got: " & pOther
  echo "ok: non-matching Sigma still prints raw: ", pOther

  # --- Issue #52: level-annotated universes ---------------------------------
  # Surface syntax `Type l`, Pi/Sigma formation levels, and cumulativity.
  # Positive: three level-annotated programs check (a datatype at Univ,
  # polymorphic identity over Univ, a Pi whose formation level is
  # computed as the max of the domain/codomain levels). Cumulativity: a
  # `Univ` is accepted where `Type 1` is expected. Negative: `Univ`
  # is rejected where `Univ` is expected (its type is `Type 1`), and a
  # Pi at formation level 1 is rejected against `Univ`.
  let udefs = elabCheck("""
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
proc polyId (A : Univ) (x : A) : A =
  x
proc natArr : Univ =
  Nat -> Nat
proc typeZero : Type 1 =
  Univ
proc polyTy : Type 1 =
  Pi(A: Univ, A -> A)
""")
  assert udefs.len == 4  # data desugars to postulates; 4 procs
  echo "ok: #52 level-annotated corpus elaborates (Nat : Univ, polyId, Pi levels, cumulativity)"
  # The Pi `Pi(A: Univ, A -> A)` really lives at Type 1, not Univ:
  # its formation level is max(classifier(Univ) = 1, classifier(A -> A) = 0).
  expectElabErr("proc badPiTy : Univ =\n  Pi(A: Univ, A -> A)\n",
    "not convertible")
  echo "ok: #52 Pi formation level enforced (level-1 Pi rejected at Univ)"
  # `Univ : Type 1`, so it is rejected where `Univ` is expected.
  expectElabErr("proc badSelf : Univ =\n  Univ\n", "not convertible")
  echo "ok: #52 level violation rejected (Univ does not check against Univ)"
  # Anti-cumulativity direction: `Type 1` is not accepted where `Univ`
  # is expected.
  expectElabErr("proc badDown : Univ =\n  Type 1\n", "not convertible")
  echo "ok: #52 cumulativity is directional (Type 1 rejected at Univ)"
  # `Type` without a level is still an ordinary identifier.
  let uidef = elabCheck("""
postulate(Nat, Univ)
postulate(zero, Nat)
proc Type : Nat =
  zero
""")
  assert uidef.len == 1  # postulates yield no ElabDef; one proc
  echo "ok: #52 `Type` alone remains a plain identifier (contextual keyword)"
  # Explicit `Univ` programs continue to elaborate under the new syntax.
  let ulegacy = elabCheck("""
proc legacyId (A : Univ) (x : A) : A =
  x
""")
  assert ulegacy.len == 1
  echo "ok: #52 explicit Univ program elaborates"

  echo "--- all elaborator tests passed ---"
