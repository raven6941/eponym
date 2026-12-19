#===============================================================================
# eponym_init.nim -- ETT with an *initial* encoding (concrete first-order AST),
# for comparison with the finally-tagless eponym.nim.
#
# This follows Chapman, Altenkirch & McBride, "Epigram Reloaded" §§6.4-6.7 far
# more directly than eponym.nim does:
#   §6.4  Term is a datatype with de Bruijn indices (V Int); free variables
#         are R nodes carrying their type (and value, for definitions).
#   §6.6  Values glue syntax to weak-head normal forms; evaluation threads an
#         explicit environment. Scopes become host functions (Value -> Value).
#   §6.5  infer / synth / check work on closed terms: going under a binder
#         instantiates the scope with a fresh parameter (R node).
#   §6.7  areEqual is type-directed: proof-irrelevance for 1 and O,
#         eta for Pi/Sigma, structural comparison of neutral spines.
#
# Because terms are just records, there is no pretty-printing interpretation
# to write: `$` dumps the AST and that *is* the view.
#
# Simplifications vs the paper: fresh names come from a global counter rather
# than the Checking monad's root-name threading; the reference's cached info
# lives directly in the R node instead of a separate Reference table.
#===============================================================================

import sequtils
import tables
import hashes
import typetraits
import preterm  # for Quantity (Issue #64)
import abilities # Issue #177: operator pegs on tPi
import elab_prof  # Issue #55: phase timers

type
  Const* = enum cStar, cOne, cVoid, cZero   # ?  1  hi  O
  PrimOp* = enum opAdd, opSub, opMul  # primitive Int operations (Exp 11)
  TermKind* = enum
    tR, tV, tPi, tSi, tLam, tPair, tApp, tFst, tSnd, tAbsurd, tC, tLet,
    tMeta, tInt, tPrim, tNatLit, tNatSing, tType
    ## tType: a level-annotated universe `Type l` (Issue #52). The legacy
    ## `?` (tC cStar) keeps its Type-in-Type behaviour; `Type l` is the
    ## stratified hierarchy: `Type l : Type (l+1)`, Pi/Sigma formation
    ## takes max levels, and conversion is cumulative (`Type i <= Type j`
    ## for i <= j, applied directionally in `check`).
    ## tMeta: an elaborator metavariable (Experiment 3). The core never
    ## assigns or evaluates them: the elaborator zonks (substitutes all
    ## solutions) before calling check/infer, and every core operation
    ## raises on tMeta as a safety net if the invariant is violated.
    ## tPi/tSi/tLam carry `impl`: implicit-binder metadata written by
    ## the elaborator and preserved (but never interpreted) by the core.
    ## tInt: a primitive integer literal (Experiment 11).
    ## tPrim: a primitive Int operation (Experiment 11).
    ## tNatLit: a primitive Nat literal (Issue #93). Definitionally equal
    ##   to suc^n(zero); the elaborator always emits this form for numerals
    ##   (O(1) construction), and conversion expands literals when comparing
    ##   against hand-written suc-chains (see defaultConv in elab.nim).
    ## tNatSing: the singleton *type* of a Nat literal (Issue #74). The
    ##   literal n elaborates with inferred type tNatSing(n); the only
    ##   canonical inhabitant is tNatLit(n). tNatSing(n) is definitionally
    ##   equal only to itself; the one-directional widening tNatSing(n)
    ##   <: Nat lives in the elaborator's conversion (defaultConv), not in
    ##   the kernel's symmetric conversion.
  WhnfKind* = enum wRef, wPi, wSi, wLam, wLam0, wPair, wConst, wRed, wInt, wPrim,
                     wNatLit, wNatSing, wType, wHost
  ## wType: a level-annotated universe value `Type l` (Issue #52).
  ## wInt: a primitive integer value (Experiment 11).
  ## wNatLit: a primitive Nat literal value (Issue #93); definitionally
  ## suc^n(zero). Compared by int equality; hand-written suc-chains
  ## evaluate to wRef spines and are handled by the elaborator's
  ## literal-expansion fallback in defaultConv.
  ## wNatSing: a singleton Nat-literal *type* value (Issue #74); compared
  ## by int equality. Never unfolds; widening to Nat is elaborator-side.
  ## wPrim: a primitive operation (addInt, subInt, mulInt) accumulating
  ## args; fires when fully applied to wInt args (Experiment 11).
  ## A registered reduction rule (Experiment 4): an eliminator applied to
  ## `nargs` arguments (last = scrutinee) reduces according to `cases`
  ## when the scrutinee's head is a registered constructor. Each case maps
  ## a constructor refId to a contractum *template*: a Term in the context
  ## [elim args except scrutinee (nargs-1 vars), ctor args (m vars)].
  RedRule* = object
    nargs*: int
    cases*: Table[int, Term]
    caseArities*: Table[int, int]
    caseRecursiveFields*: Table[int, seq[int]]
    caseRecursiveSupported*: Table[int, bool]
    completeCases*: Table[int, bool]
    nParams*: int  # leading scrutinee spine args that are (already-bound)
                  # params, not fresh ctor vars (Experiment 5: data)
  ElimVKind* = enum eApp, eFst, eSnd, eAbsurd
  Scope* = object
    adv*: string   # display hint, as in the paper's Scope
    bdy*: Term
  Term* = ref object
    zonkStable*: bool
      ## Cache: subtree contains no metavariable, so zonk is the
      ## identity on it forever (set by unify.zonk; terms are otherwise
      ## immutable, and meta-freedom never becomes false).
    hashCache: Hash
    hashValid: bool
      ## Cache for hashTerm: structural fields never mutate after
      ## construction (refTyp/refVal fixups are not hashed).
    case kind*: TermKind
    of tR:
      refId*: int
      refTyp*: Value
      refIsDefn*: bool
      refVal*: Value
      qttGroundType*: bool
    of tV:
      idx*: int
    of tPi, tSi, tLam:
      dom*: Term
      scope*: Scope
      impl*: bool
      erased*: bool  # Experiment 9: QTT-lite 0-quantity (erased at runtime)
      qty*: Quantity # Issue #64: binder quantity (q0/q1/qOmega)
      peg*: Ability  # Issue #177: operator peg (tPi only; nil = []).
                     # The elaborator stamps the ambient ability here;
                     # the core ignores it (like impl/erased).
    of tMeta:
      metaId*: int
      metaSpine*: seq[Term]  # innermost-first; one entry per creation-var
    of tPair:
      pFst*, pSnd*: Term
      pScope*: Scope
    of tApp:
      fn*, arg*: Term
    of tFst, tSnd, tAbsurd:
      sub*: Term
    of tC:
      c*: Const
    of tType:
      lvl*: int  # Issue #52: universe level of `Type l`
    of tLet:
      letVal*, letTy*: Term
      letScope*: Scope
    of tInt:
      intVal*: int
    of tNatLit:
      natLitVal*: int
    of tNatSing:
      natSingVal*: int
    of tPrim:
      primOp*: PrimOp
      primTy*: Term  # the Pi type (Int -> Int -> Int), for infer
  ElimV = object
    case kind: ElimVKind
    of eApp:
      arg: Value
    else:
      discard
  ScoVal = object
    syn: Scope
    fn: proc(x: Value): Value
  Whnf* = ref object
    hostFunctionType*: Value  # checked boundary type for Nim callbacks
    case kind*: WhnfKind
    of wRef:
      refId: int
      spine: seq[ElimV]
    of wPi, wSi:
      dom: Value
      tscope: ScoVal
      qty: Quantity  # Issue #66: binder quantity, compared by conversion
    of wLam:
      lscope: ScoVal
    of wLam0:
      nullaryFn*: proc(): Value {.closure.}
      lamAdv*: string
    of wPair:
      fstV, sndV: Value
    of wConst:
      c*: Const
    of wType:
      lvl*: int  # Issue #52: universe level of `Type l`
    of wRed:
      ## an eliminator with registered reduction rules, accumulating args
      elimId: int
      rule*: RedRule
      args: seq[Value]   # accumulated so far (function position order)
    of wInt:
      intVal*: int
    of wNatLit:
      natLitVal*: int
    of wNatSing:
      natSingVal*: int
    of wHost:
      hostPayload*: RootRef
      hostTypeName*: string
      hostEponymType*: Value
    of wPrim:
      op: PrimOp
      pargs: seq[Value]  # accumulated so far (function position order)
  Value* = ref object
    syn*: Term   # the syntax, glued (§6.6) -- makes instantiation easy
    whnf*: Whnf

## --- constructors ------------------------------------------------------------

proc mkR(id: int, typ: Value, isDefn: bool, dval: Value): Term =
  Term(kind: tR, refId: id, refTyp: typ, refIsDefn: isDefn, refVal: dval)

proc markQttGroundType*(t: Term) =
  ## Mark an Eponym type whose values cannot contain Eponym closures.
  ## Recursive usage summaries may only return this first-order subset.
  if t.kind == tR: t.qttGroundType = true

proc vv*(i: int): Term = Term(kind: tV, idx: i)

proc tmPi*(dom: Term, adv: string, bdy: Term, impl = false, erased = false,
           qty = qOmega, peg: Ability = nil): Term =
  Term(kind: tPi, dom: dom, scope: Scope(adv: adv, bdy: bdy), impl: impl,
       erased: erased, qty: qty, peg: peg)
proc tmSi*(dom: Term, adv: string, bdy: Term, impl = false, erased = false,
           qty = qOmega): Term =
  Term(kind: tSi, dom: dom, scope: Scope(adv: adv, bdy: bdy), impl: impl,
       erased: erased, qty: qty, peg: nil)
proc tmLam*(dom: Term, adv: string, bdy: Term, impl = false, erased = false,
            qty = qOmega, peg: Ability = nil): Term =
  Term(kind: tLam, dom: dom, scope: Scope(adv: adv, bdy: bdy), impl: impl,
       erased: erased, qty: qty, peg: peg)
proc tmMeta*(id: int, spine: seq[Term]): Term =
  Term(kind: tMeta, metaId: id, metaSpine: spine)

proc mkBinder*(k: TermKind, dom: Term, sc: Scope, impl: bool, qty = qOmega,
               peg: Ability = nil): Term =
  case k
  of tPi: tmPi(dom, sc.adv, sc.bdy, impl, false, qty, peg)
  of tSi: tmSi(dom, sc.adv, sc.bdy, impl, false, qty)
  of tLam: tmLam(dom, sc.adv, sc.bdy, impl, false, qty, peg)
  else: raise newException(ValueError, "mkBinder: not a binder")

proc tmPair*(fstT, sndT: Term, adv: string, ranBdy: Term): Term =
  Term(kind: tPair, pFst: fstT, pSnd: sndT, pScope: Scope(adv: adv, bdy: ranBdy))
proc tmApp*(f, a: Term): Term = Term(kind: tApp, fn: f, arg: a)
proc tmFst*(s: Term): Term = Term(kind: tFst, sub: s)
proc tmSnd*(s: Term): Term = Term(kind: tSnd, sub: s)
proc tmAbsurd*(z: Term): Term = Term(kind: tAbsurd, sub: z)
proc tmLet*(v, ty: Term, adv: string, bdy: Term): Term =
  Term(kind: tLet, letVal: v, letTy: ty, letScope: Scope(adv: adv, bdy: bdy))
proc tmC*(c: Const): Term = Term(kind: tC, c: c)
proc tmType*(lvl: int): Term = Term(kind: tType, lvl: lvl)
  ## Issue #52: the level-annotated universe `Type l`.
proc tmInt*(n: int): Term = Term(kind: tInt, intVal: n)
proc tmNatLit*(n: int): Term = Term(kind: tNatLit, natLitVal: n)
proc tmNatSing*(n: int): Term = Term(kind: tNatSing, natSingVal: n)
proc tmPrim*(op: PrimOp, ty: Term): Term = Term(kind: tPrim, primOp: op, primTy: ty)

proc tStar(): Term = Term(kind: tC, c: cStar)
proc tOne(): Term = Term(kind: tC, c: cOne)
proc tTt(): Term = Term(kind: tC, c: cVoid)
proc tZero(): Term = Term(kind: tC, c: cZero)

## --- viewing the records (this replaces the pretty-printer) -----------------

proc `$`*(c: Const): string =
  ## Exported (issue #139): elab.prettyTerm's `of tC: $t.c` resolves to the
  ## generic enum `$` ("cStar") when this proc is not exported, so keep it
  ## exported to render `Univ` like the Term `$` does.
  case c
  of cStar: "Univ"
  of cOne: "unitTy"
  of cVoid: "hi"
  of cZero: "emptyTy"

proc `$`*(t: Term): string  # forward (mutual with Scope)

proc `$`(s: Scope): string = s.adv & ". " & $s.bdy

proc `$`*(t: Term): string =
  if t == nil: return "<nil>"
  case t.kind
  of tR: "R" & $t.refId
  of tV: "V" & $t.idx
  of tC: $t.c
  of tType: "Type " & $t.lvl
  of tInt: $t.intVal
  of tNatLit: $t.natLitVal
  of tNatSing: $t.natSingVal  # Issue #74: singleton type prints as the literal
  of tPrim: $t.primOp
  of tPi: (if t.impl: "Pi{" else: "Pi(") & $t.dom & ", " & $t.scope & ")" &
    (if t.peg.isNil or abIsEmpty(t.peg): "" else: $t.peg)
  of tSi: (if t.impl: "Si{" else: "Si(") & $t.dom & ", " & $t.scope & ")"
  of tLam: (if t.impl: "L{" else: "L(") & $t.dom & ", " & $t.scope & ")"
  of tMeta: "?m" & $t.metaId
  of tPair: "P(" & $t.pFst & ", " & $t.pSnd & ", " & $t.pScope & ")"
  of tApp: "(" & $t.fn & " :$ A " & $t.arg & ")"
  of tFst: "(" & $t.sub & " :$ P0)"
  of tSnd: "(" & $t.sub & " :$ P1)"
  of tAbsurd: "(" & $t.sub & " :$ OE)"
  of tLet: "Let(" & $t.letVal & " : " & $t.letTy & ", " & $t.letScope & ")"

proc hashTermBody(t: Term): Hash
proc hashTermGo(t: Term): Hash =
  if t.hashValid: return t.hashCache
  result = hashTermBody(t)
  t.hashCache = result
  t.hashValid = true

proc hashTerm*(t: Term): Hash =
  if t == nil: return hash(0x9E3779B9)
  hashTermGo(t)

proc eqTermSyn*(a, b: Term): bool =
  ## Strict syntactic equality (binder names, impl/erased/qty included).
  ## Stricter than conversion, so a true result is a sound conversion
  ## fast path; false means only "not syntactically identical".
  if a == b: return true
  if a.isNil or b.isNil or a.kind != b.kind: return false
  case a.kind
  of tR: a.refId == b.refId
  of tV: a.idx == b.idx
  of tC: a.c == b.c
  of tType: a.lvl == b.lvl
  of tInt: a.intVal == b.intVal
  of tNatLit: a.natLitVal == b.natLitVal
  of tNatSing: a.natSingVal == b.natSingVal
  of tPrim: a.primOp == b.primOp and eqTermSyn(a.primTy, b.primTy)
  of tMeta:
    if a.metaId != b.metaId or a.metaSpine.len != b.metaSpine.len:
      return false
    for i in 0 ..< a.metaSpine.len:
      if not eqTermSyn(a.metaSpine[i], b.metaSpine[i]): return false
    true
  of tPi, tSi, tLam:
    a.impl == b.impl and a.erased == b.erased and a.qty == b.qty and
      a.scope.adv == b.scope.adv and eqTermSyn(a.dom, b.dom) and
      eqTermSyn(a.scope.bdy, b.scope.bdy)
  of tPair:
    a.pScope.adv == b.pScope.adv and eqTermSyn(a.pFst, b.pFst) and
      eqTermSyn(a.pSnd, b.pSnd) and eqTermSyn(a.pScope.bdy, b.pScope.bdy)
  of tApp: eqTermSyn(a.fn, b.fn) and eqTermSyn(a.arg, b.arg)
  of tFst, tSnd, tAbsurd: eqTermSyn(a.sub, b.sub)
  of tLet:
    a.letScope.adv == b.letScope.adv and eqTermSyn(a.letVal, b.letVal) and
      eqTermSyn(a.letTy, b.letTy) and
      eqTermSyn(a.letScope.bdy, b.letScope.bdy)

proc hashTermBody(t: Term): Hash =
  ## Experiment 47: structural hash of a Term, for O(1)-int memo keys in
  ## the conversion cache. Mirrors the `$` rendering's notion of identity
  ## (refId for tR, idx for tV) but with integer arithmetic instead of
  ## string building — the key render on every conversion goal was
  ## costing nearly as much as the NbE it skipped (#41 benchmark).
  ## `impl`/`erased` are folded in even though `$` omits `erased`:
  ## distinguishing more is sound (it can only turn hits into misses).
  if t == nil: return hash(0x9E3779B9)
  result = hash(t.kind.ord)
  case t.kind
  of tR: result = result !& hash(t.refId)
  of tV: result = result !& hash(t.idx)
  of tC: result = result !& hash(t.c.ord)
  of tInt: result = result !& hash(t.intVal)
  of tNatLit: result = result !& hash(t.natLitVal)
  of tNatSing: result = result !& hash(t.natSingVal)
  of tType: result = result !& hash(t.lvl)
  of tPrim:
    result = result !& hash(t.primOp.ord)
    result = result !& hashTermGo(t.primTy)
  of tPi, tSi, tLam:
    result = result !& hash(if t.impl: 1 else: 0)
    result = result !& hash(if t.erased: 1 else: 0)
    result = result !& hash(t.scope.adv)
    result = result !& hashTermGo(t.dom)
    result = result !& hashTermGo(t.scope.bdy)
  of tMeta:
    result = result !& hash(t.metaId)
    for s in t.metaSpine: result = result !& hashTermGo(s)
  of tPair:
    result = result !& hashTermGo(t.pFst)
    result = result !& hashTermGo(t.pSnd)
    result = result !& hash(t.pScope.adv)
    result = result !& hashTermGo(t.pScope.bdy)
  of tApp:
    result = result !& hashTermGo(t.fn)
    result = result !& hashTermGo(t.arg)
  of tFst, tSnd, tAbsurd:
    result = result !& hashTermGo(t.sub)
  of tLet:
    result = result !& hashTermGo(t.letVal)
    result = result !& hashTermGo(t.letTy)
    result = result !& hash(t.letScope.adv)
    result = result !& hashTermGo(t.letScope.bdy)
  result = !$result

## --- fresh parameters / definitions ------------------------------------------
## The supply is threaded explicitly (the paper's Checking-monad threading)
## rather than held in a global: the Nim VM cannot capture module-level state,
## so compile-time checking via macros needs the supply as a parameter. This
## also makes the core reentrant.

type Supply* = object
  n: int
  ## Numeral constructors for conversion (Issue #115). The elaborator
  ## sets these when `data Nat` is declared (see elab.nim's elabDataDecl).
  ## structuralEq uses them to equate wNatLit(k) with suc-chains, which
  ## are definitionally equal per Issue #93. This is client configuration
  ## carried on the supply (so it works under compile-time macro
  ## evaluation, where module-level `var` is unavailable): the core stays
  ## generic, and while unset (-1) numeral comparison is strict
  ## (literal-to-literal only).
  natZeroRefId*: int = -1
  natSucRefId*: int = -1
  ## Issue #74: refId of the Nat datatype itself (-1 if unknown). The
  ## elaborator sets it when `data Nat` is declared. `check` uses it for
  ## the singleton base rule (tNatSing(k) <: Nat); the elaborator's
  ## conversion reads it via globals instead.
  natTypeRefId*: int = -1

proc freshId*(s: var Supply): int =
  inc s.n
  s.n

proc reserveFreshIdsThrough*(s: var Supply, id: int) =
  ## Keep inference-local parameters distinct from references already assigned
  ## while checking a module.
  if id > s.n: s.n = id

proc newDefRef*(s: var Supply, typ, val: Value): Term =
  ## A closed definition reference for the elaborator's global scope:
  ## earlier elaborated defs become R nodes later defs can mention.
  mkR(freshId(s), typ, true, val)

proc neutralVar*(lvl: int): Value =
  ## Issue #50: a fresh neutral variable at de Bruijn level `lvl`.
  ## The negative refId marks it as a printer-bound variable (never a
  ## real global); the REPL's value printer resolves it via its level.
  Value(syn: vv(lvl), whnf: Whnf(kind: wRef, refId: -(lvl + 1), spine: @[]))

proc whnfKind*(v: Value): WhnfKind = v.whnf.kind
proc whnfPiQty*(v: Value): Quantity =
  ## Quantity of a weak-head function type, for checked core transforms.
  assert v.whnf.kind == wPi, "whnfPiQty of non-Pi value"
  v.whnf.qty
proc whnfRefId*(v: Value): int = v.whnf.refId
proc whnfSpineLen*(v: Value): int = v.whnf.spine.len
proc whnfSpineArg*(v: Value, i: int): Value = v.whnf.spine[i].arg
proc whnfSpineKind*(v: Value, i: int): ElimVKind = v.whnf.spine[i].kind
  ## Issue #50: the elimination kind of the i-th spine entry (REPL printer).

proc whnfDom*(v: Value): Value =
  ## Issue #50: domain of a wPi/wSi value (REPL printer).
  assert v.whnf.kind in {wPi, wSi}, "whnfDom of non-Pi/Sigma"
  v.whnf.dom

proc whnfScopeAdv*(v: Value): string =
  ## Issue #50: binder name hint of a wPi/wSi/wLam value (REPL printer).
  case v.whnf.kind
  of wPi, wSi: v.whnf.tscope.syn.adv
  of wLam: v.whnf.lscope.syn.adv
  of wLam0: v.whnf.lamAdv
  else: raise newException(ValueError, "whnfScopeAdv of non-binder")

proc whnfScopeApply*(v: Value, x: Value): Value =
  ## Issue #50: apply a wPi/wSi/wLam scope to a value (REPL printer).
  case v.whnf.kind
  of wPi, wSi: v.whnf.tscope.fn(x)
  of wLam: v.whnf.lscope.fn(x)
  of wLam0: v.whnf.nullaryFn()
  else: raise newException(ValueError, "whnfScopeApply of non-binder")

proc whnfFst*(v: Value): Value =
  ## Issue #50: first component of a wPair value (REPL printer).
  assert v.whnf.kind == wPair, "whnfFst of non-pair"
  v.whnf.fstV

proc whnfSnd*(v: Value): Value =
  ## Issue #50: second component of a wPair value (REPL printer).
  assert v.whnf.kind == wPair, "whnfSnd of non-pair"
  v.whnf.sndV

proc whnfConst*(v: Value): Const =
  ## Issue #50: the constant of a wConst value (REPL printer).
  assert v.whnf.kind == wConst, "whnfConst of non-const"
  v.whnf.c

proc whnfIntVal*(v: Value): int =
  ## Issue #50: the literal of a wInt value (REPL printer).
  assert v.whnf.kind == wInt, "whnfIntVal of non-int"
  v.whnf.intVal

proc whnfNatLitVal*(v: Value): int =
  ## Issue #50: the literal of a wNatLit value (REPL printer).
  assert v.whnf.kind == wNatLit, "whnfNatLitVal of non-natlit"
  v.whnf.natLitVal

proc whnfNatSingVal*(v: Value): int =
  ## Issue #74: the literal of a wNatSing singleton-type value (REPL printer).
  assert v.whnf.kind == wNatSing, "whnfNatSingVal of non-natsing"
  v.whnf.natSingVal

proc whnfHostTypeName*(v: Value): string =
  assert v.whnf.kind == wHost, "whnfHostTypeName of non-host"
  v.whnf.hostTypeName

proc whnfPrimOp*(v: Value): PrimOp =
  ## Issue #50: operator of a wPrim value (REPL printer).
  assert v.whnf.kind == wPrim, "whnfPrimOp of non-prim"
  v.whnf.op

proc whnfPrimArgs*(v: Value): seq[Value] =
  ## Issue #50: accumulated args of a wPrim value (REPL printer).
  assert v.whnf.kind == wPrim, "whnfPrimArgs of non-prim"
  v.whnf.pargs

proc whnfRedId*(v: Value): int =
  ## Issue #50: eliminator refId of a stuck wRed value (REPL printer).
  assert v.whnf.kind == wRed, "whnfRedId of non-red"
  v.whnf.elimId

proc whnfRedArgs*(v: Value): seq[Value] =
  ## Issue #50: accumulated args of a stuck wRed value (REPL printer).
  assert v.whnf.kind == wRed, "whnfRedArgs of non-red"
  v.whnf.args

proc newPostulateRef*(s: var Supply, typ: Value): Term =
  ## Experiment 4: a parameter-like global (type former or constructor).
  ## Never unfolds; stays neutral.
  mkR(freshId(s), typ, false, nil)

proc newRedRef*(s: var Supply, typ: Value, nargs: int): Term =
  ## Experiment 4: an eliminator reference whose value is a registered
  ## reduction rule. `red` declarations add cases to the rule table.
  let id = freshId(s)
  let r = mkR(id, typ, true, nil)
  r.refVal = Value(syn: r,
    whnf: Whnf(kind: wRed, elimId: id,
               rule: RedRule(nargs: nargs, cases: initTable[int, Term](),
                 caseArities: initTable[int, int](),
                 caseRecursiveFields: initTable[int, seq[int]](),
                 caseRecursiveSupported: initTable[int, bool](),
                 completeCases: initTable[int, bool]()),
               args: newSeq[Value]()))
  r

proc attachRedCase*(elim: Term, ctorId: int, tmpl: Term, nParams = 0,
                    ctorArity = -1) =
  ## Experiment 4: register one constructor case on an eliminator.
  ## Raises on duplicates (overlapping rules would break confluence).
  ## nParams (Experiment 5): leading scrutinee spine args that are
  ## already-bound params, not fresh ctor vars.
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  if ctorId in w.rule.cases:
    raise newException(ValueError, "duplicate reduction rule for constructor")
  w.rule.cases[ctorId] = tmpl
  w.rule.caseArities[ctorId] = ctorArity
  if w.rule.nParams == 0:
    w.rule.nParams = nParams
  elif w.rule.nParams != nParams:
    raise newException(ValueError, "inconsistent param count in reduction rules")

proc markRedCasesComplete*(elim: Term, ctorIds: openArray[int]) =
  ## Mark an eliminator generated from a complete `data` declaration after
  ## its rules have been registered. Incomplete user-written eliminators are
  ## never treated as exhaustive alternatives by QTT usage analysis.
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  if ctorIds.len != w.rule.cases.len:
    raise newException(ValueError, "data eliminator is missing constructor cases")
  for id in ctorIds:
    if id notin w.rule.cases or w.rule.caseArities.getOrDefault(id, -1) < 0:
      raise newException(ValueError, "data eliminator has an unknown constructor case")
    w.rule.completeCases[id] = true
    w.rule.caseRecursiveFields[id] = @[]
    w.rule.caseRecursiveSupported[id] = true

proc redRuleCaseArities*(elim: Term): Table[int, int] =
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  w.rule.caseArities

proc setRedCaseRecursiveFields*(elim: Term, ctorId: int,
                                fieldPositions: openArray[int],
                                supported: bool) =
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  if ctorId notin w.rule.cases or ctorId notin w.rule.completeCases:
    raise newException(ValueError, "unknown complete constructor case")
  w.rule.caseRecursiveFields[ctorId] = @fieldPositions
  w.rule.caseRecursiveSupported[ctorId] = supported

proc redRuleCaseRecursiveFields*(elim: Term, ctorId: int): seq[int] =
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  w.rule.caseRecursiveFields.getOrDefault(ctorId, @[])

proc redRuleCaseRecursiveSupported*(elim: Term, ctorId: int): bool =
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  w.rule.caseRecursiveSupported.getOrDefault(ctorId, false)

proc redRuleIsComplete*(elim: Term): bool =
  let w = elim.refVal.whnf
  if w.kind != wRed or w.rule.completeCases.len != w.rule.cases.len:
    return false
  for id in w.rule.cases.keys:
    if id notin w.rule.completeCases: return false
  true

proc redNargs*(elim: Term): int =
  ## number of arguments (incl. scrutinee) the eliminator takes
  elim.refVal.whnf.rule.nargs

proc redRuleInfo*(elim: Term): tuple[nargs, nParams: int, cases: Table[int, Term]] =
  ## Issue #156: read an eliminator's reduction rule table as plain data
  ## (constructor refId -> contractum template Term). For the independent
  ## kernel audit harness: the kernel re-implements iota from this data,
  ## never reusing the elaborator's fireRed.
  let w = elim.refVal.whnf
  if w.kind != wRed:
    raise newException(ValueError, "not an eliminator reference")
  (w.rule.nargs, w.rule.nParams, w.rule.cases)

proc freshPara*(s: var Supply, ty: Value): Value =
  ## vpara: a fresh neutral parameter of the given type.
  ## Exported for the elaborator's conversion check (Experiment 5b):
  ## free variables become neutral parameters so open
  ## terms can be evaluated. The type may be nil — conversion never
  ## inspects a parameter's type, only its identity.
  let id = freshId(s)
  Value(syn: mkR(id, ty, false, nil),
        whnf: Whnf(kind: wRef, refId: id, spine: newSeq[ElimV]()))

proc freshDefn(s: var Supply, v, ty: Value): Value =
  ## vdefn: a fresh reference carrying a local definition
  let id = freshId(s)
  Value(syn: mkR(id, ty, true, v),
        whnf: Whnf(kind: wRef, refId: id, spine: newSeq[ElimV]()))

## --- substitution, instantiation, abstraction (§6.4.1) -----------------------

proc weaken*(t: Term): Term  # forward (used by subst)

proc subst*(t: Term, depth: int, s: Term): Term =
  ## Substitute s for V depth; drop indices above depth. s may be open: it
  ## is weakened on going under binders. (The old contract said "closed s";
  ## Experiment 3 instantiates Pi/Sigma codomains with open elaborated
  ## arguments, so the substitute is weakened like any other free term.)
  ## Exported for the elaborator.
  case t.kind
  of tV:
    if t.idx == depth: s
    elif t.idx > depth: vv(t.idx - 1)
    else: t
  of tR, tC, tType, tInt, tPrim, tNatLit, tNatSing: t
  of tMeta:
    let sp = t.metaSpine.mapIt(subst(it, depth, s))
    if sp == t.metaSpine: t else: tmMeta(t.metaId, sp)
  of tPi, tSi, tLam:
    let dom = subst(t.dom, depth, s)
    let bdy = subst(t.scope.bdy, depth + 1, weaken(s))
    if dom == t.dom and bdy == t.scope.bdy: t
    else: mkBinder(t.kind, dom, Scope(adv: t.scope.adv, bdy: bdy),
                   t.impl, t.qty, t.peg)
  of tPair:
    let f = subst(t.pFst, depth, s)
    let g = subst(t.pSnd, depth, s)
    let bdy = subst(t.pScope.bdy, depth + 1, weaken(s))
    if f == t.pFst and g == t.pSnd and bdy == t.pScope.bdy: t
    else: tmPair(f, g, t.pScope.adv, bdy)
  of tApp:
    let f = subst(t.fn, depth, s)
    let a = subst(t.arg, depth, s)
    if f == t.fn and a == t.arg: t else: tmApp(f, a)
  of tFst:
    let u = subst(t.sub, depth, s)
    if u == t.sub: t else: tmFst(u)
  of tSnd:
    let u = subst(t.sub, depth, s)
    if u == t.sub: t else: tmSnd(u)
  of tAbsurd:
    let u = subst(t.sub, depth, s)
    if u == t.sub: t else: tmAbsurd(u)
  of tLet:
    let v = subst(t.letVal, depth, s)
    let ty = subst(t.letTy, depth, s)
    let bdy = subst(t.letScope.bdy, depth + 1, weaken(s))
    if v == t.letVal and ty == t.letTy and bdy == t.letScope.bdy: t
    else: tmLet(v, ty, t.letScope.adv, bdy)

proc instantiate(sc: Scope, v: Value): Term =
  ## sc // v : instantiate the bound variable with (the syntax of) v
  subst(sc.bdy, 0, v.syn)

proc absGo(t: Term, id: int, depth: int): Term =
  ## abstract R id as V depth
  case t.kind
  of tR:
    if t.refId == id: vv(depth) else: t
  of tV:
    if t.idx >= depth: vv(t.idx + 1) else: t
  of tC, tType, tInt, tPrim, tNatLit, tNatSing: t
  of tMeta:
    let sp = t.metaSpine.mapIt(absGo(it, id, depth))
    if sp == t.metaSpine: t else: tmMeta(t.metaId, sp)
  of tPi, tSi, tLam:
    let dom = absGo(t.dom, id, depth)
    let bdy = absGo(t.scope.bdy, id, depth + 1)
    if dom == t.dom and bdy == t.scope.bdy: t
    else: mkBinder(t.kind, dom, Scope(adv: t.scope.adv, bdy: bdy),
                   t.impl, t.qty, t.peg)
  of tPair:
    let f = absGo(t.pFst, id, depth)
    let g = absGo(t.pSnd, id, depth)
    let bdy = absGo(t.pScope.bdy, id, depth + 1)
    if f == t.pFst and g == t.pSnd and bdy == t.pScope.bdy: t
    else: tmPair(f, g, t.pScope.adv, bdy)
  of tApp:
    let f = absGo(t.fn, id, depth)
    let a = absGo(t.arg, id, depth)
    if f == t.fn and a == t.arg: t else: tmApp(f, a)
  of tFst:
    let u = absGo(t.sub, id, depth)
    if u == t.sub: t else: tmFst(u)
  of tSnd:
    let u = absGo(t.sub, id, depth)
    if u == t.sub: t else: tmSnd(u)
  of tAbsurd:
    let u = absGo(t.sub, id, depth)
    if u == t.sub: t else: tmAbsurd(u)
  of tLet:
    let v = absGo(t.letVal, id, depth)
    let ty = absGo(t.letTy, id, depth)
    let bdy = absGo(t.letScope.bdy, id, depth + 1)
    if v == t.letVal and ty == t.letTy and bdy == t.letScope.bdy: t
    else: tmLet(v, ty, t.letScope.adv, bdy)

proc abstractR(id: int, adv: string, t: Term): Scope =
  ## (id, adv) \\ t : bind the free variable R id
  Scope(adv: adv, bdy: absGo(t, id, 0))

proc substEnv(t: Term, env: seq[Value], depth: int): Term =
  ## close t by substituting env values' syntax for V depth..
  when ElabProfile:
    let substT0 = profileSubstEnter(env.len == 0)
    defer: profileSubstLeave(substT0)
  if env.len == 0:
    # With an empty environment no substitution can occur (bound variables
    # are returned as-is; a free variable would index out of bounds, so
    # none can exist). The walk below would only rebuild a structurally
    # identical tree, so return the term itself.
    return t
  case t.kind
  of tV:
    let j = t.idx
    if j < depth: t
    elif j < depth + env.len: env[j - depth].syn
    else: vv(j - env.len)
  of tR, tC, tType, tInt, tPrim, tNatLit, tNatSing: t
  of tMeta:
    let sp = t.metaSpine.mapIt(substEnv(it, env, depth))
    if sp == t.metaSpine: t else: tmMeta(t.metaId, sp)
  of tPi, tSi, tLam:
    let dom = substEnv(t.dom, env, depth)
    let bdy = substEnv(t.scope.bdy, env, depth + 1)
    if dom == t.dom and bdy == t.scope.bdy: t
    else: mkBinder(t.kind, dom, Scope(adv: t.scope.adv, bdy: bdy),
                   t.impl, t.qty, t.peg)
  of tPair:
    let f = substEnv(t.pFst, env, depth)
    let g = substEnv(t.pSnd, env, depth)
    let bdy = substEnv(t.pScope.bdy, env, depth + 1)
    if f == t.pFst and g == t.pSnd and bdy == t.pScope.bdy: t
    else: tmPair(f, g, t.pScope.adv, bdy)
  of tApp:
    let f = substEnv(t.fn, env, depth)
    let a = substEnv(t.arg, env, depth)
    if f == t.fn and a == t.arg: t else: tmApp(f, a)
  of tFst:
    let u = substEnv(t.sub, env, depth)
    if u == t.sub: t else: tmFst(u)
  of tSnd:
    let u = substEnv(t.sub, env, depth)
    if u == t.sub: t else: tmSnd(u)
  of tAbsurd:
    let u = substEnv(t.sub, env, depth)
    if u == t.sub: t else: tmAbsurd(u)
  of tLet:
    let v = substEnv(t.letVal, env, depth)
    let ty = substEnv(t.letTy, env, depth)
    let bdy = substEnv(t.letScope.bdy, env, depth + 1)
    if v == t.letVal and ty == t.letTy and bdy == t.letScope.bdy: t
    else: tmLet(v, ty, t.letScope.adv, bdy)

proc envAdd(env: seq[Value], v: Value): seq[Value] =
  # Prepend: env[0] is always the *innermost* binding, so V i = env[i].
  # (Appending would require indexing from the back in tV/substEnv.)
  @[v] & env

proc weakenAt(t: Term, depth: int): Term =
  ## shift free de Bruijn indices >= depth up by one
  case t.kind
  of tV:
    if t.idx >= depth: vv(t.idx + 1) else: t
  of tR, tC, tType, tInt, tPrim, tNatLit, tNatSing: t
  of tMeta:
    let sp = t.metaSpine.mapIt(weakenAt(it, depth))
    if sp == t.metaSpine: t else: tmMeta(t.metaId, sp)
  of tPi, tSi, tLam:
    let dom = weakenAt(t.dom, depth)
    let bdy = weakenAt(t.scope.bdy, depth + 1)
    if dom == t.dom and bdy == t.scope.bdy: t
    else: mkBinder(t.kind, dom, Scope(adv: t.scope.adv, bdy: bdy),
                   t.impl, t.qty, t.peg)
  of tPair:
    let f = weakenAt(t.pFst, depth)
    let g = weakenAt(t.pSnd, depth)
    let bdy = weakenAt(t.pScope.bdy, depth + 1)
    if f == t.pFst and g == t.pSnd and bdy == t.pScope.bdy: t
    else: tmPair(f, g, t.pScope.adv, bdy)
  of tApp:
    let f = weakenAt(t.fn, depth)
    let a = weakenAt(t.arg, depth)
    if f == t.fn and a == t.arg: t else: tmApp(f, a)
  of tFst:
    let u = weakenAt(t.sub, depth)
    if u == t.sub: t else: tmFst(u)
  of tSnd:
    let u = weakenAt(t.sub, depth)
    if u == t.sub: t else: tmSnd(u)
  of tAbsurd:
    let u = weakenAt(t.sub, depth)
    if u == t.sub: t else: tmAbsurd(u)
  of tLet:
    let v = weakenAt(t.letVal, depth)
    let ty = weakenAt(t.letTy, depth)
    let bdy = weakenAt(t.letScope.bdy, depth + 1)
    if v == t.letVal and ty == t.letTy and bdy == t.letScope.bdy: t
    else: tmLet(v, ty, t.letScope.adv, bdy)

proc weaken*(t: Term): Term =
  ## shift all free de Bruijn indices up by one (Experiment 3: eta-expansion
  ## in the unifier)
  weakenAt(t, 0)

proc substSpine*(t: Term, spine: seq[Term]): Term =
  ## Substitute spine[i] for V i all at once; drop indices >= spine.len.
  ## (Experiment 3: instantiating a solved metavariable's solution with the
  ## occurrence spine.)
  if spine.len == 0: return t
  case t.kind
  of tV:
    if t.idx < spine.len: spine[t.idx]
    else: vv(t.idx - spine.len)
  of tR, tC, tType, tInt, tPrim, tNatLit, tNatSing: t
  of tMeta:
    let sp2 = t.metaSpine.mapIt(substSpine(it, spine))
    if sp2 == t.metaSpine: t else: tmMeta(t.metaId, sp2)
  of tPi, tSi, tLam:
    let sp = @[vv(0)] & spine.mapIt(weaken(it))
    let dom = substSpine(t.dom, spine)
    let bdy = substSpine(t.scope.bdy, sp)
    if dom == t.dom and bdy == t.scope.bdy: t
    else: mkBinder(t.kind, dom, Scope(adv: t.scope.adv, bdy: bdy),
                   t.impl, t.qty, t.peg)
  of tPair:
    let sp = @[vv(0)] & spine.mapIt(weaken(it))
    let f = substSpine(t.pFst, spine)
    let g = substSpine(t.pSnd, spine)
    let bdy = substSpine(t.pScope.bdy, sp)
    if f == t.pFst and g == t.pSnd and bdy == t.pScope.bdy: t
    else: tmPair(f, g, t.pScope.adv, bdy)
  of tApp:
    let f = substSpine(t.fn, spine)
    let a = substSpine(t.arg, spine)
    if f == t.fn and a == t.arg: t else: tmApp(f, a)
  of tFst:
    let u = substSpine(t.sub, spine)
    if u == t.sub: t else: tmFst(u)
  of tSnd:
    let u = substSpine(t.sub, spine)
    if u == t.sub: t else: tmSnd(u)
  of tAbsurd:
    let u = substSpine(t.sub, spine)
    if u == t.sub: t else: tmAbsurd(u)
  of tLet:
    let sp = @[vv(0)] & spine.mapIt(weaken(it))
    let v = substSpine(t.letVal, spine)
    let ty = substSpine(t.letTy, spine)
    let bdy = substSpine(t.letScope.bdy, sp)
    if v == t.letVal and ty == t.letTy and bdy == t.letScope.bdy: t
    else: tmLet(v, ty, t.letScope.adv, bdy)

## --- evaluation (§6.6) -------------------------------------------------------

proc eval*(t: Term, env: seq[Value]): Value  # forward
type RuntimeBindings* = Table[int, Value]
  ## Nim Table assignments share backing storage. Build bindings before
  ## evaluation starts and treat them as immutable afterward.

proc evalWithBindings*(t: Term, env: seq[Value],
                       bindings: RuntimeBindings): Value  # forward

proc evalWithSyn(t, syn: Term, env: seq[Value],
                 bindings: RuntimeBindings): Value  # forward

proc evalScope(sc, syn: Scope, env: seq[Value],
               bindings: RuntimeBindings): ScoVal =
  ScoVal(syn: syn,
         fn: proc(x: Value): Value =
           # A runtime Value may have no syntax (for example, a host payload).
           # Rebuild this scope's syntax through the environment-aware path,
           # which preserves that representation across binders.
           evalWithBindings(sc.bdy, envAdd(env, x), bindings))

proc applyWhnfWithBindings(f, a: Value,
                           bindings: RuntimeBindings): Whnf

proc fireRed(elimId: int, rule: RedRule, args: seq[Value],
             bindings: RuntimeBindings): Whnf =
  ## Experiment 4: try to fire a registered reduction rule. `args` has
  ## length rule.nargs (last = scrutinee), in application order.
  let scrut = args[^1]
  if scrut.whnf.kind == wRef and scrut.whnf.refId in rule.cases:
    var cargs: seq[Value] = @[]
    # Skip the leading params (Experiment 5); only fresh ctor vars
    # become substitution arguments.
    for i in rule.nParams ..< scrut.whnf.spine.len:
      let e = scrut.whnf.spine[i]
      if e.kind != eApp:  # projections on the scrutinee: stay neutral
        return Whnf(kind: wRef, refId: elimId,
                    spine: args.mapIt(ElimV(kind: eApp, arg: it)))
      cargs.add(e.arg)
    # The template's context is innermost-first: [ctor vars, elim vars]. Keep
    # actual runtime Values in the environment so opaque host payloads survive
    # recursive eliminator reduction; their syntax alone cannot encode them.
    var env: seq[Value] = @[]
    for i in countdown(cargs.high, 0):
      env.add(cargs[i])
    for i in countdown(args.high - 1, 0):
      env.add(args[i])
    return evalWithBindings(rule.cases[scrut.whnf.refId], env,
                            bindings).whnf
  # fully applied but the scrutinee is not constructor-headed: neutral
  Whnf(kind: wRef, refId: elimId, spine: args.mapIt(ElimV(kind: eApp, arg: it)))

proc applyWhnfWithBindings(f, a: Value,
                           bindings: RuntimeBindings): Whnf =
  ## the computational half of $$ for application
  case f.whnf.kind
  of wLam: f.whnf.lscope.fn(a).whnf       # beta, by host application
  of wLam0: f.whnf.nullaryFn().whnf       # q0 codegen closure, no arg slot
  of wRed:                                # Experiment 4: registered eliminator
    let args2 = f.whnf.args & @[a]
    if args2.len == f.whnf.rule.nargs:
      fireRed(f.whnf.elimId, f.whnf.rule, args2, bindings)
    elif args2.len < f.whnf.rule.nargs:
      Whnf(kind: wRed, elimId: f.whnf.elimId, rule: f.whnf.rule, args: args2)
    else:
      raise newException(ValueError, "eliminator applied to too many arguments")
  of wPrim:                               # Experiment 11: primitive Int op
    let args2 = f.whnf.pargs & @[a]
    if args2.len == 2:
      if args2[0].whnf.kind == wInt and args2[1].whnf.kind == wInt:
        let x = args2[0].whnf.intVal
        let y = args2[1].whnf.intVal
        let r = case f.whnf.op
          of opAdd: x + y
          of opSub: x - y
          of opMul: x * y
        Whnf(kind: wInt, intVal: r)
      else:
        # neutral: stuck on non-literal args
        Whnf(kind: wPrim, op: f.whnf.op, pargs: args2)
    elif args2.len < 2:
      Whnf(kind: wPrim, op: f.whnf.op, pargs: args2)
    else:
      raise newException(ValueError, "primitive op applied to too many arguments")
  of wRef:                                # inert: grow the spine
    Whnf(kind: wRef, refId: f.whnf.refId,
         spine: f.whnf.spine & @[ElimV(kind: eApp, arg: a)])
  else: raise newException(ValueError, "stuck application")

proc applyWhnf*(f, a: Value): Whnf =
  applyWhnfWithBindings(f, a, initTable[int, Value]())

proc vApp(f, a: Value): Value =
  Value(syn: tmApp(f.syn, a.syn), whnf: applyWhnf(f, a))

proc vAppWithBindings*(f, a: Value, bindings: RuntimeBindings): Value =
  Value(syn: tmApp(f.syn, a.syn),
        whnf: applyWhnfWithBindings(f, a, bindings))

proc vCompiledAppWithBindings*(f, a: Value,
                               bindings: RuntimeBindings): Value =
  ## Application helper for generated Value code. Unlike
  ## `vAppWithBindings`, this never enters `fireRed` or `evalWithBindings`:
  ## generated eliminators have their own compiled dispatch proc, so a
  ## partially applied eliminator is a codegen error, not an interpreter
  ## escape hatch.
  discard bindings
  if f.isNil or a.isNil:
    raise newException(ValueError,
      "compiled Value application received a nil operand")
  let appSyn = tmApp(f.syn, a.syn)
  let appWhnf = case f.whnf.kind
    of wLam:
      f.whnf.lscope.fn(a).whnf
    of wLam0:
      f.whnf.nullaryFn().whnf
    of wRef:
      Whnf(kind: wRef, refId: f.whnf.refId,
        spine: f.whnf.spine & @[ElimV(kind: eApp, arg: a)])
    of wPrim:
      let args = f.whnf.pargs & @[a]
      if args.len == 2:
        if args[0].whnf.kind == wInt and args[1].whnf.kind == wInt:
          let x = args[0].whnf.intVal
          let y = args[1].whnf.intVal
          let value = case f.whnf.op
            of opAdd: x + y
            of opSub: x - y
            of opMul: x * y
          Whnf(kind: wInt, intVal: value)
        else:
          Whnf(kind: wPrim, op: f.whnf.op, pargs: args)
      elif args.len < 2:
        Whnf(kind: wPrim, op: f.whnf.op, pargs: args)
      else:
        raise newException(ValueError,
          "primitive op applied to too many arguments")
    of wRed:
      raise newException(ValueError,
        "compiled Value application reached a partial eliminator")
    else:
      raise newException(ValueError, "stuck compiled Value application")
  Value(syn: appSyn, whnf: appWhnf)

proc projWhnf(p: Value, wantFst: bool): Whnf =
  case p.whnf.kind
  of wPair: (if wantFst: p.whnf.fstV else: p.whnf.sndV).whnf
  of wRef:
    Whnf(kind: wRef, refId: p.whnf.refId,
         spine: p.whnf.spine & @[ElimV(kind: if wantFst: eFst else: eSnd)])
  else: raise newException(ValueError, "stuck projection")

proc fstValue*(p: Value): Value =
  ## First projection (Issue #329: codegen support for `tFst`).
  Value(syn: tmFst(p.syn), whnf: projWhnf(p, true))
proc sndValue*(p: Value): Value =
  ## Second projection (Issue #329: codegen support for `tSnd`).
  Value(syn: tmSnd(p.syn), whnf: projWhnf(p, false))

proc absurdValue*(z: Value): Value =
  ## Absurd elimination (Issue #329: codegen support for `tAbsurd`).
  case z.whnf.kind
  of wRef:
    Value(syn: tmAbsurd(z.syn),
          whnf: Whnf(kind: wRef, refId: z.whnf.refId,
                     spine: z.whnf.spine & @[ElimV(kind: eAbsurd)]))
  else: raise newException(ValueError, "absurd of canonical empty (impossible)")

proc vFst(p: Value): Value = fstValue(p)
proc vSnd(p: Value): Value = sndValue(p)

proc vAbsurdV(z: Value): Value = absurdValue(z)

proc evalWhnf(t, syn: Term, env: seq[Value],
              bindings: RuntimeBindings): Whnf =
  case t.kind
  of tR:
    if t.refId in bindings: bindings[t.refId].whnf
    elif t.refIsDefn:
      when ElabProfile:
        profileDefinedUnfold(false)
      # A cached definition value may contain closures created before the
      # runtime binding environment existed. Re-evaluate its stored syntax
      # when bindings are active so indirect calls can reach bound postulates.
      if bindings.len > 0 and not t.refVal.isNil and
          t.refVal.whnf.kind != wRed:
        evalWithBindings(t.refVal.syn, @[], bindings).whnf
      else:
        t.refVal.whnf
    else: Whnf(kind: wRef, refId: t.refId, spine: newSeq[ElimV]())
  of tV: env[t.idx].whnf
  of tC: Whnf(kind: wConst, c: t.c)
  of tInt: Whnf(kind: wInt, intVal: t.intVal)
  of tType: Whnf(kind: wType, lvl: t.lvl)
  of tNatLit: Whnf(kind: wNatLit, natLitVal: t.natLitVal)
  of tNatSing: Whnf(kind: wNatSing, natSingVal: t.natSingVal)
  of tPrim: Whnf(kind: wPrim, op: t.primOp, pargs: @[])
  of tPi: Whnf(kind: wPi, dom: evalWithSyn(t.dom, syn.dom, env, bindings), tscope: evalScope(t.scope, syn.scope, env, bindings), qty: t.qty)
  of tSi: Whnf(kind: wSi, dom: evalWithSyn(t.dom, syn.dom, env, bindings), tscope: evalScope(t.scope, syn.scope, env, bindings), qty: t.qty)
  of tLam: Whnf(kind: wLam, lscope: evalScope(t.scope, syn.scope, env, bindings))
  of tPair: Whnf(kind: wPair, fstV: evalWithSyn(t.pFst, syn.pFst, env, bindings), sndV: evalWithSyn(t.pSnd, syn.pSnd, env, bindings))
  of tApp: applyWhnfWithBindings(evalWithSyn(t.fn, syn.fn, env, bindings), evalWithSyn(t.arg, syn.arg, env, bindings), bindings)
  of tFst: projWhnf(evalWithSyn(t.sub, syn.sub, env, bindings), true)
  of tSnd: projWhnf(evalWithSyn(t.sub, syn.sub, env, bindings), false)
  of tAbsurd: vAbsurdV(evalWithSyn(t.sub, syn.sub, env, bindings)).whnf
  of tLet:
    let letVal = evalWithSyn(t.letVal, syn.letVal, env, bindings)
    evalWithBindings(t.letScope.bdy, envAdd(env, letVal), bindings).whnf
  of tMeta:
    # The elaborator zonks (substitutes all solutions) before any core
    # operation; reaching here means the invariant was violated.
    raise newException(ValueError,
      "cannot evaluate open metavariable ?m" & $t.metaId)

proc eval*(t: Term, env: seq[Value]): Value =
  profilePhase(epEval):
      ## eval t γ = close t γ ⇓ whnv t γ  (paper §6.6)
      evalWithBindings(t, env, initTable[int, Value]())

proc evalWithBindings*(t: Term, env: seq[Value],
                       bindings: RuntimeBindings): Value =
  ## Runtime evaluation with explicit postulate implementations. This
  ## environment is separate from compile-time evaluation, where postulates
  ## remain rigid neutral references.
  profilePhase(epEval):
    let syn = substEnv(t, env, 0)
    evalWithSyn(t, syn, env, bindings)

proc evalWithSyn(t, syn: Term, env: seq[Value],
                 bindings: RuntimeBindings): Value =
  ## Evaluate a source node while reusing its already-substituted syntax.
  ## Recursive evaluation passes matching children from `syn`, avoiding a
  ## fresh substEnv walk over every descendant at each recursive call.
  profilePhase(epEval):
    when ElabProfile:
      let evalStarted = profileEvalEnter(cast[pointer](t))
      defer: profileEvalLeave(cast[pointer](t), evalStarted)
    Value(syn: syn, whnf: evalWhnf(t, syn, env, bindings))

## --- smart value constructors (§6.5) ------------------------------------------

proc vStar*(): Value =
  Value(syn: tStar(), whnf: Whnf(kind: wConst, c: cStar))
proc vType*(lvl: int): Value =
  ## Issue #52: the universe value `Type l`.
  Value(syn: tmType(lvl), whnf: Whnf(kind: wType, lvl: lvl))
proc vOne(): Value =
  Value(syn: tOne(), whnf: Whnf(kind: wConst, c: cOne))

proc vInt*(n: int): Value =
  Value(syn: tmInt(n), whnf: Whnf(kind: wInt, intVal: n))

proc vHostFunc*(fn: proc(x: Value): Value {.closure.}): Value =
  ## Runtime-only unary host function value. It is intentionally not used by
  ## the elaborator or kernel; the postulate contract remains the trusted
  ## declaration at the host boundary.
  let scope = Scope(adv: "host", bdy: vv(0))
  Value(syn: tmLam(tStar(), scope.adv, scope.bdy),
        whnf: Whnf(kind: wLam, lscope: ScoVal(syn: scope, fn: fn)))

proc vHostFunc0*(fn: proc(): Value {.closure.}, adv: string): Value =
  ## Runtime-only nullary closure emitted for generated quantity-0 lambdas.
  ## The syntax retains a q0 lambda marker so applying the returned Value
  ## still records the erased witness in its `syn` application.
  Value(syn: tmLam(tStar(), adv, tmC(cVoid), qty = q0),
        whnf: Whnf(kind: wLam0, nullaryFn: fn, lamAdv: adv))

proc vHostFuncWithType*(fn: proc(x: Value): Value {.closure.},
                        eponymType: Value): Value =
  ## Runtime-only host callback with the Eponym Pi type checked by its
  ## generated adapter. The annotation is used for runtime boundary
  ## validation; the callback body remains trusted Nim code.
  if eponymType.isNil:
    raise newException(ValueError, "host callback needs an Eponym type witness")
  let scope = Scope(adv: "host", bdy: vv(0))
  Value(syn: tmLam(tStar(), scope.adv, scope.bdy),
        whnf: Whnf(kind: wLam, lscope: ScoVal(syn: scope, fn: fn),
                   hostFunctionType: eponymType))

proc runtimeReferenceId*(value: Value): int =
  ## Return the neutral reference head if runtime evaluation is stuck on one.
  ## Used by the embedding boundary to report missing host postulate bindings.
  if value.whnf.kind == wRef: value.whnf.refId else: -1

proc vNatLit*(n: int): Value =
  ## Construct a primitive Nat value for host/runtime adapters.
  if n < 0:
    raise newException(ValueError, "Nat cannot be negative")
  Value(syn: tmNatLit(n), whnf: Whnf(kind: wNatLit, natLitVal: n))

proc pairValue*(first, second: Value): Value =
  ## Construct a runtime Eponym pair for explicit structural codecs. As with
  ## opaque host boxes, the synthetic term is only a placeholder: the Sigma
  ## type was checked before the runtime call and is not reconstructed here.
  Value(syn: tStar(),
        whnf: Whnf(kind: wPair, fstV: first, sndV: second))

proc unitValue*(): Value =
  ## Construct the terminal unit value used by generated record codecs.
  Value(syn: tTt(), whnf: Whnf(kind: wConst, c: cVoid))

## --- codegen support (Issue #329: naive Value-level backend) -----------------
## The compiled procs emitted by `codegen.nim` construct `Value`s directly
## instead of walking `Term`s through the `evalWhnf` dispatch loop. These
## helpers mirror the corresponding `evalWhnf` cases; every one keeps a
## non-nil `syn` so runtime paths that fall back to syntax (e.g.
## `inferRuntimeValueType`) keep working.

proc constValue*(c: Const): Value =
  ## A constant value (`tC` case).
  Value(syn: tmC(c), whnf: Whnf(kind: wConst, c: c))

proc natSingValue*(n: int): Value =
  ## A singleton-Nat-type value (`tNatSing` case).
  Value(syn: tmNatSing(n), whnf: Whnf(kind: wNatSing, natSingVal: n))

proc postulateValue*(refId: int, bindings: RuntimeBindings): Value =
  ## What `evalWhnf` produces for a postulate or data-constructor `tR`
  ## node: the bound implementation's head when one is installed, otherwise
  ## a neutral reference with an empty spine. The synthetic `syn` keeps the
  ## real refId so global lookups by refId keep working.
  let r = Term(kind: tR, refId: refId, refTyp: nil, refIsDefn: false,
               refVal: nil)
  if refId in bindings:
    Value(syn: r, whnf: bindings[refId].whnf)
  else:
    Value(syn: r, whnf: Whnf(kind: wRef, refId: refId, spine: newSeq[ElimV]()))

proc neutralRefValue*(syn: Term, refId: int): Value =
  ## A neutral reference value headed by `refId` (issue #329: lets compiled
  ## code resolve non-compiled definitions by refId without touching the
  ## private `Whnf` variant fields from another module).
  Value(syn: syn, whnf: Whnf(kind: wRef, refId: refId, spine: newSeq[ElimV]()))

proc stuckElim*(elimId: int, args: seq[Value]): Value =
  ## A stuck eliminator application: the neutral `wRef` the interpreter's
  ## `fireRed` produces when a fully-applied eliminator's scrutinee is not
  ## constructor-headed (or projects on the scrutinee).
  var spine = newSeq[ElimV](args.len)
  for i, a in args:
    spine[i] = ElimV(kind: eApp, arg: a)
  let r = Term(kind: tR, refId: elimId, refTyp: nil, refIsDefn: true,
               refVal: nil)
  Value(syn: r, whnf: Whnf(kind: wRef, refId: elimId, spine: spine))

proc piValue*(dom: Value, adv: string, qty: Quantity,
              body: proc(x: Value): Value {.closure.}): Value =
  ## A Pi type as a value (`tPi` case): the scope body is already compiled
  ## to a host closure, like `evalScope` but without the term walk.
  let syn = if dom.syn.isNil: nil else: tmPi(dom.syn, adv, nil, qty = qty)
  Value(syn: syn,
        whnf: Whnf(kind: wPi, dom: dom,
                   tscope: ScoVal(syn: Scope(adv: adv, bdy: nil), fn: body),
                   qty: qty))

proc siValue*(dom: Value, adv: string, qty: Quantity,
              body: proc(x: Value): Value {.closure.}): Value =
  ## A Sigma type as a value (`tSi` case).
  let syn = if dom.syn.isNil: nil else: tmSi(dom.syn, adv, nil, qty = qty)
  Value(syn: syn,
        whnf: Whnf(kind: wSi, dom: dom,
                   tscope: ScoVal(syn: Scope(adv: adv, bdy: nil), fn: body),
                   qty: qty))

type HostBox[T] = ref object of RootObj
  value: T

proc toHostValue*[T](hostValue: T): Value =
  ## Box any Nim value as an opaque runtime value for passage to a host
  ## postulate. Eponym cannot inspect the payload.
  let box = HostBox[T](value: hostValue)
  Value(syn: tStar(),
        whnf: Whnf(kind: wHost, hostPayload: RootRef(box),
                   hostTypeName: name(T), hostEponymType: nil))

proc toHostValueWithType*[T](hostValue: T, eponymType: Value): Value =
  ## Box a mapped Nim value and retain the Eponym type supplied by the
  ## explicit runtime mapping. The synthetic neutral syntax is used only by
  ## runtime type inference; the payload remains opaque to Eponym.
  let box = HostBox[T](value: hostValue)
  let hostTerm = if eponymType.isNil:
    tStar()
  else:
    Term(kind: tR, refId: -1, refTyp: eponymType,
      refIsDefn: false, refVal: nil)
  Value(syn: hostTerm,
        whnf: Whnf(kind: wHost, hostPayload: RootRef(box),
                   hostTypeName: name(T), hostEponymType: eponymType))

func sameHostType*[A, B](): bool =
  ## Exact generic type-name comparison for generated `when` branches. Nim's
  ## `is` relation also accepts object subtypes, which can select the wrong
  ## Eponym mapping when a mapped type inherits from another mapped type.
  name(A) == name(B)

proc valueToHost*[T](value: Value): T =
  ## Recover a value previously boxed with toHostValue[T]. Both the recorded
  ## Nim type name and runtime box type are checked before unboxing.
  if value.whnf.kind != wHost:
    raise newException(ValueError, "runtime value is not an opaque Nim value")
  if value.whnf.hostTypeName != name(T):
    raise newException(ValueError,
      "opaque Nim value has type " & value.whnf.hostTypeName &
      ", not " & name(T))
  if not (value.whnf.hostPayload of HostBox[T]):
    raise newException(ValueError, "opaque Nim value box type mismatch")
  cast[HostBox[T]](value.whnf.hostPayload).value

proc validatePostulateValueShape*(value: Value, postulateName: string,
                                  argumentIndex: int, expectedShape: string,
                                  functionExpected = false,
                                  expectedHostType = "") =
  ## Named, macro-emitted checks for the raw Value postulate boundary.
  ## These are deliberately descriptive assertions, not type-indexed boxes:
  ## the Value representation remains universal while the generated adapter
  ## records the checked binder shape at its boundary.
  if functionExpected:
    if value.isNil or value.whnf.kind notin {wLam, wLam0, wHost}:
      raise newException(ValueError, "bindPostulateValue '" & postulateName &
        "' argument " & $argumentIndex &
        " shape mismatch: expected function (" & expectedShape & ")")
    return
  if expectedHostType.len > 0:
    if value.isNil or value.whnf.kind != wHost or
        value.whnf.hostTypeName != expectedHostType:
      let actual = if value.isNil: "nil"
        elif value.whnf.kind == wHost: value.whnf.hostTypeName
        else: $value.whnf.kind
      raise newException(ValueError, "bindPostulateValue '" & postulateName &
        "' argument " & $argumentIndex & " shape mismatch: expected opaque " &
        expectedHostType & ", got " & actual)
  elif expectedShape.len > 0 and (value.isNil or
      ((expectedShape == "Int") and value.whnf.kind notin {wInt, wRef}) or
      ((expectedShape == "Nat") and
       value.whnf.kind notin {wNatLit, wNatSing, wRef}) or
      ((expectedShape == "Bool") and
       value.whnf.kind notin {wConst, wRef})):
    # Neutrals (wRef) are never rejected: an unreduced value is not provably
    # wrong-shaped, and the elaborator already type-checked the program.
    # This check is defense-in-depth against host-author and representation
    # mistakes, so it only fires on definite mismatches.
    raise newException(ValueError, "bindPostulateValue '" & postulateName &
      "' argument " & $argumentIndex &
      " shape mismatch: expected " & expectedShape)

proc vPrim*(op: PrimOp, ty: Term): Value =
  ## A primitive Int operation, accumulating args (Experiment 11).
  Value(syn: tmPrim(op, ty), whnf: Whnf(kind: wPrim, op: op, pargs: @[]))

proc vPi(dom: Value, sc: ScoVal, qty = qOmega): Value =
  Value(syn: tmPi(dom.syn, sc.syn.adv, sc.syn.bdy, false, false, qty),
        whnf: Whnf(kind: wPi, dom: dom, tscope: sc, qty: qty))
proc runtimeArrowType*(domain, codomain: Value): Value =
  ## Construct a non-dependent function type for host-side runtime checks.
  if domain.isNil or codomain.isNil:
    raise newException(ValueError, "cannot build an incomplete Pi type")
  let scope = Scope(adv: "_", bdy: codomain.syn)
  vPi(domain, ScoVal(syn: scope,
    fn: proc(_: Value): Value = codomain))
proc runtimeDependentPiType*(domain, argument, codomain: Value,
    codomainFn: proc(argument: Value): Value {.closure.}): Value =
  ## Build a dependent Pi runtime type after probing its codomain with a fresh
  ## parameter. The supplied function remains the authoritative scope.
  if domain.isNil or argument.isNil or codomain.isNil or
      codomainFn.isNil or argument.whnfKind != wRef:
    raise newException(ValueError, "cannot build an incomplete dependent Pi")
  let scope = abstractR(argument.whnfRefId, "_", codomain.syn)
  vPi(domain, ScoVal(syn: scope, fn: codomainFn))
proc vSi(dom: Value, sc: ScoVal, qty = qOmega): Value =
  Value(syn: tmSi(dom.syn, sc.syn.adv, sc.syn.bdy, false, false, qty),
        whnf: Whnf(kind: wSi, dom: dom, tscope: sc, qty: qty))
proc runtimeSigmaType*(domain, codomain: Value): Value =
  ## Construct a non-dependent Sigma type for runtime validation of host
  ## values represented by pairs.
  if domain.isNil or codomain.isNil:
    raise newException(ValueError, "cannot build an incomplete Sigma type")
  let scope = Scope(adv: "_", bdy: codomain.syn)
  vSi(domain, ScoVal(syn: scope,
    fn: proc(_: Value): Value = codomain))
proc runtimeDependentSigmaType*(domain, argument, codomain: Value,
    codomainFn: proc(argument: Value): Value {.closure.}): Value =
  ## Build a dependent Sigma runtime type after probing its codomain with a
  ## fresh parameter. The supplied function remains the authoritative scope.
  if domain.isNil or argument.isNil or codomain.isNil or
      codomainFn.isNil or argument.whnfKind != wRef:
    raise newException(ValueError,
      "cannot build an incomplete dependent Sigma")
  let scope = abstractR(argument.whnfRefId, "_", codomain.syn)
  vSi(domain, ScoVal(syn: scope, fn: codomainFn))

proc vAbsurd(): Value =
  eval(tmPi(tStar(), "T", vv(0)), @[])   # Pi(T:? ). T, as in the paper

## --- the typechecker (§§6.5, 6.7) ----------------------------------------------

proc numeralChainEq(k: int, v: Value, zeroId, sucId: int): bool =
  ## True iff the value v denotes the numeral k: either a matching
  ## wNatLit, or a chain of exactly k suc applications (identified by
  ## the given refIds) bottoming out at zero (bare) or wNatLit(0).
  ## The refIds are verified at each layer, so this is sound without
  ## any well-typedness assumption about v.
  var kk = k
  var vv = v
  while true:
    case vv.whnf.kind
    of wNatLit:
      return vv.whnf.natLitVal == kk
    of wRef:
      if vv.whnf.spine.len == 1 and vv.whnf.spine[0].kind == eApp and
          vv.whnf.refId == sucId and kk > 0:
        kk -= 1
        vv = vv.whnf.spine[0].arg
      elif vv.whnf.spine.len == 0 and vv.whnf.refId == zeroId and kk == 0:
        return true
      else:
        return false
    else:
      return false

proc infer*(s: var Supply, t: Term, qtySubsumption = false): Value
proc check*(s: var Supply, ty: Value, t: Term, qtySubsumption = false): Value
proc synth(s: var Supply, t: Term,
           qtySubsumption = false): tuple[val: Value, typ: Value]
proc areEqual*(s: var Supply, ty, a, b: Value, qtySubsumption = false)
proc structuralEq(s: var Supply, a, b: Value, qtySubsumption = false)
proc isPi(v: Value): tuple[dom: Value, sc: ScoVal]
proc isSi(v: Value): tuple[dom: Value, sc: ScoVal]
proc isZero(v: Value)

proc isPi(v: Value): tuple[dom: Value, sc: ScoVal] =
  if v.whnf.kind == wPi: (v.whnf.dom, v.whnf.tscope)
  else: raise newException(ValueError, "not a Pi type: " & $v.syn)

proc isSi(v: Value): tuple[dom: Value, sc: ScoVal] =
  if v.whnf.kind == wSi: (v.whnf.dom, v.whnf.tscope)
  else: raise newException(ValueError, "not a Sigma type: " & $v.syn)

proc isZero(v: Value) =
  if not (v.whnf.kind == wConst and v.whnf.c == cZero):
    raise newException(ValueError, "not the empty type: " & $v.syn)

proc synth(s: var Supply, t: Term,
           qtySubsumption = false): tuple[val: Value, typ: Value] =
  when ElabProfile: inc kernSynth
  let ty = infer(s, t, qtySubsumption)
  (eval(t, @[]), ty)

proc subsumes*(s: var Supply, inf, exp: Value): bool =
  when ElabProfile: inc kernSubsumes
  ## Issue #74: definitional subsumption — the core's only subtyping.
  ## inf <: exp: the singleton base rule (tNatSing(k) <: Nat), covariant
  ## through Pi codomains and Sigma components, definitional equality
  ## everywhere else. Decidable and structural; directional (inferred <:
  ## expected), unlike the symmetric areEqual.
  ## Issue #52: universe cumulativity is also a subsumption rule:
  ## `Type i` <: `Type j` iff i <= j; the legacy `?` (wConst cStar)
  ## admits any universe.
  let iw = inf.whnf
  let ew = exp.whnf
  if iw.kind == wType:
    if ew.kind == wType: return iw.lvl <= ew.lvl
    if ew.kind == wConst and ew.c == cStar: return true
  if iw.kind == wNatSing:
    if s.natTypeRefId >= 0 and ew.kind == wRef and
        ew.refId == s.natTypeRefId and ew.spine.len == 0:
      return true
    # else fall through to definitional equality below
  if iw.kind == wPi and ew.kind == wPi:
    try:
      areEqual(s, vStar(), iw.dom, ew.dom)  # domains invariant
    except ValueError:
      return false
    let x = freshPara(s, ew.dom)
    return subsumes(s, iw.tscope.fn(x), ew.tscope.fn(x))
  if iw.kind == wSi and ew.kind == wSi:
    try:
      areEqual(s, vStar(), iw.dom, ew.dom)
    except ValueError:
      return false
    let x = freshPara(s, ew.dom)
    return subsumes(s, iw.tscope.fn(x), ew.tscope.fn(x))
  try:
    areEqual(s, vStar(), exp, inf)
    return true
  except ValueError:
    return false

proc subsumeSing*(s: var Supply, inf, exp: Value, natVal: Value): bool =
  ## Issue #223: the elaborator's directional singleton subsumption —
  ## mirrors the singleton part of `subsumes` above (which the kernel's
  ## `check` implements): tNatSing(k) <: Nat, covariant through Pi
  ## codomains and Sigma components. `natVal` is the evaluated `Nat`
  ## type (nil when the elaborator's globals lack it); the universe
  ## cumulativity part of `subsumes` is deliberately NOT mirrored — the
  ## elaborator keeps its own #52 level machinery.
  ## Returns false when no singleton rule fires, so the caller falls
  ## through to ordinary symmetric conversion. Domains stay invariant
  ## (plain areEqual, as the kernel demands), so the elaborator accepts
  ## only what the kernel's audit accepts.
  let iw = inf.whnf
  let ew = exp.whnf
  if iw.kind == wNatSing:
    if ew.kind == wNatSing: return iw.natSingVal == ew.natSingVal
    if not natVal.isNil:
      try:
        areEqual(s, vStar(), natVal, exp)
        return true
      except ValueError:
        discard
    return false
  if iw.kind == wPi and ew.kind == wPi:
    try:
      areEqual(s, vStar(), iw.dom, ew.dom)  # domains invariant
    except ValueError:
      return false
    let x = freshPara(s, ew.dom)
    return subsumeSing(s, iw.tscope.fn(x), ew.tscope.fn(x), natVal)
  if iw.kind == wSi and ew.kind == wSi:
    try:
      areEqual(s, vStar(), iw.dom, ew.dom)  # domains invariant
    except ValueError:
      return false
    let x = freshPara(s, ew.dom)
    return subsumeSing(s, iw.tscope.fn(x), ew.tscope.fn(x), natVal)
  false

proc checkDirected(s: var Supply, ty: Value, t: Term,
                   qtySubsumption: bool): Value =
  ## Expected-directed kernel check for pair and lambda terms (#805).
  ## Synthesis cannot type every pair the elaborator accepts: a pair's
  ## synthesized Sigma is non-dependent, so `(n, xs)` never converts
  ## against `Sig(k: Nat, Vec[Nat, k])`, and a literal first component
  ## has no synthesized type at all. Checking the components against
  ## the expected Sigma (second against the codomain instantiated with
  ## the first) is the bidirectional rule; the pair's own stored
  ## codomain scope must still agree with the expected one, so the
  ## audit is not weakened. Lambdas recurse so a pair under a binder
  ## is reached. Only invoked when synth+convert has already failed,
  ## so previously accepted terms take the unchanged path.
  if t.kind == tPair and ty.whnf.kind == wSi:
    let x = freshPara(s, ty.whnf.dom)
    areEqual(s, vStar(), eval(instantiate(t.pScope, x), @[]),
             ty.whnf.tscope.fn(x), qtySubsumption)
    let fstV = check(s, ty.whnf.dom, t.pFst, qtySubsumption)
    discard check(s, ty.whnf.tscope.fn(fstV), t.pSnd, qtySubsumption)
    return eval(t, @[])
  if t.kind == tLam and ty.whnf.kind == wPi:
    let qtyFits = t.qty == ty.whnf.qty or
      (qtySubsumption and ty.whnf.qty == qOmega and
       t.qty in {q0, q1})
    if not qtyFits:
      raise newException(ValueError, "quantity mismatch: " & $t.qty &
        " vs " & $ty.whnf.qty)
    discard check(s, vStar(), t.dom, qtySubsumption)
    areEqual(s, vStar(), eval(t.dom, @[]), ty.whnf.dom)
    let x = freshPara(s, ty.whnf.dom)
    discard check(s, ty.whnf.tscope.fn(x), instantiate(t.scope, x),
                  qtySubsumption)
    return eval(t, @[])
  raise newException(ValueError,
    "no expected-directed rule for this term against " & $ty.syn)

proc check*(s: var Supply, ty: Value, t: Term, qtySubsumption = false): Value =
  when ElabProfile: inc kernCheck
  profilePhase(epKernel):
      # Experiment 11: primitives are trusted from the elaborator; the
      # elaborator already assigned the correct type (Int or Int->Int->Int).
      if t.kind == tInt or t.kind == tPrim or t.kind == tNatLit:
        return eval(t, @[])
      try:
        let r = synth(s, t, qtySubsumption)
        # Issues #74/#52: definitional subsumption (subsumes) in place of
        # the bare symmetric check. #74: a term whose inferred type is a
        # singleton (or a Pi/Sigma built over one) checks against the
        # widened expected type. #52: universe cumulativity (`Type i` <:
        # `Type j` for i <= j; the internal legacy sort admits any universe) is a
        # subsumption rule too. When subsumption fails, areEqual raises the
        # standard mismatch error, so failure behavior is unchanged.
        # Issue #84: with qtySubsumption, fall back to the directional
        # q0 <= w rule in (inferred, expected) order (a synthesized-erased
        # binder against an unrestricted ascription). Acceptance is the
        # union: subsumes is tried first so cumulativity and singleton
        # widening keep working on the quantity-aware path too; without
        # the flag the comparison stays exact.
        if not subsumes(s, r.typ, ty):
          when ElabProfile: inc kernSubsumesFail
          if qtySubsumption:
            areEqual(s, vStar(), r.typ, ty, qtySubsumption = true)
          else:
            areEqual(s, vStar(), ty, r.typ)
        r.val
      except ValueError as e:
        # Issue #805: synth+convert cannot audit dependent pair
        # construction; try the expected-directed pair/lambda rules
        # before giving up. Their failure re-raises the original error.
        try:
          checkDirected(s, ty, t, qtySubsumption)
        except ValueError:
          raise e

proc structuralEq(s: var Supply, a, b: Value, qtySubsumption = false) =
  ## structural equality on weak-head forms, with eta for lambdas vs neutrals
  ## Issue #115: a wNatLit(k) is definitionally suc^k(zero) (Issue #93), so
  ## when one side is a literal and the other is a suc-chain, compare as
  ## numerals via the Nat constructors registered on the supply (see the
  ## Supply type). The refIds are verified, so no well-typedness
  ## assumption is needed. While unset, comparison stays strict.
  ##
  ## Issues #84/#371: in inferred-vs-expected checking, q0 and q1 Pi
  ## implementations may satisfy a qOmega contract. The relation is
  ## covariant through Pi codomains only: Pi domains and nominal constructor
  ## arguments remain exact. Sigma quantities keep the existing q0-only rule.
  if a.whnf.kind == wNatLit and b.whnf.kind != wNatLit and
      s.natSucRefId >= 0 and s.natZeroRefId >= 0:
    if numeralChainEq(a.whnf.natLitVal, b, s.natZeroRefId, s.natSucRefId): return
  if b.whnf.kind == wNatLit and a.whnf.kind != wNatLit and
      s.natSucRefId >= 0 and s.natZeroRefId >= 0:
    if numeralChainEq(b.whnf.natLitVal, a, s.natZeroRefId, s.natSucRefId): return
  if a.whnf.kind != b.whnf.kind:
    ## Issue #52: the legacy `?` is convertible with `Type 0` -- both are
    ## the bottom universe, so the elaborator's `?`-classified types and
    ## the kernel's level-0 Pis/Sigmas agree. The stratified hierarchy
    ## above stays strict (`Type 0` =/= `Type 1`).
    if a.whnf.kind == wConst and a.whnf.c == cStar and
        b.whnf.kind == wType and b.whnf.lvl == 0: return
    if b.whnf.kind == wConst and b.whnf.c == cStar and
        a.whnf.kind == wType and a.whnf.lvl == 0: return
    let aIsLam = a.whnf.kind in {wLam, wLam0}
    let bIsLam = b.whnf.kind in {wLam, wLam0}
    if aIsLam and (bIsLam or b.whnf.kind == wRef):
      let x = freshPara(s, nil)
      structuralEq(s, vApp(a, x), vApp(b, x), qtySubsumption)
      return
    if bIsLam and a.whnf.kind == wRef:
      let x = freshPara(s, nil)
      structuralEq(s, vApp(a, x), vApp(b, x), qtySubsumption)
      return
    raise newException(ValueError, "mismatch: " & $a.syn & " vs " & $b.syn)
  case a.whnf.kind
  of wConst:
    if a.whnf.c != b.whnf.c:
      raise newException(ValueError, "constant mismatch")
  of wType:
    ## Issue #52: universes compare by level; cumulativity is directional
    ## and lives in `check`, not here.
    if a.whnf.lvl != b.whnf.lvl:
      raise newException(ValueError, "universe level mismatch: Type " &
        $a.whnf.lvl & " vs Type " & $b.whnf.lvl)
  of wPi, wSi:
    let inferredUseFitsOmega = qtySubsumption and
      b.whnf.qty == qOmega and
      (a.whnf.qty == q0 or
       (a.whnf.kind == wPi and a.whnf.qty == q1))
    if a.whnf.qty != b.whnf.qty and not inferredUseFitsOmega:
      raise newException(ValueError, "quantity mismatch: " & $a.whnf.qty &
        " vs " & $b.whnf.qty)  # Issue #66: Pi/Sigma binder quantities are
                               # part of the type. Issues #84/#371 permit
                               # only q0/q1 <= qOmega for inferred Pi values.
    structuralEq(s, a.whnf.dom, b.whnf.dom, false)
    let x = freshPara(s, a.whnf.dom)
    structuralEq(s, a.whnf.tscope.fn(x), b.whnf.tscope.fn(x), qtySubsumption)
  of wLam:
    let x = freshPara(s, nil)
    structuralEq(s, a.whnf.lscope.fn(x), b.whnf.lscope.fn(x), false)
  of wLam0:
    structuralEq(s, a.whnf.nullaryFn(), b.whnf.nullaryFn(), false)
  of wPair:
    structuralEq(s, a.whnf.fstV, b.whnf.fstV, false)
    structuralEq(s, a.whnf.sndV, b.whnf.sndV, false)
  of wRef:
    if a.whnf.refId != b.whnf.refId or a.whnf.spine.len != b.whnf.spine.len:
      raise newException(ValueError, "neutral mismatch: " & $a.syn & " vs " & $b.syn)
    for i in 0 ..< a.whnf.spine.len:
      let ea = a.whnf.spine[i]
      let eb = b.whnf.spine[i]
      if ea.kind != eb.kind:
        raise newException(ValueError, "spine mismatch")
      if ea.kind == eApp:
        structuralEq(s, ea.arg, eb.arg, false)
  of wRed:
    ## partially applied eliminators: same eliminator, same accumulated args
    ## (fully applied stuck eliminators are rebuilt as wRef by applyWhnf)
    if a.whnf.elimId != b.whnf.elimId or a.whnf.args.len != b.whnf.args.len:
      raise newException(ValueError, "eliminator mismatch")
    for i in 0 ..< a.whnf.args.len:
      structuralEq(s, a.whnf.args[i], b.whnf.args[i], false)
  of wInt:
    if a.whnf.intVal != b.whnf.intVal:
      raise newException(ValueError, "integer mismatch")
  of wNatLit:
    if a.whnf.natLitVal != b.whnf.natLitVal:
      raise newException(ValueError, "nat literal mismatch")
  of wNatSing:
    if a.whnf.natSingVal != b.whnf.natSingVal:
      raise newException(ValueError, "nat singleton mismatch")
  of wPrim:
    if a.whnf.op != b.whnf.op or a.whnf.pargs.len != b.whnf.pargs.len:
      raise newException(ValueError, "primitive op mismatch")
    for i in 0 ..< a.whnf.pargs.len:
      structuralEq(s, a.whnf.pargs[i], b.whnf.pargs[i], false)
  of wHost:
    raise newException(ValueError,
      "opaque Nim values cannot participate in Eponym conversion")

proc areEqual*(s: var Supply, ty, a, b: Value, qtySubsumption = false) =
  ## type-directed conversion (§6.7). Exported for the elaborator's
  ## conversion check (Experiment 5b); raises ValueError
  ## on mismatch, like the rest of the core.
  case ty.whnf.kind
  of wConst:
    let c = ty.whnf.c
    if c == cOne or c == cZero:
      return  # proof-irrelevant: no need to look
    structuralEq(s, a, b, qtySubsumption)
  of wPi:
    let x = freshPara(s, ty.whnf.dom)
    areEqual(s, ty.whnf.tscope.fn(x), vApp(a, x), vApp(b, x), qtySubsumption)
  of wSi:
    areEqual(s, ty.whnf.dom, vFst(a), vFst(b), qtySubsumption)
    areEqual(s, ty.whnf.tscope.fn(vFst(a)), vSnd(a), vSnd(b), qtySubsumption)
  else:
    structuralEq(s, a, b, qtySubsumption)

proc univIdx*(u: Value): int =
  ## Issue #52: the level index of a universe *value*: `Type l` -> l,
  ## internal legacy sort -> 0. Raises if `u` is not a universe. Exported for the
  ## elaborator's cumulativity fast path and Pi/Sigma formation levels.
  case u.whnf.kind
  of wType: u.whnf.lvl
  of wConst:
    if u.whnf.c == cStar: 0
    else: raise newException(ValueError, "not a universe: " & $u.syn)
  else: raise newException(ValueError, "not a universe: " & $u.syn)

proc infer*(s: var Supply, t: Term, qtySubsumption = false): Value =
  when ElabProfile: inc kernInfer
  ## Issue #84: `qtySubsumption` threads the elaborator's inferred-vs-expected
  ## conversion relation through the kernel re-check. The flag is passed to
  ## every nested `check`/`infer`/`synth`, so all positions use the same
  ## directional q0 ≤ ω rule as the top-level comparison in `check`.
  ## (At the top level of a well-formedness check — against `?` — the flag
  ## is inert: universes have no binder quantities. It matters for the
  ## nested term-against-type checks inside the inferred type, e.g. an
  ## application in an ascribed type whose argument was validated with
  ## subsumption during elaboration.)
  ## infer implements the typing rules of Fig. 6.2, syntax-directed (§6.5.1).
  ## Terms are always closed here: binders are instantiated with fresh
  ## parameters on entry, so the V case never arises.
  ## Issue #52: exported so the elaborator can read off the universe
  ## classifying an elaborated type-term (Pi/Sigma formation levels).
  case t.kind
  of tR: t.refTyp
  of tV:
    raise newException(ValueError, "bound variable escaped into infer")
  of tC:
    case t.c
    of cStar: vStar()
    of cOne: vStar()
    of cVoid: vOne()
    of cZero: vStar()
  of tType:
    ## Issue #52: `Type l : Type (l+1)`.
    vType(t.lvl + 1)
  of tInt:
    raise newException(ValueError,
      "cannot infer type of integer literal (elaborator must assign Int type)")
  of tNatLit:
    raise newException(ValueError,
      "cannot infer type of nat literal (elaborator must assign Nat type)")
  of tNatSing:
    vStar()  # Issue #74: a singleton is a type; its type is ?
  of tPrim:
    eval(t.primTy, @[])
  of tPi, tSi:
    # check(vStar, dom) synth's the domain and discards its type; capture
    # it instead of re-inferring domV.syn below (the same infer, run
    # twice per Pi/Sigma formation). The subsumption test replicates
    # check's exactly, including its failure error via areEqual.
    var domV: Value
    var domTyp: Value
    if t.dom.kind in {tInt, tPrim, tNatLit}:
      # check's trusted-literal early return has no synthesized type to
      # capture; keep the original path for these (never a Pi domain in
      # elaborator output, but infer is also a standalone kernel entry).
      domV = check(s, vStar(), t.dom, qtySubsumption)
      domTyp = infer(s, domV.syn, qtySubsumption)
    else:
      let domSynth = synth(s, t.dom, qtySubsumption)
      if not subsumes(s, domSynth.typ, vStar()):
        if qtySubsumption:
          areEqual(s, vStar(), domSynth.typ, vStar(), qtySubsumption = true)
        else:
          areEqual(s, vStar(), vStar(), domSynth.typ)
      domV = domSynth.val
      domTyp = domSynth.typ
    let x = freshPara(s, domV)
    let bodyTyV = infer(s, instantiate(t.scope, x), qtySubsumption)
    discard check(s, vStar(), bodyTyV.syn, qtySubsumption)
    ## Issue #52: Pi/Sigma formation takes the max of the domain and
    ## codomain universe levels. The domain contributes the level of the
    ## universe classifying it; the codomain contributes the index of
    ## its inferred type directly. Legacy `?`-based types stay at
    ## level 0.
    vType(max(univIdx(domTyp), univIdx(bodyTyV)))
  of tLam:
    let domV = check(s, vStar(), t.dom, qtySubsumption)
    let x = freshPara(s, domV)
    let ranV = infer(s, instantiate(t.scope, x), qtySubsumption)
    let asc = abstractR(x.syn.refId, t.scope.adv, ranV.syn)
    vPi(domV, ScoVal(syn: asc,
                     fn: proc(v: Value): Value = eval(asc.bdy, @[v])), t.qty)
  of tApp:
    let fty = infer(s, t.fn, qtySubsumption)
    let (dom, sc) = isPi(fty)
    # Issue #84: the argument is checked against the function's (synthesized)
    # domain — an inferred-vs-expected position, so it uses the same
    # conversion relation as the top-level check.
    let av = check(s, dom, t.arg, qtySubsumption)
    sc.fn(av)
  of tPair:
    let pScope = t.pScope
    let pSnd = t.pSnd
    let r = synth(s, t.pFst, qtySubsumption)
    let x = freshPara(s, r.typ)
    discard check(s, vStar(), instantiate(pScope, x), qtySubsumption)
    let rsc = ScoVal(syn: pScope,
                     fn: proc(v: Value): Value = eval(pScope.bdy, @[v]))
    discard check(s, rsc.fn(r.val), pSnd, qtySubsumption)
    vSi(r.typ, rsc)
  of tFst:
    let (dom, _) = isSi(infer(s, t.sub, qtySubsumption))
    dom
  of tSnd:
    let r = synth(s, t.sub, qtySubsumption)
    let (_, sc) = isSi(r.typ)
    sc.fn(vFst(r.val))
  of tAbsurd:
    isZero(infer(s, t.sub, qtySubsumption))
    vAbsurd()
  of tMeta:
    raise newException(ValueError,
      "metavariable ?m" & $t.metaId & " escaped into core inference")
  of tLet:
    let styv = check(s, vStar(), t.letTy, qtySubsumption)
    let sv = check(s, styv, t.letVal, qtySubsumption)
    let x = freshDefn(s, sv, styv)
    let ttyv = infer(s, instantiate(t.letScope, x), qtySubsumption)
    let asc = abstractR(x.syn.refId, t.letScope.adv, ttyv.syn)
    ScoVal(syn: asc, fn: proc(v: Value): Value = eval(asc.bdy, @[v])).fn(sv)

## --- examples (the paper's twice, plus friends) --------------------------------
## Written directly as ASTs -- compare with the HOAS versions in eponym.nim.

# twice : Pi(X:? ). (X -> X) -> X -> X      (paper §6.4)
let twiceT = tmLam(tStar(), "X",
               tmLam(tmPi(vv(0), "x", vv(1)), "f",
                tmLam(vv(1), "x",
                 tmApp(vv(1), tmApp(vv(1), vv(0))))))

# polyId : Pi(X:? ). X -> X
let polyIdT = tmLam(tStar(), "X", tmLam(vv(0), "x", vv(0)))

# const : Pi(A:? ). Pi(B:? ). A -> B -> A
let constT = tmLam(tStar(), "A",
               tmLam(tStar(), "B",
                tmLam(vv(1), "a",
                 tmLam(vv(2), "b", vv(1)))))

let sig11T = tmSi(tOne(), "_", tOne())   # Sigma(_:1). 1

# pairSwap : Pi(p: Sigma(_:1). 1). Sigma(_:1). 1
let pairSwapT = tmLam(sig11T, "p",
                   tmPair(tmFst(vv(0)), tmSnd(vv(0)), "_", tOne()))

# let x = <> : 1 in x
let letT = tmLet(tTt(), tOne(), "x", vv(0))

## --- tests --------------------------------------------------------------------

when isMainModule:
  var tcSupply = Supply()  # explicit fresh-name supply (no globals)
  echo "--- records (the AST is the view) ---"
  echo "twice    : ", $twiceT
  echo "pairSwap : ", $pairSwapT

  echo "--- evaluation tests ---"
  proc isVoid(v: Value): bool =
    v.whnf.kind == wConst and v.whnf.c == cVoid

  # twice 1 (λx:1. x) <> ==> <>
  let e1 = eval(tmApp(tmApp(tmApp(twiceT, tOne()),
                            tmLam(tOne(), "x", vv(0))), tTt()), @[])
  assert isVoid(e1)
  echo "ok: twice 1 (λx:1. x) <> ==> hi"

  # polyId 1 <> ==> <>
  let e2 = eval(tmApp(tmApp(polyIdT, tOne()), tTt()), @[])
  assert isVoid(e2)
  echo "ok: polyId 1 <> ==> hi"

  # const 1 1 <> <> ==> <>
  let e3 = eval(tmApp(tmApp(tmApp(tmApp(constT, tOne()), tOne()), tTt()), tTt()), @[])
  assert isVoid(e3)
  echo "ok: const 1 1 <> <> ==> hi"

  # fst/snd of <tt;tt>
  let pr = tmPair(tTt(), tTt(), "_", tOne())
  assert isVoid(eval(tmFst(pr), @[]))
  assert isVoid(eval(tmSnd(pr), @[]))
  echo "ok: fst/snd of <hi;hi>"

  # pairSwap <tt;tt> ==> <tt;tt>
  let e5 = eval(tmApp(pairSwapT, pr), @[])
  assert isVoid(vFst(e5)) and isVoid(vSnd(e5))
  echo "ok: pairSwap <hi;hi>"

  # let x = <> : 1 in x ==> <>
  assert isVoid(eval(letT, @[]))
  echo "ok: let x = <> : 1 in x ==> hi"

  # Pi(x:1). 1 evaluates to a Pi value
  let ty = eval(tmPi(tOne(), "x", tOne()), @[])
  assert ty.whnf.kind == wPi
  echo "ok: Pi(x:1). 1 evaluates to a Pi value"

  echo "--- typechecker tests ---"

  # twice checks; inferred type matches Pi(X:? ). (X->X) -> X->X
  let twTy = infer(tcSupply, twiceT)
  echo "twice : ", $twTy.syn
  let arrX = tmPi(vv(0), "x", vv(1))
  let expTwTyT = tmPi(tStar(), "X", tmPi(arrX, "f", tmPi(vv(1), "x", vv(2))))
  areEqual(tcSupply, vStar(), twTy, eval(expTwTyT, @[]))
  echo "ok: twice checks"

  # polyId 1 <> : 1
  let t9t = tmApp(tmApp(polyIdT, tOne()), tTt())
  discard check(tcSupply, vOne(), t9t)
  areEqual(tcSupply, vStar(), infer(tcSupply, t9t), vOne())
  echo "ok: polyId 1 <> : 1"

  proc rejects(t: Term): bool =
    try:
      discard infer(tcSupply, t)
      false
    except ValueError:
      true

  assert rejects(tmApp(polyIdT, tTt())), "polyId <> not rejected"
  echo "ok: polyId <> rejected (argument type mismatch)"
  assert rejects(tmApp(tTt(), tTt())), "<> <> not rejected"
  echo "ok: <> <> rejected (non-function)"
  assert rejects(tmFst(tTt())), "fst <> not rejected"
  echo "ok: fst <> rejected"
  assert rejects(tmAbsurd(tTt())), "absurd <> not rejected"
  echo "ok: absurd <> rejected (non-empty scrutinee)"

  # pairSwap checks
  let psTy = infer(tcSupply, pairSwapT)
  echo "pairSwap : ", $psTy.syn
  echo "ok: pairSwap checks"

  # proof irrelevance for 1: any two inhabitants convertible
  let q1 = freshPara(tcSupply, vOne())
  let q2 = freshPara(tcSupply, vOne())
  areEqual(tcSupply, vOne(), q1, q2)
  echo "ok: proof irrelevance for 1"

  # const checks with the dependent type Pi(A:? ). Pi(B:? ). A -> B -> A
  let cTy = infer(tcSupply, constT)
  echo "const : ", $cTy.syn
  let expCT = tmPi(tStar(), "A",
                tmPi(tStar(), "B",
                 tmPi(vv(1), "a",
                  tmPi(vv(2), "b", vv(3)))))
  areEqual(tcSupply, vStar(), cTy, eval(expCT, @[]))
  echo "ok: const checks"

  echo "--- Issue #52: universe hierarchy tests ---"

  proc isTypeLvl(v: Value, l: int): bool =
    v.whnf.kind == wType and v.whnf.lvl == l

  # Type l : Type (l+1)
  assert isTypeLvl(infer(tcSupply, tmType(0)), 1)
  assert isTypeLvl(infer(tcSupply, tmType(3)), 4)
  echo "ok: Type l : Type (l+1)"

  # Pi/Sigma formation takes max levels: Pi(T: Type 0). T : Type 1
  let piT0 = tmPi(tmType(0), "T", vv(0))
  assert isTypeLvl(infer(tcSupply, piT0), 1)
  echo "ok: Pi(T: Type 0). T : Type 1 (max formation)"
  # Pi(A: Type 1). Pi(B: Type 0). A : Type 2
  let piNest = tmPi(tmType(1), "A", tmPi(tmType(0), "B", vv(1)))
  assert isTypeLvl(infer(tcSupply, piNest), 2)
  echo "ok: nested Pi takes max level 2"
  # Sigma agrees
  assert isTypeLvl(infer(tcSupply, tmSi(tmType(2), "T", vv(0))), 3)
  echo "ok: Sigma(T: Type 2). T : Type 3"

  # legacy `?`-based Pis stay at level 0
  assert isTypeLvl(infer(tcSupply, tmPi(tStar(), "T", vv(0))), 0)
  echo "ok: legacy Pi(T: ?). T : Type 0"

  # cumulativity: Type 0 checks against Type 1; Type 1 does not check
  # against Type 0; Type 0 does not check against itself-as-type
  discard check(tcSupply, vType(1), tmType(0))
  echo "ok: cumulativity Type 0 <= Type 1"
  var cumulFailed = false
  try: discard check(tcSupply, vType(0), tmType(1))
  except ValueError: cumulFailed = true
  assert cumulFailed, "Type 1 <= Type 0 must fail"
  echo "ok: Type 1 not <= Type 0"
  var selfFailed = false
  try: discard check(tcSupply, vType(0), tmType(0))
  except ValueError: selfFailed = true
  assert selfFailed, "Type 0 : Type 0 must fail"
  echo "ok: Type 0 : Type 0 rejected (no Type-in-Type)"

  # the internal legacy sort admits any universe in "is a type" positions
  discard check(tcSupply, vStar(), tmType(5))
  echo "ok: legacy ? admits Type 5"

  # universes are values: eval is the identity on them
  assert isTypeLvl(eval(tmType(2), @[]), 2)
  echo "ok: Type 2 evaluates to a universe value"

  # conversion stays symmetric: Type 0 =/= Type 1 definitionally
  var convFailed = false
  try: areEqual(tcSupply, vStar(), vType(0), vType(1))
  except ValueError: convFailed = true
  assert convFailed, "Type 0 =/= Type 1 must fail"
  echo "ok: Type 0 =/= Type 1 (equality is not cumulative)"

  echo "--- all tests passed ---"
