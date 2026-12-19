## Bool typed-wrapper allocations (#581 Gate 4).
##
## A scalar Bool-as-int callback argument (`Bool -> Bool` under
## `runtimeType(Bool, int)`) crossed the typed wrapper behind a
## conversion closure -- one closure environment allocated per
## crossing, the last allocation on the Bool callback path after
## the direct entry learned to inline its invocation adapter.
## Codegen now also emits a private surface-callback entry taking
## the callback at its surface spelling (`proc(bool): bool`)
## with the leaf conversions inlined at each invoke site, and
## the typed wrapper passes the host callback through unwrapped
## when the body only invokes it. A Nat result leaf still
## validates per invocation, exactly as the invocation adapter
## did; an escaping or recursively passed-on callback keeps the
## conversion closure. The `Vec[Bool]` typed rebuilds are the
## carrier conversion itself (`seq[bool]` vs `seq[int]`), one
## allocation per direction, and stay.
import std/[macros, strutils]
import eponym_mac
import eponym_embed

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

macro wrapperHasConversionClosure(p: typed): untyped =
  ## Conversion-closure bindings in the emitted wrapper.
  newLit(getImpl(p).repr.count("boundaryCallback"))

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc applyBool(f: Bool -> Bool, b: Bool): Bool = f(b)
  proc applyBoolTwice(f: Bool -> Bool, b: Bool): Bool = f(f(b))
  proc boolToNat(f: Bool -> Nat, b: Bool): Nat = f(b)
  proc natToBool(f: Nat -> Bool, b: Bool): Bool =
    boolElim(lam(u: Bool) => Bool) (f(suc(zero))) (f(zero)) b
  proc curriedBool(f: Bool -> Bool -> Bool, b: Bool): Bool = f(b, b)
  proc ignoreBoolCb(f: Bool -> Bool, b: Bool): Bool = b
  # Escaping: the callback leaves in a Sigma, so the wrapper
  # keeps its conversion closure.
  proc escapeBoolPair(f: Bool -> Bool): Sig(Bool -> Bool, Bool) =
    (f, true)
  # Passed on to another definition at the repr spelling, so
  # no surface entry; the conversion closure stays. (A
  # recursive self-call passing the callback on escapes the
  # same way.)
  proc passBool(f: Bool -> Bool, b: Bool): Bool = applyBool(f, b)
  proc vecBoolCount(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => boolElim(lam(u: Bool) => Nat) (suc ih) ih y,
      n, xs)
  proc idVecBool(n: Nat, xs: Vec[Bool, n]): Sig(Nat, Vec[Bool, n]) =
    (n, xs)
  requireCompiled()

static:
  doAssert wrapperHasConversionClosure(applyBool) == 0,
    "invoke-only Bool callback must not allocate a conversion closure"
  doAssert wrapperHasConversionClosure(applyBoolTwice) == 0,
    "twice-invoked Bool callback inlines conversion at both sites"
  doAssert wrapperHasConversionClosure(boolToNat) == 0,
    "Bool -> Nat callback crosses unwrapped"
  doAssert wrapperHasConversionClosure(natToBool) == 0,
    "Nat -> Bool callback crosses unwrapped"
  doAssert wrapperHasConversionClosure(curriedBool) == 0,
    "curried Bool callback crosses unwrapped"
  doAssert wrapperHasConversionClosure(ignoreBoolCb) == 0,
    "unused Bool callback drops its conversion closure"
  doAssert wrapperHasConversionClosure(escapeBoolPair) > 0,
    "escaping Bool callback keeps its conversion closure"
  doAssert wrapperHasConversionClosure(passBool) > 0,
    "passed-on Bool callback keeps its conversion closure"

when isMainModule:
  # Semantics, typed and direct.
  doAssert applyBool(proc(b: bool): bool = not b, true) == false
  doAssert applyBool(proc(b: bool): bool = not b, false) == true
  doAssert eponymCompiledRepr_applyBool(
    proc(b: int): int = 1 - b, 1) == 0
  doAssert applyBoolTwice(proc(b: bool): bool = not b, true) == true
  doAssert boolToNat(proc(b: bool): int = (if b: 7 else: 3), true) == 7
  doAssert natToBool(proc(n: int): bool = n > 0, true) == true
  doAssert natToBool(proc(n: int): bool = n > 0, false) == false
  doAssert curriedBool(
    proc(a: bool, b: bool): bool = a and b, true) == true
  doAssert curriedBool(
    proc(a: bool, b: bool): bool = a and b, false) == false
  doAssert ignoreBoolCb(proc(b: bool): bool = not b, true) == true
  let escaped = escapeBoolPair(proc(b: bool): bool = not b)
  doAssert escaped[0](true) == false
  doAssert escaped[1] == true
  doAssert passBool(proc(b: bool): bool = not b, true) == false
  doAssert vecBoolCount(3, @[true, false, true]) == 2
  doAssert idVecBool(2, @[true, false]) == (2, @[true, false])

  # Forged callback behavior still rejects at both boundaries:
  # the Nat result leaf validates at the invoke site in the
  # surface entry, and the direct entry is unchanged.
  doAssert rejects(proc() =
    discard boolToNat(proc(b: bool): int = -1, true))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyBool(proc(b: int): int = 2, 1))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyBool(proc(b: int): int = 1 - b, 2))
  # Wrong Vec length still rejects at the typed wrapper.
  doAssert rejects(proc() =
    discard vecBoolCount(2, @[true, false, true]))
  doAssert rejects(proc() =
    discard idVecBool(3, @[true, false]))
