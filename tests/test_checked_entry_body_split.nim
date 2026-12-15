## Checked-entry/body split (#805, Gate 4): one validation authority.
##
## The checked direct entry validates every boundary obligation
## (Bool canonicality, Nat domain, Vec length, callback invocation,
## result). A private checked-body entry discharges all of them:
## values inside checked code are canonical (boundary entries,
## postulate forwarders, and callback invocation adapters validate
## on entry; constructors produce canonical values), so internal
## call sites select the body entry instead of re-scanning -- a
## record projection call re-validating the whole record measured
## 2x the identical Sigma scan (docs/boundary-costs.md).
##
## The typed wrapper may select the body entry only when its Bool
## conversion discharged every argument obligation and the result
## carries none; otherwise it keeps the checked entry, which still
## rejects noncanonical values for host callers.
import eponym_mac
import std/[macros, strutils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc neg(b: Bool): Bool = boolElim(lam(x: Bool) => Bool, false, true, b)
  proc countTrue(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Nat, zero,
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) =>
          add(boolElim(lam(b: Bool) => Nat, suc zero, zero, x), ih),
      n, xs)
  proc idBoolVec(n: Nat, xs: Vec[Bool, n]): Vec[Bool, n] =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Vec[Bool, i],
      vecnil[Bool](),
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Vec[Bool, i]) => cons[Bool, i](x, ih),
      n, xs)
  proc sumNatVec(n: Nat, xs: Vec[Nat, n]): Nat =
    add(vecElim[Nat](lam(i: Nat) => lam(v: Vec[Nat, i]) => Nat, zero,
      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add(x, ih),
      n, xs), add(n, zero))
  requireCompiled()

macro validatorCalls(x: typed, name: static string): untyped =
  ## Count validator calls in a generated proc implementation. The
  ## body entry is a separate private proc, so a wrapper that calls
  ## it contains no validator literals of its own.
  newLit(getImpl(x).repr.count(name))

static:
  # Checked entries keep every check: argument and result.
  doAssert validatorCalls(eponymCompiledRepr_neg,
    "validateRuntimeBoolIntPayload") == 2
  doAssert validatorCalls(eponymCompiledRepr_countTrue,
    "validateRuntimeBoolIntPayload") == 1
  doAssert validatorCalls(eponymCompiledRepr_idBoolVec,
    "validateRuntimeBoolIntPayload") == 2
  # Typed wrappers contain no validator literals: they delegate to
  # an entry. `neg`'s result carries a Bool obligation and
  # `countTrue`/`idBoolVec` carry Nat/Vec-length obligations the
  # Bool conversion did not discharge, so all three keep the
  # checked entry (the importing-module test proves the private
  # body entry is inaccessible to host code).
  doAssert validatorCalls(neg,
    "validateRuntimeBoolIntPayload") == 0
  doAssert validatorCalls(countTrue,
    "validateRuntimeBoolIntPayload") == 0
  doAssert validatorCalls(idBoolVec,
    "validateRuntimeBoolIntPayload") == 0
  doAssert validatorCalls(countTrue,
    "validateRuntimeNatPayload") == 0
  doAssert validatorCalls(eponymCompiledRepr_countTrue,
    "validateRuntimeNatPayload") == 2
  # Vec length validation stays with the checked entry.
  doAssert validatorCalls(countTrue,
    "repr Vec length mismatch") == 0
  doAssert validatorCalls(eponymCompiledRepr_countTrue,
    "repr Vec length mismatch") == 1
  # No Bool conversion: wrapper keeps the checked entry even though
  # a body entry exists for checked-body callers.
  doAssert validatorCalls(sumNatVec, "eponymCompiledRepr_sumNatVec") == 1
  doAssert validatorCalls(sumNatVec, "_body") == 0

proc expectRejected(message, needle: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = needle in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert neg(true) == false
  doAssert neg(false) == true
  doAssert countTrue(3, @[true, false, true]) == 2
  doAssert idBoolVec(2, @[true, false]) == @[true, false]
  doAssert sumNatVec(3, @[1, 2, 3]) == 9

  # Direct callers of the checked entry still get canonicality
  # rejection, scalar and element positions.
  expectRejected("direct scalar Bool", "Bool", proc() =
    discard eponymCompiledRepr_neg(2))
  expectRejected("direct element Bool", "Bool", proc() =
    discard eponymCompiledRepr_countTrue(2, @[1, 2]))
  # The typed path still rejects what conversion did not discharge:
  # negative Nat and wrong Vec length, raised by the checked entry.
  expectRejected("typed negative Nat", "Nat", proc() =
    discard countTrue(-1, @[]))
  expectRejected("typed wrong length", "repr Vec length mismatch", proc() =
    discard countTrue(3, @[true]))
  expectRejected("typed negative element Nat", "Nat", proc() =
    discard sumNatVec(2, @[1, -1]))
