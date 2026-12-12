## Checked-entry/body split (#805): typed conversion discharges the
## direct scalar check for converted Bool leaves.
##
## Under `runtimeType(Bool, int)` the typed wrapper converts each
## Bool leaf `bool -> 0/1`, canonical by construction, and then the
## direct entry re-validated canonicality of every converted leaf
## (`validateRuntimeBoolIntPayload` per element) -- a second check of
## an obligation the conversion already discharged. Definitions with
## a Bool leaf in a data argument position now also emit a body
## entry (`eponymCompiledRepr_<name>_body`) that omits exactly those
## argument Bool-canonicality checks; the typed wrapper, whose
## adapter plan performed the conversion, calls the body entry. The
## checked entry is unchanged and still rejects noncanonical values
## for direct callers. Everything else stays in both entries: Nat
## nonnegativity (identity surface, nothing discharged), Vec length
## checks (the direct entry is the one length authority), callback
## invocation adapters, and the result scalar check (the typed
## result conversion `int -> bool` is not canonical by construction,
## so the body entry still validates the result before it crosses).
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
  ## Count validator calls in a generated proc's body. The typed
  ## wrapper's body calls the direct/body proc without inlining it,
  ## so a call counted here is one this proc itself emits.
  newLit(getImpl(x).repr.count(name))

static:
  # Checked entries keep every check: argument and result.
  doAssert validatorCalls(eponymCompiledRepr_neg,
    "validateRuntimeBoolIntPayload") == 2
  doAssert validatorCalls(eponymCompiledRepr_countTrue,
    "validateRuntimeBoolIntPayload") == 1
  doAssert validatorCalls(eponymCompiledRepr_idBoolVec,
    "validateRuntimeBoolIntPayload") == 2
  # Body entries discharge the converted argument leaves only: the
  # result check remains where the result carries Bool.
  doAssert validatorCalls(eponymCompiledRepr_neg_body,
    "validateRuntimeBoolIntPayload") == 1
  doAssert validatorCalls(eponymCompiledRepr_countTrue_body,
    "validateRuntimeBoolIntPayload") == 0
  doAssert validatorCalls(eponymCompiledRepr_idBoolVec_body,
    "validateRuntimeBoolIntPayload") == 1
  # Nat checks are identity-surface: nothing discharged, both
  # entries (argument `n` and the Nat result).
  doAssert validatorCalls(eponymCompiledRepr_countTrue_body,
    "validateRuntimeNatPayload") == 2
  doAssert validatorCalls(eponymCompiledRepr_countTrue,
    "validateRuntimeNatPayload") == 2
  # Vec length validation stays with the entry the wrapper calls.
  doAssert validatorCalls(eponymCompiledRepr_countTrue_body,
    "repr Vec length mismatch") == 1
  # The typed wrappers call the body entry, not the checked entry.
  doAssert validatorCalls(neg, "eponymCompiledRepr_neg_body") == 1
  doAssert validatorCalls(countTrue, "eponymCompiledRepr_countTrue_body") == 1
  doAssert validatorCalls(idBoolVec, "eponymCompiledRepr_idBoolVec_body") == 1
  # No Bool data argument: no discharge, wrapper keeps the checked
  # entry (and no body entry is needed).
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
  # negative Nat and wrong Vec length, raised by the body entry.
  expectRejected("typed negative Nat", "Nat", proc() =
    discard countTrue(-1, @[]))
  expectRejected("typed wrong length", "repr Vec length mismatch", proc() =
    discard countTrue(3, @[true]))
  expectRejected("typed negative element Nat", "Nat", proc() =
    discard sumNatVec(2, @[1, -1]))
