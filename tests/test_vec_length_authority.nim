## Vec length validation has one authority (#805): the direct entry.
##
## The typed wrapper's elementwise conversion (bakVector, e.g.
## seq[bool] <-> seq[int] under runtimeType(Bool, int)) used to
## re-check the Vec length the direct entry already checks in
## appendBoundaryChecks (data positions) or the invocation adapter
## (callback positions). The conversion rebuilds into a seq of the
## input's length, so it creates no new length obligation; the typed
## re-check was a second comparison and index evaluation per Vec per
## call. An identity-layout Vec already paid only the direct check.
##
## This suite pins both halves: the generated typed wrappers contain
## no length-mismatch raise (the direct procs contain it), and
## wrong lengths still reject at the typed wrapper -- raised by the
## direct entry with the same message -- in argument, result,
## dependent-Sigma, nested-Vec, and callback-result positions.
import eponym_mac
import std/[macros, strutils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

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
  proc idBoolPack(p: Sig(n: Nat, Vec[Bool, n])):
      Sig(n: Nat, Vec[Bool, n]) = p
  proc countNested(m: Nat, n: Nat, xss: Vec[Vec[Bool, n], m]): Nat =
    vecElim[Vec[Bool, n],
      lam(i: Nat) => lam(v: Vec[Vec[Bool, n], i]) => Nat](
      zero,
      lam(i: Nat) => lam(row: Vec[Bool, n]) =>
        lam(tail: Vec[Vec[Bool, n], i]) => lam(ih: Nat) => add(m, add(n, ih)),
      m, xss)
  proc countMakeBoolVec(f: Pi(x: Nat, Vec[Bool, 3])): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => add(boolElim(lam(u: Bool) => Nat, 1, 0, y), ih),
      3, f 0)
  proc sumNatVec(n: Nat, xs: Vec[Nat, n]): Nat =
    add(vecElim[Nat](lam(i: Nat) => lam(v: Vec[Nat, i]) => Nat, zero,
      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add(x, ih),
      n, xs), add(n, zero))
  requireCompiled()

# The direct entries carry their checks. Bool-adapting typed wrappers
# include a private nested body helper, whose own copy of the check is
# the one the wrapper calls; do not count a nested proc as wrapper logic.
proc lengthChecksOutsideNestedProcs(n: NimNode, root = true): int =
  if not root and n.kind == nnkProcDef: return 0
  if n.kind in {nnkStrLit, nnkRStrLit, nnkTripleStrLit} and
      n.strVal.contains("repr Vec length mismatch"):
    inc result
  for child in n:
    result += lengthChecksOutsideNestedProcs(child, false)

macro lengthMismatchRaises(x: typed): untyped =
  ## Count check literals emitted outside wrapper-local helper procedures.
  newLit(lengthChecksOutsideNestedProcs(getImpl(x)))

static:
  doAssert lengthMismatchRaises(countTrue) == 0,
    "typed wrapper must not re-check the Vec length"
  doAssert lengthMismatchRaises(eponymCompiledRepr_countTrue) == 1,
    "direct entry checks the Vec length once"
  doAssert lengthMismatchRaises(idBoolVec) == 0
  doAssert lengthMismatchRaises(idBoolPack) == 0
  doAssert lengthMismatchRaises(countNested) == 0
  doAssert lengthMismatchRaises(countMakeBoolVec) == 0
  # Identity-layout Vec: already one check (the direct entry's).
  doAssert lengthMismatchRaises(sumNatVec) == 0
  doAssert lengthMismatchRaises(eponymCompiledRepr_sumNatVec) == 1

proc expectLengthRejected(message: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = "repr Vec length mismatch" in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert countTrue(2, @[true, false]) == 1
  doAssert eponymCompiledRepr_countTrue(2, @[1, 0]) == 1
  doAssert idBoolVec(2, @[true, false]) == @[true, false]
  doAssert idBoolPack((2, @[true, false])) == (2, @[true, false])
  doAssert countNested(2, 2, @[@[true, false], @[false, true]]) == 8
  doAssert sumNatVec(3, @[1, 2, 3]) == 9

  # Wrong lengths reject at both boundaries in every position; the
  # typed rejection is the direct entry's raise, same message.
  expectLengthRejected("typed argument length", proc() =
    discard countTrue(3, @[true]))
  expectLengthRejected("direct argument length", proc() =
    discard eponymCompiledRepr_countTrue(3, @[1]))
  expectLengthRejected("typed result-position length", proc() =
    discard idBoolVec(3, @[true]))
  expectLengthRejected("direct result-position length", proc() =
    discard eponymCompiledRepr_idBoolVec(3, @[1]))
  expectLengthRejected("typed dependent-Sigma length", proc() =
    discard idBoolPack((3, @[true, false])))
  expectLengthRejected("direct dependent-Sigma length", proc() =
    discard eponymCompiledRepr_idBoolPack((3, @[1, 0])))
  expectLengthRejected("typed nested inner length", proc() =
    discard countNested(2, 2, @[@[true, false], @[true]]))
  expectLengthRejected("direct nested inner length", proc() =
    discard eponymCompiledRepr_countNested(2, 2, @[@[1, 0], @[1]]))
  expectLengthRejected("typed nested outer length", proc() =
    discard countNested(3, 2, @[@[true, false]]))
  expectLengthRejected("identity-layout typed length", proc() =
    discard sumNatVec(2, @[1]))

  let boolTriple: proc(x: int): seq[bool] {.closure.} =
    proc(x: int): seq[bool] = @[true, false, true]
  let boolWrongLength: proc(x: int): seq[bool] {.closure.} =
    proc(x: int): seq[bool] = @[true]
  let boolWrongLengthDirect: proc(x: int): seq[int] {.closure.} =
    proc(x: int): seq[int] = @[1]
  doAssert countMakeBoolVec(boolTriple) == 2
  expectLengthRejected("typed callback-result length", proc() =
    discard countMakeBoolVec(boolWrongLength))
  expectLengthRejected("direct callback-result length", proc() =
    discard eponymCompiledRepr_countMakeBoolVec(boolWrongLengthDirect))

  echo "test_vec_length_authority: one length check, both boundaries reject"
