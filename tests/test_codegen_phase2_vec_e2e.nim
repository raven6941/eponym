## End-to-end wrapper test for the Phase 2 representation backend
## (Issue #330 v3: `Vec` as `seq[int]`).
##
## A separate file from `test_codegen_phase2_vec.nim`: both elaborate a
## `vecElim`, and each elaboration emits `eponymElim_vecElim`, so they cannot
## share a module. This file checks the typed wrapper path (`eponymBlock`):
## a `Vec`-typed wrapper must reroute through the repr proc
## (`eponymCompiledRepr_wVMapDouble`) via the identity boundary, and must
## preserve the entry length check.
##
## Call-form lambdas are used: the command-form `lam (v : Vec Int i). ...`
## does not survive blockToEponym's command-lambda converter (the established
## `lam(binder: type) => body` call form comes from test_embedded_macro_forms).
## `vecnil` is the eponymBlock spelling of the `nil` constructor (`nil` is a
## Nim keyword); explicit type/index args use square brackets.

import std/sequtils
import eponym_mac

proc hostFloatZero(_: int): float = 0.0
proc hostFloatAdd(a, b: float): float = a + b
proc hostSumVec(xs: seq[float]): float =
  for x in xs: result += x
proc hostAddQ(a, b: array[0..2, int]): array[0..2, int] =
  [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
type FMat = seq[seq[float]]
type FVec = seq[float]
proc hostGenericLoss(a: FMat, b, w: seq[float]): float =
  for row in a:
    for x in row: result += x
  for x in b: result += x
  for x in w: result += x
proc hostGenericGrad(a: FMat, b, w: seq[float]): seq[float] =
  result = newSeq[float](w.len)
  for i in 0 ..< result.len: result[i] = b[i] + w[i] + a[0][i]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/bool.ep"
  import "../lib/float.ep"
  postulate(Int, Univ)
  runtimeType(Float, float)
  runtimeType(Int, int)
  runtimeType(Bool, bool)
  runtimeType(Nat, int)
  runtimeVector(Vec)
  proc literalVec3(a: Int, b: Int, c: Int): Vec[Int, 3] =
    cons[Int, 2](a, cons[Int, 1](b, cons[Int, 0](c, vecnil[Int]())))
  proc literalVecFlow(a: Int, b: Int, c: Int): Vec[Int, 3] =
    literalVec3(a, b, c)
  proc castVec(n: Nat, xs: Vec[Int, n]): Vec[Int, n] =
    eqElim[Nat, n](lam(i: Nat) => lam(q: Eq[Nat, n, i]) => Vec[Int, i],
      xs, n, refl[Nat, n]())
  postulate(addQ, Vec[Int, 3] -> Vec[Int, 3] -> Vec[Int, 3])
  bindPostulate(addQ, hostAddQ, Vec, Vec, Vec)
  proc wAddQ(a: Vec[Int, 3], b: Vec[Int, 3]): Vec[Int, 3] =
    addQ(a, b)
  proc wVMapDouble(n: Nat, xs: Vec[Int, n]): Vec[Int, n] = vecElim[Int](lam(i: Nat) => lam(v: Vec[Int, i]) => Vec[Int, i], vecnil[Int](), lam(i: Nat) => lam(x: Int) => lam(xs2: Vec[Int, i]) => lam(ih: Vec[Int, i]) => cons[Int, i](addInt(x, x), ih), n, xs)
  proc wBoolVec(n: Nat, xs: Vec[Bool, n]): Vec[Bool, n] =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Vec[Bool, i],
      vecnil[Bool](),
      lam(i: Nat) => lam(x: Bool) => lam(xs2: Vec[Bool, i]) =>
        lam(ih: Vec[Bool, i]) => cons[Bool, i](x, ih), n, xs)
  proc wBoolNot(b: Bool): Bool =
    boolElim(lam(u: Bool) => Bool, false, true, b)
  postulate(floatZero, Int -> Float)
  bindPostulate(floatZero, hostFloatZero, Int, Float)
  postulate(floatAdd, Float -> Float -> Float)
  bindPostulate(floatAdd, hostFloatAdd, Float, Float, Float)
  postulate(sumVec, Pi(n: Nat, Vec[Float, n] -> Float))
  bindPostulate(sumVec, hostSumVec, Vec, Float)
  proc wGenericSum(n: Nat, xs: Vec[Float, n]): Float = sumVec(n, xs)
  proc genericVecId[n: Nat](xs: Vec[Float, n]): Vec[Float, n] = xs
  proc genericVecDouble[n: Nat](xs: Vec[Float, n]): Vec[Float, n] =
    genericVecId[n](xs)
  proc genericTypedVecId[A: Univ, n: Nat](xs: Vec[A, n]): Vec[A, n] = xs
  proc mixedSum[n: Nat](m: Nat, xs: Vec[Float, m],
      ys: Vec[Float, n]): Float = sumVec(m, xs)
  postulate(Mat, Nat -> Nat -> Univ)
  postulate(VectorData, Nat -> Univ)
  runtimeType(Mat, FMat)
  runtimeType(VectorData, FVec)
  postulate(genericLoss, Pi(m: Nat, n: Nat, Mat[m, n] -> VectorData[m] ->
    Vec[Float, n] -> Float))
  postulate(genericGrad, Pi(m: Nat, n: Nat, Mat[m, n] -> VectorData[m] ->
    Vec[Float, n] -> Vec[Float, n]))
  bindPostulate(genericLoss, hostGenericLoss, Mat, VectorData, Vec, Float)
  bindPostulate(genericGrad, hostGenericGrad, Mat, VectorData, Vec, Vec)
  proc wGenericLoss(m, n: Nat, a: Mat[m, n], b: VectorData[m],
      w: Vec[Float, n]): Float = genericLoss(m, n, a, b, w)
  proc wGenericGrad(m, n: Nat, a: Mat[m, n], b: VectorData[m],
      w: Vec[Float, n]): Vec[Float, n] = genericGrad(m, n, a, b, w)
  proc wVSum(n: Nat, xs: Vec[Float, n]): Float =
    vecElim[Float](lam(i: Nat) => lam(v: Vec[Float, i]) => Float,
      floatZero(0),
      lam(i: Nat) => lam(x: Float) => lam(xs2: Vec[Float, i]) =>
        lam(ih: Float) => floatAdd(x, ih), n, xs)
  proc wVSum3(xs: Vec[Float, 3]): Float =
    vecElim[Float](lam(i: Nat) => lam(v: Vec[Float, i]) => Float,
      floatZero(0),
      lam(i: Nat) => lam(x: Float) => lam(xs2: Vec[Float, i]) =>
        lam(ih: Float) => floatAdd(x, ih), 3, xs)

proc expect(ok: bool, message: string) =
  if not ok:
    quit("FAIL: " & message, 1)
  echo "ok: ", message

when isMainModule:
  doAssert declared(eponymCompiledRepr_castVec)
  doAssert declared(eponymCompiledRepr_genericVecId)
  doAssert declared(eponymCompiledRepr_genericVecDouble)
  doAssert declared(eponymCompiledRepr_genericTypedVecId)
  doAssert declared(eponymCompiledRepr_wBoolVec)
  doAssert declared(eponymCompiledRepr_wBoolNot)
  expect(eponymCompiledRepr_genericVecId[2]([1.25, 2.75]) ==
      [1.25, 2.75],
    "direct generic repr accepts a static-length array")
  expect(eponymCompiledRepr_genericVecId[3]([1.0, 2.0, 3.0]) ==
      [1.0, 2.0, 3.0],
    "one direct generic repr serves another static length")
  expect(eponymCompiledRepr_genericTypedVecId[float, 2]([1.25, 2.75]) ==
      [1.25, 2.75],
    "direct type-and-length generic repr preserves its array ABI")
  expect(genericTypedVecId[float, 3]([1.0, 2.0, 3.0]) ==
      [1.0, 2.0, 3.0],
    "typed generic wrapper reuses the direct array repr")
  for xs in [@[], @[5], @[1, 2, 3, 4]]:
    expect(wVMapDouble(xs.len, xs) == xs.mapIt(it * 2),
      "e2e wrapper wVMapDouble on " & $xs)
  for xs in [newSeq[bool](), @[true], @[false, true, false]]:
    expect(eponymCompiledRepr_wBoolVec(xs.len, xs) == xs,
      "direct Vec Bool representation is seq[bool]")
    expect(wBoolVec(xs.len, xs) == xs,
      "checked Vec Bool crosses as seq[bool] on " & $xs)
  var boolLengthRejected = false
  try:
    discard wBoolVec(2, @[true])
  except ValueError:
    boolLengthRejected = true
  expect(boolLengthRejected,
    "typed Vec Bool boundary preserves the entry length guard")
  expect(eponymCompiledRepr_wBoolNot(true) == false and
      eponymCompiledRepr_wBoolNot(false) == true,
    "direct boolElim uses native bool")
  var raised = false
  try:
    discard wVMapDouble(2, @[1, 2, 3])
  except ValueError:
    raised = true
  expect(raised, "e2e wrapper preserves the Vec entry check")
  expect(abs(wVSum(2, @[1.25, 2.75]) - 4.0) < 1e-12,
    "e2e wrapper crosses Vec Float as seq[float] and computes a sum")
  expect(abs(wVSum3([1.25, 2.75, 0.0]) - 4.0) < 1e-12,
    "e2e wrapper crosses literal Vec Float as array[3, float] and computes a sum")
  doAssert not compiles(wVSum3([1.25, 2.75]))
  expect(literalVec3(1, 2, 3) == [1, 2, 3],
    "direct-cons literal Vec result crosses as array[3, int]")
  expect(literalVecFlow(4, 5, 6) == [4, 5, 6],
    "def-to-def literal Vec result flow stays array-coherent")
  expect(castVec(3, @[4, 5, 6]) == @[4, 5, 6],
    "erased Eq elimination preserves an indexed Vec representation")
  expect(wAddQ([1, 2, 3], [4, 5, 6]) == [5, 7, 9],
    "postulate forwarder passes literal Vec arrays without coercion")
  raised = false
  try:
    discard wVSum(3, @[1.25, 2.75])
  except ValueError:
    raised = true
  expect(raised, "e2e wrapper preserves the Float Vec entry check")
  expect(abs(wGenericSum(2, @[1.25, 2.75]) - 4.0) < 1e-12,
    "generic postulate sumVec works at length 2")
  expect(abs(wGenericSum(1, @[4.5]) - 4.5) < 1e-12,
    "generic postulate sumVec works at length 1")
  expect(genericVecId[2]([1.25, 2.75]) == [1.25, 2.75],
    "pure length generic definition crosses as array at length 2")
  expect(genericVecId[3]([1.0, 2.0, 3.0]) == [1.0, 2.0, 3.0],
    "one emitted generic definition serves a second array length")
  expect(genericVecDouble[2]([1.25, 2.75]) == [1.25, 2.75],
    "generic def calls a generic def with the same length at 2")
  expect(genericVecDouble[3]([1.0, 2.0, 3.0]) == [1.0, 2.0, 3.0],
    "generic def calls a generic def with the same length at 3")
  expect(abs(mixedSum[3](2, @[1.0, 2.0], [1.0, 2.0, 3.0]) - 3.0) < 1e-12,
    "mixed binders: seq length checked, static array length accepted")
  raised = false
  try:
    discard mixedSum[3](3, @[1.0, 2.0], [1.0, 2.0, 3.0])
  except ValueError:
    raised = true
  expect(raised,
    "mixed binders preserve the seq entry check on the runtime length")
  doAssert not compiles(genericVecId[2]([1.25, 2.75, 3.0]))
  raised = false
  try:
    discard wGenericSum(3, @[1.25, 2.75])
  except ValueError:
    raised = true
  expect(raised, "generic postulate sumVec preserves the Vec entry check")
  let mat2 = @[@[1.0, 2.0], @[3.0, 4.0]]
  let b2 = @[5.0, 6.0]
  let w2 = @[7.0, 8.0]
  expect(abs(wGenericLoss(2, 2, mat2, b2, w2) - 36.0) < 1e-12,
    "generic multi-argument loss works at 2x2")
  expect(wGenericGrad(2, 2, mat2, b2, w2) == @[13.0, 16.0],
    "generic multi-argument gradient works at 2x2")
  let mat1 = @[@[2.0]]
  expect(abs(wGenericLoss(1, 1, mat1, @[3.0], @[4.0]) - 9.0) < 1e-12,
    "generic multi-argument loss works at 1x1")
  expect(wGenericGrad(1, 1, mat1, @[3.0], @[4.0]) == @[9.0],
    "generic multi-argument gradient works at 1x1")
  echo "all Phase 2 Vec end-to-end wrapper checks passed"
