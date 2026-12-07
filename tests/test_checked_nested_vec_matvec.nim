import eponym_mac

proc hostFloatAdd(left, right: float64): float64 = left + right
proc hostFloatMul(left, right: float64): float64 = left * right
proc hostFloatZero(_: int): float64 = 0.0

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  postulate(Float, Univ)
  runtimeType(Float, float64)
  runtimeVector(Vec)
  postulate(floatAdd, Float -> Float -> Float)
  postulate(floatMul, Float -> Float -> Float)
  postulate(floatZero, Nat -> Float)
  bindPostulate(floatAdd, hostFloatAdd, Float, Float, Float)
  bindPostulate(floatMul, hostFloatMul, Float, Float, Float)
  bindPostulate(floatZero, hostFloatZero, Nat, Float)

  proc matrixId(m, n: Nat, matrix: Vec[Vec[Float, n], m]): Vec[Vec[Float, n], m] = natElim (lam(i: Nat) => Vec[Vec[Float, n], m]) matrix (lam(i: Nat) => lam(ih: Vec[Vec[Float, n], m]) => ih) (add m n)
  proc sumFloat(n: Nat, xs: Vec[Float, n]): Float = vecElim[Float](lam(i: Nat) => lam(v: Vec[Float, i]) => Float, floatZero(zero), lam(i: Nat) => lam(x: Float) => lam(tail: Vec[Float, i]) => lam(ih: Float) => floatAdd(x, ih), n, xs)
  proc dotProduct(n: Nat, left, right: Vec[Float, n]): Float = sumFloat(n, vzipWith[Float, Float, Float, n](lam(x: Float) => lam(y: Float) => floatMul(x, y), left, right))
  proc checkedMatVec(m, n: Nat, matrix: Vec[Vec[Float, n], m], vector: Vec[Float, n]): Vec[Float, m] = vecElim[Vec[Float, n]](lam(i: Nat) => lam(rows: Vec[Vec[Float, n], i]) => Vec[Float, i], vecnil[Float](), lam(i: Nat) => lam(row: Vec[Float, n]) => lam(tail: Vec[Vec[Float, n], i]) => lam(ih: Vec[Float, i]) => cons[Float, i](dotProduct(n, row, vector), ih), m, matrix)
  requireCompiled()

when isMainModule:
  doAssert checkedMatVec(2, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]], @[1.0, 1.0, 1.0]) == @[6.0, 15.0]
  doAssert checkedMatVec(0, 3, newSeq[seq[float64]](), @[1.0, 2.0, 3.0]) == @[]
  doAssert matrixId(2, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]) ==
    @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]
  doAssert matrixId(0, 3, newSeq[seq[float64]]()) == @[]
  var rejected = false
  try:
    discard checkedMatVec(2, 3, @[@[1.0, 2.0, 3.0]], @[1.0, 1.0, 1.0])
  except ValueError:
    rejected = true
  doAssert rejected

  rejected = false
  try:
    discard matrixId(3, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]])
  except ValueError:
    rejected = true
  doAssert rejected

  rejected = false
  try:
    discard matrixId(2, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0]])
  except ValueError:
    rejected = true
  doAssert rejected

  rejected = false
  try:
    discard checkedMatVec(2, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0]], @[1.0, 1.0, 1.0])
  except ValueError:
    rejected = true
  doAssert rejected

  rejected = false
  try:
    discard checkedMatVec(2, 3, @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]], @[1.0, 1.0])
  except ValueError:
    rejected = true
  doAssert rejected
