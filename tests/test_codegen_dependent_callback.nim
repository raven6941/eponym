## Phase 2 boundary checks for the exact same-index callback shape.
import eponym_mac
import std/[strutils, sequtils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)
  proc applyIndexedCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Int, n], Vec[Int, n])),
      n: Nat, xs: Vec[Int, n]): Vec[Int, n] = callback n xs
  requireCompiled()

let sameVector: proc(n: int, xs: seq[int]): seq[int] {.closure.} =
  proc(n: int, xs: seq[int]): seq[int] = xs
let wrongLength: proc(n: int, xs: seq[int]): seq[int] {.closure.} =
  proc(n: int, xs: seq[int]): seq[int] = @[]

doAssert applyIndexedCallback(sameVector, 0, @[]) == @[]
doAssert applyIndexedCallback(sameVector, 3, @[4, 5, 6]) == @[4, 5, 6]

var badOutputRejected = false
try:
  discard applyIndexedCallback(wrongLength, 3, @[4, 5, 6])
except ValueError as error:
  badOutputRejected = error.msg ==
    "runtime callback Vec output length does not match n"
doAssert badOutputRejected

var badInputRejected = false
try:
  discard applyIndexedCallback(sameVector, 3, @[4, 5])
except ValueError as error:
  badInputRejected = error.msg ==
    "repr Vec length mismatch: expected 3, got 2"
doAssert badInputRejected

var negativeNatRejected = false
try:
  discard applyIndexedCallback(sameVector, -1, @[])
except ValueError as error:
  negativeNatRejected = "negative" in error.msg or "expected -1" in error.msg
doAssert negativeNatRejected

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Float, Univ)
  runtimeType(Nat, int)
  runtimeType(Float, float)
  runtimeVector(Vec)
  proc applyIndexedFloatCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Float, n], Vec[Float, n])),
      n: Nat, xs: Vec[Float, n]): Vec[Float, n] = callback n xs
  requireCompiled()

let addOne: proc(n: int, xs: seq[float]): seq[float] {.closure.} =
  proc(n: int, xs: seq[float]): seq[float] =
    xs.mapIt(it + 1.0)
let wrongFloatLength: proc(n: int, xs: seq[float]): seq[float] {.closure.} =
  proc(n: int, xs: seq[float]): seq[float] = @[]

doAssert applyIndexedFloatCallback(addOne, 0, @[]) == @[]
doAssert applyIndexedFloatCallback(addOne, 3, @[1.0, 2.5, -4.0]) ==
  @[2.0, 3.5, -3.0]

var badFloatInputRejected = false
try:
  discard applyIndexedFloatCallback(addOne, 3, @[1.0, 2.0])
except ValueError as error:
  badFloatInputRejected = error.msg ==
    "repr Vec length mismatch: expected 3, got 2"
doAssert badFloatInputRejected

var badFloatOutputRejected = false
try:
  discard applyIndexedFloatCallback(wrongFloatLength, 3,
    @[1.0, 2.0, 3.0])
except ValueError as error:
  badFloatOutputRejected = error.msg ==
    "runtime callback Vec output length does not match n"
doAssert badFloatOutputRejected

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  postulate(Float, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeType(Float, float)
  runtimeVector(Vec)
  proc applyIntToFloatCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Int, n], Vec[Float, n])),
      n: Nat, xs: Vec[Int, n]): Vec[Float, n] = callback n xs
  requireCompiled()

let widen: proc(n: int, xs: seq[int]): seq[float] {.closure.} =
  proc(n: int, xs: seq[int]): seq[float] = xs.mapIt(float(it) + 0.5)
let wrongMappedLength: proc(n: int, xs: seq[int]): seq[float] {.closure.} =
  proc(n: int, xs: seq[int]): seq[float] = @[]

doAssert applyIntToFloatCallback(widen, 0, @[]) == @[]
doAssert applyIntToFloatCallback(widen, 3, @[2, -1, 8]) == @[2.5, -0.5, 8.5]

var badMappedInputRejected = false
try:
  discard applyIntToFloatCallback(widen, 3, @[2, -1])
except ValueError as error:
  badMappedInputRejected = error.msg ==
    "repr Vec length mismatch: expected 3, got 2"
doAssert badMappedInputRejected

var badMappedOutputRejected = false
try:
  discard applyIntToFloatCallback(wrongMappedLength, 3, @[1, 2, 3])
except ValueError as error:
  badMappedOutputRejected = error.msg ==
    "runtime callback Vec output length does not match n"
doAssert badMappedOutputRejected

echo "test_codegen_dependent_callback: same- and mixed-scalar checks passed"
