## Phase 2 boundary checks for the exact same-index callback shape.
import eponym_mac
import std/strutils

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

echo "test_codegen_dependent_callback: same-index callback checks passed"
