import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)

  proc sumRow(k: Nat, row: Vec[Int, k]): Int =
    vecElim[Int](lam(i: Nat) => lam(xs: Vec[Int, i]) => Int, 0,
      lam(i: Nat) => lam(x: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt(x, ih), k, row)
  proc sumPlane(n, k: Nat, plane: Vec[Vec[Int, k], n]): Int =
    vecElim[Vec[Int, k]](lam(i: Nat) => lam(xs: Vec[Vec[Int, k], i]) => Int, 0,
      lam(i: Nat) => lam(row: Vec[Int, k]) =>
        lam(tail: Vec[Vec[Int, k], i]) => lam(ih: Int) =>
          addInt(sumRow(k, row), ih), n, plane)
  proc sumTensor(m, n, k: Nat,
                 tensor: Vec[Vec[Vec[Int, k], n], m]): Int =
    vecElim[Vec[Vec[Int, k], n]](lam(i: Nat) =>
        lam(xs: Vec[Vec[Vec[Int, k], n], i]) => Int, 0,
      lam(i: Nat) => lam(plane: Vec[Vec[Int, k], n]) =>
        lam(tail: Vec[Vec[Vec[Int, k], n], i]) => lam(ih: Int) =>
          addInt(sumPlane(n, k, plane), ih), m, tensor)

  proc tensorId(m, n, k: Nat,
                tensor: Vec[Vec[Vec[Int, k], n], m]):
                Vec[Vec[Vec[Int, k], n], m] =
    natElim (lam(i: Nat) => Vec[Vec[Vec[Int, k], n], m]) tensor (lam(i: Nat) => lam(ih: Vec[Vec[Vec[Int, k], n], m]) => ih) (add m n)
  requireCompiled()

when isMainModule:
  let tensor = @[@[@[1, 2], @[3, 4]], @[@[5, 6], @[7, 8]]]
  doAssert tensorId(2, 2, 2, tensor) == tensor
  doAssert sumTensor(2, 2, 2, tensor) == 36
  doAssert tensorId(0, 2, 2, newSeq[seq[seq[int]]]()) == @[]

  var rejected = false
  try:
    discard tensorId(3, 2, 2, tensor)
  except ValueError as err:
    rejected = err.msg.contains("expected 3, got 2")
  doAssert rejected, "wrong outer length must be rejected"

  rejected = false
  try:
    discard tensorId(2, 3, 2, tensor)
  except ValueError as err:
    rejected = err.msg.contains("expected 3, got 2")
  doAssert rejected, "wrong middle length must be rejected"

  rejected = false
  try:
    discard tensorId(2, 2, 3, tensor)
  except ValueError as err:
    rejected = err.msg.contains("expected 3, got 2")
  doAssert rejected, "wrong inner length must be rejected"

  rejected = false
  try:
    discard tensorId(2, 2, 2, @[@[@[1, 2], @[3]], @[@[5, 6], @[7, 8]]])
  except ValueError as err:
    rejected = err.msg.contains("expected 2, got 1")
  doAssert rejected, "ragged innermost vector must be rejected"
