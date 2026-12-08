## Dynamic vectors inside Sigma pairs that are elements of a dynamic Vec.
import eponym_mac
import std/strutils

proc hostFloatAdd(a, b: float): float = a + b
proc hostFloatZero(_: int): float = 0.0

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Float, Univ)
  postulate(floatAdd, Float -> Float -> Float)
  postulate(floatZero, Nat -> Float)
  bindPostulate(floatAdd, hostFloatAdd, Float, Float, Float)
  bindPostulate(floatZero, hostFloatZero, Nat, Float)
  runtimeType(Nat, int)
  runtimeType(Float, float)
  runtimeVector(Vec)

  proc sumSamples(k: Nat, samples: Vec[Float, k]): Float =
    vecElim[Float](lam(i: Nat) => lam(xs: Vec[Float, i]) => Float,
      floatZero(zero),
      lam(i: Nat) => lam(x: Float) => lam(tail: Vec[Float, i]) =>
        lam(ih: Float) => floatAdd(x, ih), k, samples)
  proc sumRows(m, k: Nat,
               rows: Vec[Sig(samples: Vec[Float, k], Nat), m]): Float =
    vecElim[Sig(samples: Vec[Float, k], Nat)](
      lam(i: Nat) => lam(xs: Vec[Sig(samples: Vec[Float, k], Nat), i]) => Float,
      floatZero(zero),
      lam(i: Nat) => lam(row: Sig(samples: Vec[Float, k], Nat)) =>
        lam(tail: Vec[Sig(samples: Vec[Float, k], Nat), i]) =>
        lam(ih: Float) => floatAdd(sumSamples(k, fst row), ih), m, rows)
  proc retainRows(m, k: Nat,
                  rows: Vec[Sig(samples: Vec[Float, k], Nat), m]):
                  Sig(Nat, Sig(Nat, Vec[Sig(samples: Vec[Float, k], Nat), m])) =
    (m, (k, rows))
  requireCompiled()

when isMainModule:
  let rows = @[(@[1.0, 2.5], 3), (@[4.0, 5.5], 7)]
  doAssert sumRows(2, 2, rows) == 13.0
  doAssert retainRows(2, 2, rows)[0] == 2
  doAssert retainRows(2, 2, rows)[1][0] == 2
  doAssert retainRows(2, 2, rows)[1][1] == rows
  doAssert eponymCompiledRepr_retainRows(2, 2, rows)[1][1] == rows
  doAssert retainRows(0, 2, @[])[1][1] == @[]

  var rejected = false
  try:
    discard retainRows(3, 2, rows)
  except ValueError as err:
    rejected = err.msg.contains("expected 3, got 2")
  doAssert rejected, "reject a mismatched outer Vec length"

  var raggedRows = rows
  raggedRows[0][0].setLen(1)
  rejected = false
  try:
    discard retainRows(2, 2, raggedRows)
  except ValueError as err:
    rejected = err.msg.contains("expected 2, got 1")
  doAssert rejected, "reject a host-mutated nested Vec length"
  rejected = false
  try:
    discard eponymCompiledRepr_retainRows(2, 2, raggedRows)
  except ValueError as err:
    rejected = err.msg.contains("expected 2, got 1")
  doAssert rejected, "direct repr API rejects a host-mutated nested Vec length"

  var invalidLabel = rows
  invalidLabel[0][1] = -1
  rejected = false
  try:
    discard retainRows(2, 2, invalidLabel)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "reject a host-mutated negative Nat in a Sigma field"
  rejected = false
  try:
    discard eponymCompiledRepr_retainRows(2, 2, invalidLabel)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "direct repr API rejects a negative Nat in a Sigma field"

  echo "test_checked_nested_vec_sigma: nested Vec Sigma adapters passed"
