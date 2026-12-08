## Direct representation coverage for vectors of non-dependent Sigma pairs.
import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  proc sumWeights(n: Nat,
                  points: Vec[Sig(weight: Nat, Bool), n]): Nat =
    vecElim[Sig(weight: Nat, Bool)](
      lam(i: Nat) => lam(xs: Vec[Sig(weight: Nat, Bool), i]) => Nat,
      zero,
      lam(i: Nat) => lam(point: Sig(weight: Nat, Bool)) =>
        lam(tail: Vec[Sig(weight: Nat, Bool), i]) => lam(ih: Nat) =>
          add(fst point, ih),
      n, points)
  requireCompiled()

when isMainModule:
  let points = @[(2, false), (3, true)]
  doAssert sumWeights(2, points) == 5
  doAssert sumWeights(0, @[]) == 0

  var rejected = false
  try:
    discard sumWeights(3, points)
  except ValueError as err:
    rejected = err.msg.contains("expected 3, got 2")
  doAssert rejected, "reject a vector whose length differs from n"

  rejected = false
  var invalidNat = points
  invalidNat[0][0] = -1
  try:
    discard sumWeights(2, invalidNat)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "reject a host-mutated negative Nat in a tuple field"

  echo "test_checked_vec_sigma: direct Sigma elements and boundary checks passed"
