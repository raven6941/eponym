## Direct representation coverage for Lists of non-dependent Sigma pairs.
import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)

  proc sumWeights(points: List[Sig(Nat, Bool)]): Nat =
    listElim[Sig(Nat, Bool), lam(xs: List[Sig(Nat, Bool)]) => Nat](
      zero,
      lam(point: Sig(Nat, Bool)) => lam(tail: List[Sig(Nat, Bool)]) =>
        lam(ih: Nat) => add(fst point, ih),
      points)
  requireCompiled()

when isMainModule:
  let points = @[(2, false), (3, true)]
  doAssert sumWeights(points) == 5
  doAssert sumWeights(@[]) == 0
  doAssert eponymCompiledRepr_sumWeights(points) == 5

  var invalid = points
  invalid[0][0] = -1
  var rejected = false
  try:
    discard sumWeights(invalid)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "reject a host-mutated negative Nat in a List Sigma pair"
  rejected = false
  try:
    discard eponymCompiledRepr_sumWeights(invalid)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "direct repr API rechecks Nat fields in a List Sigma pair"

  echo "test_checked_list_sigma: List Sigma values and boundary checks passed"
