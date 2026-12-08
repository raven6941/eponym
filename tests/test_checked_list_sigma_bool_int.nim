## Bool/int adapters compose through dynamic Lists of non-dependent Sigma pairs.
import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc sumWeights(points: List[Sig(Nat, Bool)]): Nat =
    listElim[Sig(Nat, Bool), lam(xs: List[Sig(Nat, Bool)]) => Nat](
      zero,
      lam(point: Sig(Nat, Bool)) => lam(tail: List[Sig(Nat, Bool)]) =>
        lam(ih: Nat) => add(fst point, ih),
      points)
  proc identityPoints(points: List[Sig(Nat, Bool)]):
      List[Sig(Nat, Bool)] = points
  requireCompiled()

when isMainModule:
  let points = @[(2, false), (3, true)]
  doAssert sumWeights(points) == 5
  doAssert identityPoints(points) == points
  doAssert eponymCompiledRepr_sumWeights(@[(2, 0), (3, 1)]) == 5
  doAssert eponymCompiledRepr_identityPoints(@[(2, 0), (3, 1)]) ==
    @[(2, 0), (3, 1)]

  var invalidNat = points
  invalidNat[0][0] = -1
  var rejected = false
  try:
    discard sumWeights(invalidNat)
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "reject a host-mutated negative Nat in a List Sigma pair"

  rejected = false
  try:
    discard eponymCompiledRepr_sumWeights(@[(2, 2)])
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected, "reject a noncanonical direct-repr Bool in a List Sigma pair"

  echo "test_checked_list_sigma_bool_int: List Sigma Bool/int adapters passed"
