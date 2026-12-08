## Direct Bool-as-int conversion through a Vec of structural Sigma pairs.
import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc countEnabled(n: Nat,
                    points: Vec[Sig(weight: Nat, Bool), n]): Nat =
    vecElim[Sig(weight: Nat, Bool)](
      lam(i: Nat) => lam(xs: Vec[Sig(weight: Nat, Bool), i]) => Nat,
      zero,
      lam(i: Nat) => lam(point: Sig(weight: Nat, Bool)) =>
        lam(tail: Vec[Sig(weight: Nat, Bool), i]) => lam(ih: Nat) =>
          add(boolElim(lam(b: Bool) => Nat, suc zero, zero, snd point), ih),
      n, points)
  requireCompiled()

when isMainModule:
  let points = @[(2, false), (3, true)]
  doAssert countEnabled(2, points) == 1
  doAssert countEnabled(0, @[]) == 0

  var wrongLengthRejected = false
  try:
    discard countEnabled(3, points)
  except ValueError as err:
    wrongLengthRejected = err.msg.contains("expected 3, got 2")
  doAssert wrongLengthRejected, "reject a mismatched outer Vec length"

  doAssert eponymCompiledRepr_countEnabled(2, @[(2, 0), (3, 1)]) == 1
  var invalidBoolRejected = false
  try:
    discard eponymCompiledRepr_countEnabled(2, @[(2, 0), (3, 2)])
  except ValueError as err:
    invalidBoolRejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert invalidBoolRejected,
    "reject a noncanonical Bool-as-int tuple field in the direct repr API"

  echo "test_checked_vec_sigma_bool_int: Bool/int adapters and guards passed"
