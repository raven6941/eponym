## Bool/int adapters compose through Options of non-dependent Sigma pairs.
import std/options
import std/strutils
import eponym_mac

proc hostBadPointInt(value: int): Option[tuple[first: int, second: int]] =
  some((4, 2))

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeType(Int, int)
  runtimeOption(Option)

  postulate(badPointInt, Int -> Option[Sig(Nat, Bool)])
  bindPostulate(badPointInt, hostBadPointInt, Int, Option)
  proc keep(point: Option[Sig(Nat, Bool)]): Option[Sig(Nat, Bool)] = point
  proc getFlag(point: Option[Sig(Nat, Bool)]): Option[Bool] =
    optionElim[Sig(Nat, Bool), lam(xs: Option (Sig(Nat, Bool))) => Option Bool](
      none Bool,
      lam(value: Sig(Nat, Bool)) => some Bool (snd value),
      point)
  proc unsafePoint(value: Int): Option[Sig(Nat, Bool)] = badPointInt(value)
  requireCompiled()

when isMainModule:
  doAssert keep(none((int, bool))) == none((int, bool))
  doAssert getFlag(none((int, bool))) == none(bool)
  doAssert keep(some((3, true))) == some((3, true))
  doAssert getFlag(some((3, true))) == some(true)
  doAssert eponymCompiledRepr_keep(some((4, 1))) == some((4, 1))
  doAssert eponymCompiledRepr_getFlag(some((4, 1))) == some(1)

  var rejected = false
  try:
    discard eponymCompiledRepr_keep(some((4, 2)))
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected, "direct Option Sigma boundary checks Bool-as-int"

  rejected = false
  try:
    discard eponymCompiledRepr_keep(some((-1, 1)))
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "direct Option Sigma boundary checks Nat"

  rejected = false
  try:
    discard eponymCompiledRepr_unsafePoint(0)
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected, "direct Option Sigma result boundary checks Bool-as-int"

  echo "test_option_sigma_bool_int: Option Sigma Bool/int adapters passed"
