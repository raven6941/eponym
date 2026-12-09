import std/options
import std/strutils
import eponym_mac

proc hostBadPoint(value: int): Option[tuple[first: int, second: bool]] =
  some((-1, true))

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeType(Int, int)
  runtimeOption(Option)

  postulate(badPoint, Int -> Option[Sig(Nat, Bool)])
  bindPostulate(badPoint, hostBadPoint, Int, Option)

  proc weight(point: Option[Sig(Nat, Bool)]): Option[Nat] =
    optionElim[Sig(Nat, Bool), lam(xs: Option (Sig(Nat, Bool))) => Option Nat](
      none Nat,
      lam(value: Sig(Nat, Bool)) => some Nat (fst value),
      point)
  proc unsafePoint(value: Int): Option[Sig(Nat, Bool)] = badPoint(value)
  requireCompiled()

doAssert weight(none((int, bool))) == none(int)
doAssert weight(some((3, true))) == some(3)
doAssert eponymCompiledRepr_weight(some((4, false))) == some(4)
var badResultRejected = false
try:
  discard unsafePoint(0)
except ValueError as err:
  badResultRejected = err.msg.contains("runtime Nat cannot be negative")
doAssert badResultRejected, "reject a malformed host Option Sigma result"

badResultRejected = false
try:
  discard eponymCompiledRepr_unsafePoint(0)
except ValueError as err:
  badResultRejected = err.msg.contains("runtime Nat cannot be negative")
doAssert badResultRejected,
  "direct representation boundary rejects malformed Option Sigma results"

var rejected = false
try:
  discard weight(some((-1, true)))
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected, "typed Option[Sigma] wrapper checks nested Nat values"

rejected = false
try:
  discard eponymCompiledRepr_weight(some((-1, true)))
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected, "direct Option[Sigma] boundary checks nested Nat values"
