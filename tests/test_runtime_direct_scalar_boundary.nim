## Direct scalar domains are checked at exported Nim entry points.

import eponym_mac
import eponym_embed

proc unsafeIntToNatHost(value: int): int = value

eponymBlock:
  import "../lib/nat_to_int.ep"
  import "../lib/bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeType(Int, int)
  proc directNatIdentity(value: Nat): Nat = value
  proc directBoolIdentity(value: Bool): Bool = value
  proc directIntIdentity(value: Int): Int = value
  requireCompiled()

eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  runtimeType(Nat, int)
  proc valueNatIdentity(value: Nat): Nat = value
  runtimeValue(valueNatIdentity)

eponymBlock:
  import "../lib/int_to_nat.ep"
  runtimeType(Int, int)
  runtimeType(Nat, int)
  bindPostulate(intToNat, unsafeIntToNatHost, Int, Nat)
  proc unsafeNatResult(value: Int): Nat = intToNat(value)
  requireCompiled()

eponymRuntimeBridgeTestBlock:
  import "../lib/int_to_nat.ep"
  bindPostulate(intToNat, unsafeIntToNatHost, Int, Nat)
  proc valueUnsafeNatResult(value: Int): Nat = intToNat(value)
  runtimeValue(valueUnsafeNatResult)

proc raisesValueError(action: proc() {.closure.}): bool =
  try:
    action()
  except ValueError:
    return true
  false

when isMainModule:
  doAssert directNatIdentity(4) == 4
  doAssert directBoolIdentity(true)
  doAssert directIntIdentity(-4) == -4
  doAssert eponymCompiledRepr_directNatIdentity(4) == 4
  doAssert eponymCompiledRepr_directBoolIdentity(1) == 1
  doAssert eponymCompiledRepr_directIntIdentity(-4) == -4

  doAssert raisesValueError(proc() = discard directNatIdentity(-1))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_directNatIdentity(-1))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_directBoolIdentity(2))
  doAssert valueNatIdentity(5) == 5
  doAssert raisesValueError(proc() = discard valueNatIdentity(-1))
  doAssert raisesValueError(proc() = discard valueUnsafeNatResult(-1))
  doAssert raisesValueError(proc() = discard unsafeNatResult(-1))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_unsafeNatResult(-1))
  echo "test_runtime_direct_scalar_boundary: passed"
