## Issue #757: scalar domains are checked inside non-indexed Sigma wrappers.

import eponym_mac

proc hostBadSigmaResult(value: int): tuple[first: int, second: int] =
  (-1, 2)

proc hostBadBoolSigmaResult(value: int): tuple[first: int, second: int] =
  (value, 2)

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/int_to_nat.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeType(Int, int)
  postulate(makeBadSigma, Int -> Sig(Nat, Bool))
  bindPostulatePair(makeBadSigma, hostBadSigmaResult, Int, Nat, Bool)
  postulate(makeBadBoolSigma, Int -> Sig(Nat, Bool))
  bindPostulatePair(makeBadBoolSigma, hostBadBoolSigmaResult,
    Int, Nat, Bool)
  proc sigmaIdentity(value: Sig(Nat, Bool)): Sig(Nat, Bool) = value
  proc badSigmaResult(value: Int): Sig(Nat, Bool) = makeBadSigma(value)
  proc badBoolSigmaResult(value: Int): Sig(Nat, Bool) =
    makeBadBoolSigma(value)
  requireCompiled()

proc raisesValueError(action: proc() {.closure.}): bool =
  try:
    action()
  except ValueError:
    return true
  false

when isMainModule:
  doAssert sigmaIdentity((5, true)) == (5, true)
  doAssert eponymCompiledRepr_sigmaIdentity((5, 1)) == (5, 1)

  doAssert raisesValueError(proc() = discard sigmaIdentity((-1, true)))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_sigmaIdentity((-1, 1)))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_sigmaIdentity((5, 2)))

  doAssert raisesValueError(proc() = discard badSigmaResult(4))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_badSigmaResult(4))
  doAssert raisesValueError(proc() =
    discard eponymCompiledRepr_badBoolSigmaResult(4))
  echo "test_runtime_sigma_scalar_boundary: passed"
