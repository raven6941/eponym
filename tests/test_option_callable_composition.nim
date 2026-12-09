## Strict Option of callable Pi values and checked-lambda construction (#795).

import std/options
import eponym_mac

type NatFn = proc(x: int): int {.closure.}

proc increment(x: int): int = x + 1

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)

  proc keepOptional(f: Option[Pi(y: Nat, Nat)]): Option[Pi(y: Nat, Nat)] = f
  proc applyOptional(x: Nat,
      fs: Option[Pi(y: Nat, Nat)]): Nat =
    optionElim[Pi(y: Nat, Nat),
      lam(opt: Option (Pi(y: Nat, Nat))) => Nat](
      zero,
      lam(f: Pi(y: Nat, Nat)) => f x,
      fs)
  proc checkedLambdaOptional(x: Nat): Nat =
    applyOptional(x, some[Pi(y: Nat, Nat)](lam(y: Nat) => suc y))
  requireCompiled()

let absent = none(NatFn)
let incrementCallback: NatFn = increment
let present = some(incrementCallback)
doAssert keepOptional(absent).isNone
doAssert eponymCompiledRepr_keepOptional(absent).isNone
let kept = keepOptional(present)
let directKept = eponymCompiledRepr_keepOptional(present)
doAssert kept.get()(4) == 5
doAssert directKept.get()(4) == 5
doAssert applyOptional(4, absent) == 0
doAssert eponymCompiledRepr_applyOptional(4, absent) == 0
doAssert applyOptional(4, present) == 5
doAssert eponymCompiledRepr_applyOptional(4, present) == 5

let capturedBy = 7
let captured: NatFn = proc(x: int): int = x + capturedBy
doAssert applyOptional(4, some(captured)) == 11
doAssert eponymCompiledRepr_applyOptional(4, some(captured)) == 11
doAssert checkedLambdaOptional(4) == 5
doAssert eponymCompiledRepr_checkedLambdaOptional(4) == 5

echo "test_option_callable_composition: strict callable Option composition passed"
