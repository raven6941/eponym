## Strict List of optional callable Pi values and checked-lambda construction.
import std/options
import eponym_mac

type NatFn = proc(x: int): int {.closure.}

proc inc(x: int): int = x + 1

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc applyFirstPresent(x: Nat,
      fs: List[Option[Pi(y: Nat, Nat)]]): Nat =
    listElim[Option[Pi(y: Nat, Nat)],
      lam(xs: List[Option[Pi(y: Nat, Nat)]]) => Nat](
      zero,
      lam(opt: Option[Pi(y: Nat, Nat)]) =>
        lam(tail: List[Option[Pi(y: Nat, Nat)]]) =>
        lam(ih: Nat) =>
          optionElim[Pi(y: Nat, Nat),
            lam(o: Option[Pi(y: Nat, Nat)]) => Nat](
            ih, lam(f: Pi(y: Nat, Nat)) => f x, opt),
      fs)

  proc checkedLambdaFirstPresent(x: Nat): Nat =
    applyFirstPresent(x, cons[Option[Pi(y: Nat, Nat)]](
      some[Pi(y: Nat, Nat)](lam(y: Nat) => suc y),
      vecnil[Option[Pi(y: Nat, Nat)]]()))
  requireCompiled()

let noneOnly: seq[Option[NatFn]] = @[none(NatFn)]
let callbacks: seq[Option[NatFn]] = @[none(NatFn), some[NatFn](inc)]
doAssert applyFirstPresent(4, @[]) == 0
doAssert eponymCompiledRepr_applyFirstPresent(4, @[]) == 0
doAssert applyFirstPresent(4, noneOnly) == 0
doAssert eponymCompiledRepr_applyFirstPresent(4, noneOnly) == 0
doAssert applyFirstPresent(4, callbacks) == 5
doAssert eponymCompiledRepr_applyFirstPresent(4, callbacks) == 5

let capturedBy = 7
let captured: NatFn = proc(x: int): int = x + capturedBy
let capturedCallbacks: seq[Option[NatFn]] = @[some(captured)]
doAssert applyFirstPresent(4, capturedCallbacks) == 11
doAssert eponymCompiledRepr_applyFirstPresent(4, capturedCallbacks) == 11
doAssert checkedLambdaFirstPresent(4) == 5
doAssert eponymCompiledRepr_checkedLambdaFirstPresent(4) == 5

echo "test_list_option_callable_composition: strict nested callable composition passed"
