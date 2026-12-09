## Strict List of callable Pi values and checked-lambda construction.
import eponym_mac

type NatFn = proc(x: int): int {.closure.}
proc inc(x: int): int = x + 1
proc double(x: int): int = x * 2

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeList(List)

  proc applyFirst(x: Nat, fs: List[Pi(y: Nat, Nat)]): Nat =
    listElim[Pi(y: Nat, Nat), lam(xs: List[Pi(y: Nat, Nat)]) => Nat](
      zero,
      lam(f: Pi(y: Nat, Nat)) =>
        lam(tail: List[Pi(y: Nat, Nat)]) =>
          lam(ih: Nat) => f x,
      fs)
  proc checkedLambdaFirst(x: Nat): Nat =
    applyFirst(x, cons[Pi(y: Nat, Nat)](
      lam(y: Nat) => suc y, vecnil[Pi(y: Nat, Nat)]()))
  requireCompiled()

let callbacks: seq[NatFn] = @[inc, double]
doAssert applyFirst(4, @[]) == 0
doAssert applyFirst(4, callbacks) == 5
doAssert eponymCompiledRepr_applyFirst(4, callbacks) == 5
let capturedBy = 7
let captured: NatFn = proc(x: int): int = x + capturedBy
doAssert applyFirst(4, @[captured]) == 11
doAssert eponymCompiledRepr_applyFirst(4, @[captured]) == 11
doAssert checkedLambdaFirst(4) == 5
doAssert eponymCompiledRepr_checkedLambdaFirst(4) == 5

echo "test_list_callable_composition: strict callable List composition passed"
