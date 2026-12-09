## Strict Vec callable composition (#784), following the List slice in #777.
import eponym_mac

type NatFn = proc(x: int): int {.closure.}
proc inc(x: int): int = x + 1

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc applyFirst(n: Nat, values: Vec[Pi(y: Nat, Nat), n]): Nat =
    vecElim[Pi(y: Nat, Nat),
      lam(i: Nat) => lam(xs: Vec[Pi(y: Nat, Nat), i]) => Nat](
      zero,
      lam(i: Nat) => lam(f: Pi(y: Nat, Nat)) =>
        lam(tail: Vec[Pi(y: Nat, Nat), i]) =>
          lam(ih: Nat) => f 4,
      n, values)
  proc checkedLambdaFirst(): Nat =
    applyFirst(1, cons[Pi(y: Nat, Nat), zero](
      lam(y: Nat) => suc y, vecnil[Pi(y: Nat, Nat)]()))
  requireCompiled()

let callbacks: seq[NatFn] = @[inc]
doAssert applyFirst(1, callbacks) == 5
doAssert eponymCompiledRepr_applyFirst(1, callbacks) == 5
doAssert checkedLambdaFirst() == 5
doAssert eponymCompiledRepr_checkedLambdaFirst() == 5

let capturedBy = 9
let captured: NatFn = proc(x: int): int = x + capturedBy
doAssert applyFirst(1, @[captured]) == 13
doAssert eponymCompiledRepr_applyFirst(1, @[captured]) == 13

echo "test_vec_callable_composition: strict callable Vec composition passed"
