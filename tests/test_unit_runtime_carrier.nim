## Issue #864: `unitTy`/`unitv` as an ordinary runtime value.
##
## The unit carrier is Nim `tuple[]`: a real, storable zero-information
## type (unlike `void`) that composes in containers, Sigma components,
## and callback signatures. It has exactly one value, so neither
## boundary validates it; the Value-level decoder rejects non-`unitv`
## values instead of discarding them.
##
## Run from the repo root:
##   nim c -r --hints:off --path:src --path:src/eponym \
##       tests/test_unit_runtime_carrier.nim
import std/options
import eponym_mac

# Strict direct codegen: unit crosses both boundaries and composes.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc unitValue(): unitTy = unitv
  proc consumeUnit(u: unitTy): Nat = 7
  proc unitPair(): Sig(u: unitTy, Nat) = ((unitv, 3))
  proc unitSecond(): Sig(n: Nat, unitTy) = ((4, unitv))
  proc unitVec(xs: Vec[unitTy, 2]): Vec[unitTy, 2] = xs
  proc makeUnitVec(): Vec[unitTy, 2] =
    cons[unitTy, 1](unitv, cons[unitTy, 0](unitv, vecnil[unitTy]()))
  proc unitOpt(x: Option[unitTy]): Option[unitTy] = x
  proc callWithUnit(f: Pi(u: unitTy, Nat)): Nat = f unitv
  proc makeUnitFn(): Pi(u: unitTy, Nat) = lam(u: unitTy) => 9
  proc unitCallbackResult(f: Pi(n: Nat, unitTy)): unitTy = f 1
  requireCompiled()

doAssert unitValue() == ()
doAssert consumeUnit(()) == 7
doAssert unitPair() == ((), 3)
doAssert unitSecond() == (4, ())
doAssert unitVec([(), ()]) == [(), ()]
doAssert makeUnitVec() == [(), ()]
doAssert unitOpt(some(())).isSome
doAssert unitOpt(none(tuple[])).isNone
doAssert callWithUnit(proc(u: tuple[]): int {.closure.} = 42) == 42
doAssert makeUnitFn()(()) == 9
doAssert unitCallbackResult(
  proc(n: int): tuple[] {.closure.} = ()) == ()

# List composition (separate block: list.ep and vec.ep both declare
# `cons`/`nil`).
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeList(List)

  proc unitList(xs: List[unitTy]): List[unitTy] = xs
  proc prependUnit(xs: List[unitTy]): List[unitTy] =
    cons[unitTy] unitv xs
  requireCompiled()

doAssert unitList(@[(), ()]) == @[(), ()]
doAssert prependUnit(@[()]) == @[(), ()]

# Non-strict typed wrapper over the Value path: encode/decode through
# `unitToValue`/`valueToUnit`, including a host callback.
eponymBlock:
  import "../lib/nat.ep"
  runtimeType(Nat, int)

  proc looseUnit(): unitTy = unitv
  proc looseConsume(u: unitTy): Nat = 5
  proc looseCall(f: Pi(u: unitTy, Nat)): Nat = f unitv

doAssert looseUnit() == ()
doAssert looseConsume(()) == 5
doAssert looseCall(proc(u: tuple[]): int {.closure.} = 11) == 11

echo "unit runtime carrier: ok"
