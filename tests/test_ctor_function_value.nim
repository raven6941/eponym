## Bare and partially-applied constructors as function values (#805).
##
## A constructor reference at a position with a known expected function
## representation eta-expands into a typed closure whose body is the
## saturated constructor: `suc` passed to `map` (the #811 fold-fusion
## example), `cons Nat x` awaiting its tail, constructors stored in
## List/Option elements, and definitions returning a constructor. The
## saturated path still owns validation, so `suc` keeps its checked
## successor overflow/negative guards.
import std/options
import eponym_mac

eponymBlock:
  import "../lib/schemes.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc mapThenLength(xs: List[Nat]): Nat =
    length[Nat](map[Nat, Nat](suc, xs))
  proc incAll(xs: List[Nat]): List[Nat] = map[Nat, Nat](suc, xs)
  proc applyInc(f: Pi(x: Nat, Nat), x: Nat): Nat = f(x)
  proc viaFormal(x: Nat): Nat = applyInc(suc, x)
  proc prependOne(xs: List[Nat]): List[List[Nat]] =
    map[List[Nat], List[Nat]](cons[Nat](1),
      cons[List[Nat]](xs, vecnil[List[Nat]]()))
  proc funcs(): List[Pi(x: Nat, Nat)] =
    cons[Pi(x: Nat, Nat)](suc, vecnil[Pi(x: Nat, Nat)]())
  proc maybeFunc(): Option[Pi(x: Nat, Nat)] =
    some[Pi(x: Nat, Nat)](suc)
  proc returnsSuc(): Pi(x: Nat, Nat) = suc
  proc maker(): Pi(u: Nat, Pi(y: Nat, Nat)) = lam(u: Nat) => suc
  proc applyMaker(f: Pi(u: Nat, Pi(y: Nat, Nat)), x: Nat): Nat = f(0)(x)
  proc viaMaker(x: Nat): Nat = applyMaker(lam(u: Nat) => suc, x)
  requireCompiled()

doAssert mapThenLength(@[1, 2, 3]) == 3
doAssert eponymCompiledRepr_mapThenLength(@[1, 2, 3]) == 3
doAssert incAll(@[1, 2]) == @[2, 3]
doAssert eponymCompiledRepr_incAll(@[1, 2]) == @[2, 3]
doAssert viaFormal(4) == 5
doAssert prependOne(@[7, 8]) == @[@[1, 7, 8]]
doAssert funcs()[0](9) == 10
doAssert maybeFunc().get()(9) == 10
doAssert returnsSuc()(9) == 10
doAssert maker()(0, 9) == 10
doAssert viaMaker(9) == 10

# The eta-expanded `suc` is the checked successor, not a bare `+ 1`:
# negative and overflowing host values are rejected at call time.
for bad in [-1, high(int)]:
  var rejected = false
  try:
    discard incAll(@[bad])
  except ValueError:
    rejected = true
  doAssert rejected, "eta-expanded suc rejects out-of-domain Nat"

echo "test_ctor_function_value: passed"
