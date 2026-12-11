## Bare and partially-applied generic helpers as function values (#805).
##
## The definition-head counterpart of constructor eta-expansion
## (`test_ctor_function_value.nim`): an inline generic helper with only
## its type arguments supplied (`map[Nat, Nat]` as a definition body),
## or partially applied (`map[Nat, Nat](suc)` awaiting its list),
## eta-expands at a position with a known expected function
## representation — definition result, closure result, List/Option
## callable element, and function-typed argument. Previously these
## beta-reduced to an unapplied lambda and failed strict compilation.
## The saturated application keeps its validation: out-of-domain host
## values are still rejected at call time, typed and direct.
import std/options
import eponym_mac

eponymBlock:
  import "../lib/schemes.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc inc(x: Nat): Nat = suc(x)
  proc getInc(): Pi(x: Nat, Nat) = inc
  proc mapSuc(): Pi(xs: List[Nat], List[Nat]) = map[Nat, Nat](suc)
  proc natMap(): Pi(f: Pi(x: Nat, Nat), Pi(xs: List[Nat], List[Nat])) =
    map[Nat, Nat]
  proc maker(): Pi(u: Nat, Pi(xs: List[Nat], List[Nat])) =
    lam(u: Nat) => map[Nat, Nat](suc)
  proc funcs(): List[Pi(xs: List[Nat], List[Nat])] =
    cons[Pi(xs: List[Nat], List[Nat])](map[Nat, Nat](suc),
      vecnil[Pi(xs: List[Nat], List[Nat])]())
  proc applyMapSuc(m: Pi(xs: List[Nat], List[Nat]), xs: List[Nat]): List[Nat] =
    m(xs)
  proc viaArg(xs: List[Nat]): List[Nat] = applyMapSuc(map[Nat, Nat](suc), xs)
  proc maybeMapSuc(): Option[Pi(xs: List[Nat], List[Nat])] =
    some[Pi(xs: List[Nat], List[Nat])](map[Nat, Nat](suc))
  requireCompiled()

doAssert getInc()(4) == 5
doAssert mapSuc()(@[1, 2]) == @[2, 3]
doAssert eponymCompiledRepr_mapSuc(@[1, 2]) == @[2, 3]
let incHost = proc(x: int): int = x + 1
doAssert natMap()(incHost, @[1]) == @[2]
doAssert eponymCompiledRepr_natMap(incHost, @[1]) == @[2]
doAssert maker()(0, @[1]) == @[2]
doAssert funcs()[0](@[1]) == @[2]
doAssert viaArg(@[1]) == @[2]
doAssert maybeMapSuc().get()(@[1]) == @[2]
for badCall in [proc(): seq[int] = mapSuc()(@[-1]),
                proc(): seq[int] = natMap()(proc(x: int): int = -1, @[1]),
                proc(): seq[int] = eponymCompiledRepr_natMap(proc(x: int): int = -1, @[1])]:
  var rejected = false
  try: discard badCall()
  except ValueError: rejected = true
  doAssert rejected
echo "test_generic_helper_eta: passed"
