## Bare constructors and bracket arguments at function-typed positions
## (#869).
##
## Two elaborator-side gaps adjacent to constructor/generic eta-expansion
## (`test_ctor_function_value.nim`, `test_generic_helper_eta.nim`):
##
## 1. A bare constructor missing its erased type argument (`some`,
##    `cons` with no bracket argument) now instantiates that argument
##    from the expected type in checking position — definition body and
##    function-typed argument alike — then eta-expands and compiles
##    strict like the explicit form. A genuinely polymorphic expectation
##    keeps the uninstantiated term (conversion is tried first), and a
##    shape whose expected type does not determine the argument rejects
##    naming the missing argument.
## 2. `map[Nat, Nat]` at a function-typed argument position: the macro
##    converter spliced the bracket application into the outer call
##    (`applyM map Nat Nat xs`), so the bracket arguments were never
##    consumed there. It now groups like a call argument.
import std/options
import std/strutils
import eponym_mac
import elab

eponymBlock:
  import "../lib/schemes.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc wrap(): Pi(x: Nat, Option[Nat]) = some
  proc prepend(): Pi(x: Nat, Pi(xs: List[Nat], List[Nat])) = cons
  proc natMapBare(): Pi(f: Pi(x: Nat, Nat), Pi(xs: List[Nat], List[Nat])) =
    map
  proc applyWrap(w: Pi(x: Nat, Option[Nat]), x: Nat): Option[Nat] = w(x)
  proc viaArg(x: Nat): Option[Nat] = applyWrap(some, x)
  proc applyM(m: Pi(f: Pi(x: Nat, Nat), Pi(xs: List[Nat], List[Nat])),
              xs: List[Nat]): List[Nat] = m(suc, xs)
  proc viaBracket(xs: List[Nat]): List[Nat] = applyM(map[Nat, Nat], xs)
  proc viaBareMap(xs: List[Nat]): List[Nat] = applyM(map, xs)
  requireCompiled()

doAssert wrap()(3) == some(3)
doAssert eponymCompiledRepr_wrap(3) == some(3)
doAssert prepend()(1, @[2]) == @[1, 2]
doAssert eponymCompiledRepr_prepend(1, @[2]) == @[1, 2]
doAssert natMapBare()(proc(x: int): int = x + 1, @[1]) == @[2]
doAssert viaArg(4) == some(4)
doAssert viaBracket(@[1, 2]) == @[2, 3]
doAssert viaBareMap(@[1, 2]) == @[2, 3]

# The eta-expanded bare constructor keeps the saturated validation:
# out-of-domain host values are rejected at call time.
template expectRejected(body: untyped) =
  var rejected = false
  try: discard body
  except ValueError: rejected = true
  doAssert rejected
expectRejected(wrap()(-1))
expectRejected(prepend()(-1, @[2]))
expectRejected(eponymCompiledRepr_prepend(1, @[-2]))

# Standalone (.ep) surface: same elaboration, no macro converter.
let epDefs = elabCheck("""
data(Nat, [], Univ) where
| zero : Nat
| suc (p : Nat) : Nat
data(Option, [A: Univ], Univ) where
| none : Option A
| some (value : A) : Option A
data(List, [A: Univ], Univ) where
| nil : List A
| cons (x : A) (xs : List A) : List A
proc wrap : Pi(x: Nat, Option Nat) = some
proc prepend : Pi(x: Nat, Pi(xs: List Nat, List Nat)) = cons
proc wrapPoly : Pi(A: Univ, Pi(x: A, Option A)) = some
""")
doAssert epDefs.len >= 3

# Ambiguous: the expected type does not determine the erased argument,
# so the diagnostic names it instead of leaking an unsolved meta.
var ambigMsg = ""
try:
  discard elabCheck("""
data(Nat, [], Univ) where
| zero : Nat
| suc (p : Nat) : Nat
proc constNat : Pi(A: Univ, Pi(x: Nat, Nat)) =
  lam(A: Univ) => lam(x: Nat) => x
proc bad : Pi(x: Nat, Nat) = constNat
""")
except ElabError as e:
  ambigMsg = e.msg
doAssert "cannot infer the erased type argument 'A' of 'constNat'" in ambigMsg,
  ambigMsg

echo "test_bare_ctor_bracket_arg: passed"
