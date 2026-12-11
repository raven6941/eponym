## Curried and higher-order callback adaptation at the runtime boundary.
##
## Nim parses `A -> B -> C` left-associatively while Eponym's arrow is
## right-associative, so the wrapper layer must read an unparenthesized
## arrow chain as a curried telescope matching the flattened closure ABI.
## A parenthesized operand `(A -> B) -> C` stays one higher-order
## argument. With `runtimeType(Bool, int)` every Bool position in the
## telescope adapts between the typed `bool` surface and the direct
## `int` encoding, in both directions.
import std/strutils
import eponym_mac

proc hostCurriedPair(a, b: int): tuple[first: int, second: int] =
  (a + b, if a < b: 1 else: 0)
proc hostBadCurriedPair(a, b: int): tuple[first: int, second: int] =
  (a + b, 2)

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc curriedNat(g: Nat -> Nat -> Nat): Nat = g(1)(2)
  proc curriedBool(g: Bool -> Bool -> Bool): Bool = g(true)(false)
  proc mixedCurried(g: Nat -> Bool -> Bool): Bool = g(3)(true)
  proc negate(b: Bool): Bool = not b
  proc higherOrder(g: (Bool -> Bool) -> Bool): Bool = g(negate)
  proc inList(v: List[Pi(x: Bool, Bool -> Bool)]): Bool =
    listElim[Pi(x: Bool, Bool -> Bool),
      lam(xs: List[Pi(x: Bool, Bool -> Bool)]) => Bool](
      true,
      lam(g: Pi(x: Bool, Bool -> Bool)) =>
        lam(tail: List[Pi(x: Bool, Bool -> Bool)]) =>
          lam(ih: Bool) => g(true)(false),
      v)
  proc returningCurried(flag: Bool): Bool -> Bool -> Bool =
    lam(a: Bool) => lam(b: Bool) => boolEq(flag, boolEq(a, b))
  # A curried pair postulate: extracting the pair result type after the
  # argument telescope must flatten the arrow chain, not read it as
  # (Nat -> Nat) -> Sig(...).
  postulate(makeCurriedPair, Nat -> Nat -> Sig(Nat, Bool))
  bindPostulatePair(makeCurriedPair, hostCurriedPair, Nat, Nat, Nat, Bool)
  proc useCurriedPair(a: Nat, b: Nat): Sig(Nat, Bool) =
    makeCurriedPair(a)(b)
  postulate(makeBadCurriedPair, Nat -> Nat -> Sig(Nat, Bool))
  bindPostulatePair(makeBadCurriedPair, hostBadCurriedPair,
    Nat, Nat, Nat, Bool)
  proc useBadCurriedPair(a: Nat, b: Nat): Sig(Nat, Bool) =
    makeBadCurriedPair(a)(b)
  requireCompiled()

let addNat: proc(x, y: int): int {.closure.} =
  proc(x, y: int): int = x + y
doAssert curriedNat(addNat) == 3
doAssert eponymCompiledRepr_curriedNat(addNat) == 3

let eqBool: proc(x, y: bool): bool {.closure.} =
  proc(x, y: bool): bool = x == y
let eqInt: proc(x, y: int): int {.closure.} =
  proc(x, y: int): int = (if x == y: 1 else: 0)
let badInt: proc(x, y: int): int {.closure.} =
  proc(x, y: int): int = 2
doAssert curriedBool(eqBool) == false
doAssert eponymCompiledRepr_curriedBool(eqInt) == 0

let mixedBool: proc(x: int, y: bool): bool {.closure.} =
  proc(x: int, y: bool): bool = x == 3 and y
let mixedInt: proc(x, y: int): int {.closure.} =
  proc(x, y: int): int = (if x == 3 and y == 1: 1 else: 0)
doAssert mixedCurried(mixedBool)
doAssert eponymCompiledRepr_mixedCurried(mixedInt) == 1

let applyToTrue: proc(g: proc(x: bool): bool {.closure.}): bool {.closure.} =
  proc(g: proc(x: bool): bool {.closure.}): bool = g(true)
let applyToOne: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = g(1)
doAssert higherOrder(applyToTrue) == false
doAssert eponymCompiledRepr_higherOrder(applyToOne) == 0

doAssert inList(@[eqBool]) == false
doAssert eponymCompiledRepr_inList(@[eqInt]) == 0

doAssert returningCurried(true)(true, false) == false
doAssert returningCurried(false)(true, false)
doAssert eponymCompiledRepr_returningCurried(1, 1, 0) == 0
doAssert eponymCompiledRepr_returningCurried(0, 1, 0) == 1

doAssert useCurriedPair(1, 2) == (3, true)
doAssert eponymCompiledRepr_useCurriedPair(1, 2) == (3, 1)

# The direct boundary still rejects a host callback whose Bool result is
# not canonical, at any telescope position.
for reject in [
    proc() = discard eponymCompiledRepr_curriedBool(badInt),
    proc() = discard eponymCompiledRepr_inList(@[badInt]),
    proc() = discard useBadCurriedPair(1, 2),
    proc() = discard eponymCompiledRepr_useBadCurriedPair(1, 2)]:
  var rejected = false
  try:
    reject()
  except ValueError as err:
    rejected = err.msg.contains("Bool")
  doAssert rejected, "direct boundary rejects noncanonical callback Bool"

echo "test_curried_callback_adaptation: passed"
