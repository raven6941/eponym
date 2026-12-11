## Callback argument/result adaptation across the Bool-as-int boundary.
##
## With `runtimeType(Bool, int)` the typed wrapper exposes Bool as Nim
## `bool` while the direct representation encodes it as `int`. Data
## positions (List/Sigma/Option payloads) already adapt recursively; a
## callback whose argument or result mentions Bool must adapt the same
## way, in both directions, wherever the callable sits.
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)
  runtimeOption(Option)

  proc applyNot(g: Bool -> Bool): Bool = g(true)
  proc applyToPair(g: Sig(Bool, Nat) -> Bool): Bool = g((true, 3))
  proc applyList(g: List[Bool] -> Nat, xs: List[Bool]): Nat = g(xs)
  proc makePair(g: Nat -> Sig(Bool, List[Bool])): Sig(Bool, List[Bool]) =
    g(3)
  proc inProduct(v: Sig(Bool -> Bool, Bool)): Bool = fst(v)(snd(v))
  proc inList(v: List[Pi(x: Bool, Bool)]): Bool =
    listElim[Pi(x: Bool, Bool), lam(xs: List[Pi(x: Bool, Bool)]) => Bool](
      true,
      lam(g: Pi(x: Bool, Bool)) => lam(tail: List[Pi(x: Bool, Bool)]) =>
        lam(ih: Bool) => g(true),
      v)
  proc returningCallback(flag: Bool): Bool -> Bool =
    lam(b: Bool) => boolEq(flag, b)
  requireCompiled()

let notBool: proc(x: bool): bool {.closure.} =
  proc(x: bool): bool = not x
let notInt: proc(x: int): int {.closure.} =
  proc(x: int): int = 1 - x
let badInt: proc(x: int): int {.closure.} =
  proc(x: int): int = 2

doAssert applyNot(notBool) == false
doAssert eponymCompiledRepr_applyNot(notInt) == 0

let pairBool: proc(x: (bool, int)): bool {.closure.} =
  proc(x: (bool, int)): bool = x[0] and x[1] == 3
let pairInt: proc(x: (int, int)): int {.closure.} =
  proc(x: (int, int)): int = (if x[0] == 1 and x[1] == 3: 1 else: 0)
doAssert applyToPair(pairBool)
doAssert eponymCompiledRepr_applyToPair(pairInt) == 1

proc countTrueImpl(xs: seq[bool]): int =
  for x in xs:
    if x: inc result
proc countOneImpl(xs: seq[int]): int =
  for x in xs:
    if x == 1: inc result
let countTrue: proc(xs: seq[bool]): int {.closure.} = countTrueImpl
let countOne: proc(xs: seq[int]): int {.closure.} = countOneImpl
doAssert applyList(countTrue, @[true, false]) == 1
doAssert eponymCompiledRepr_applyList(countOne, @[1, 0]) == 1

let pairOf: proc(x: int): (bool, seq[bool]) {.closure.} =
  proc(x: int): (bool, seq[bool]) = (x == 3, @[true, false])
let pairOfInt: proc(x: int): (int, seq[int]) {.closure.} =
  proc(x: int): (int, seq[int]) = (1, @[1, 0])
doAssert makePair(pairOf) == (true, @[true, false])
doAssert eponymCompiledRepr_makePair(pairOfInt) == (1, @[1, 0])

doAssert inProduct((notBool, true)) == false
doAssert eponymCompiledRepr_inProduct((notInt, 1)) == 0
doAssert inList(@[notBool]) == false
doAssert eponymCompiledRepr_inList(@[notInt]) == 0

doAssert returningCallback(true)(false) == false
doAssert returningCallback(false)(false)
doAssert eponymCompiledRepr_returningCallback(1, 0) == 0
doAssert eponymCompiledRepr_returningCallback(0, 0) == 1

# The direct boundary still rejects a host callback whose Bool result is
# not canonical, wherever the callable sits.
for reject in [
    proc() = discard eponymCompiledRepr_applyNot(badInt),
    proc() = discard eponymCompiledRepr_inProduct((badInt, 1)),
    proc() = discard eponymCompiledRepr_inList(@[badInt])]:
  var rejected = false
  try:
    reject()
  except ValueError as err:
    rejected = err.msg.contains("Bool")
  doAssert rejected, "direct boundary rejects noncanonical callback Bool"

echo "test_callback_bool_int_adaptation: passed"
