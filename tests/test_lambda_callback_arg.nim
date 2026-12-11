## Lambda passed to a higher-order callback binder (#805).
##
## A variable-headed application `g(lam(x: Nat) => suc(x))` where `g` is a
## callback parameter must compile the lambda at the binder domain's
## representation closure type, like compiled-definition and
## beta-reduction arguments already do. The binder representation is
## registered for definition parameters, closure/beta/let binders, and
## eliminator case elements, so nested and curried shapes compose; a
## partially-applied callback eta-expands over the remaining domains.
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc applyToFive(g: (Nat -> Nat) -> Nat): Nat =
    g(lam(x: Nat) => suc(x))
  # Nested: lambda argument inside a returned closure capturing the
  # callback binder, and a curried lambda as the argument.
  proc nested(g: (Nat -> Nat) -> Nat): Nat -> Nat =
    lam(n: Nat) => g(lam(x: Nat) => suc(x))
  proc curriedArg(g: (Nat -> Nat -> Nat) -> Nat): Nat =
    g(lam(x: Nat) => lam(y: Nat) => suc(x))
  # Curried callback binder: lambda at the second domain.
  proc curried(g: Nat -> (Nat -> Nat) -> Nat): Nat =
    g(3)(lam(x: Nat) => suc(x))
  # Partial application of a curried callback binder, returned.
  proc partial(g: Nat -> (Nat -> Nat) -> Nat): (Nat -> Nat) -> Nat =
    g(3)
  # Bool-as-int: the lambda argument's Bool positions use the direct
  # int encoding inside, the typed bool surface outside.
  proc boolArg(g: (Bool -> Bool) -> Bool): Bool =
    g(lam(b: Bool) => not b)
  # Let-bound callback applied to a lambda; the let value is itself a
  # lambda at a function type.
  proc letBound(n: Nat): Nat =
    let h: (Nat -> Nat) -> Nat = lam(f: Nat -> Nat) => f(n)
    h(lam(x: Nat) => suc(x))
  # Callback element bound by an eliminator case.
  proc inList(v: List[Pi(f: Pi(x: Nat, Nat), Nat)]): Nat =
    listElim[Pi(f: Pi(x: Nat, Nat), Nat),
      lam(xs: List[Pi(f: Pi(x: Nat, Nat), Nat)]) => Nat](
      zero,
      lam(g: Pi(f: Pi(x: Nat, Nat), Nat)) =>
        lam(tail: List[Pi(f: Pi(x: Nat, Nat), Nat)]) =>
          lam(ih: Nat) => g(lam(x: Nat) => suc(x)),
      v)
  # Beta-reduced binder applied to a lambda.
  proc betaBound(g: (Nat -> Nat) -> Nat): Nat =
    (lam(h: (Nat -> Nat) -> Nat) => h(lam(x: Nat) => suc(x)))(g)
  # Callback projected from a pair binder.
  proc inPair(p: Sig((Nat -> Nat) -> Nat, Nat)): Nat =
    (fst p)(lam(x: Nat) => suc(x))
  # Doubly higher-order parameter: the lambda argument's expected type
  # is Pi(Pi(Nat, Nat), Nat), one level deeper than the singly
  # higher-order shapes above. Arrow-spelled, Pi-spelled, triply
  # higher-order, and Bool-as-int forms all elaborate and compile.
  proc doubly(g: ((Nat -> Nat) -> Nat) -> Nat): Nat =
    g(lam(f: Nat -> Nat) => f(5))
  proc doublyPi(g: Pi(h: Pi(f: Pi(x: Nat, Nat), Nat), Nat)): Nat =
    g(lam(f: Nat -> Nat) => f(5))
  proc triply(g: (((Nat -> Nat) -> Nat) -> Nat) -> Nat): Nat =
    g(lam(h: (Nat -> Nat) -> Nat) => h(lam(x: Nat) => suc(x)))
  proc doublyBool(g: ((Bool -> Bool) -> Bool) -> Bool): Bool =
    g(lam(f: Bool -> Bool) => f(true))
  requireCompiled()

let apply5: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = g(5)
doAssert applyToFive(apply5) == 6
doAssert eponymCompiledRepr_applyToFive(apply5) == 6

doAssert nested(apply5)(0) == 6
doAssert eponymCompiledRepr_nested(apply5, 0) == 6

let applyCurried:
    proc(g: proc(x, y: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x, y: int): int {.closure.}): int = g(5, 9)
doAssert curriedArg(applyCurried) == 6
doAssert eponymCompiledRepr_curriedArg(applyCurried) == 6

let curriedHost:
    proc(n: int, g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(n: int, g: proc(x: int): int {.closure.}): int = g(n)
doAssert curried(curriedHost) == 4
doAssert eponymCompiledRepr_curried(curriedHost) == 4
doAssert partial(curriedHost)(proc(x: int): int = x + 1) == 4
doAssert eponymCompiledRepr_partial(curriedHost,
  proc(x: int): int = x + 1) == 4

let applyTrue: proc(g: proc(x: bool): bool {.closure.}): bool {.closure.} =
  proc(g: proc(x: bool): bool {.closure.}): bool = g(true)
let applyOne: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = g(1)
let applyBad: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = 2
doAssert boolArg(applyTrue) == false
doAssert eponymCompiledRepr_boolArg(applyOne) == 0
# The direct boundary still rejects a host callback returning a
# noncanonical Bool encoding.
var rejected = false
try:
  discard eponymCompiledRepr_boolArg(applyBad)
except ValueError as err:
  rejected = err.msg.contains("Bool")
doAssert rejected, "direct boundary rejects noncanonical callback Bool"

doAssert letBound(41) == 42
doAssert eponymCompiledRepr_letBound(41) == 42

doAssert inList(@[apply5]) == 6
doAssert eponymCompiledRepr_inList(@[apply5]) == 6
doAssert inList(@[]) == 0
doAssert eponymCompiledRepr_inList(@[]) == 0

doAssert betaBound(apply5) == 6
doAssert eponymCompiledRepr_betaBound(apply5) == 6

doAssert inPair((apply5, 9)) == 6
doAssert eponymCompiledRepr_inPair((apply5, 9)) == 6

let doublyHost:
    proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}):
      int {.closure.} =
  proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}): int =
    g(proc(x: int): int = x + 1)
doAssert doubly(doublyHost) == 6
doAssert eponymCompiledRepr_doubly(doublyHost) == 6
doAssert doublyPi(doublyHost) == 6
doAssert eponymCompiledRepr_doublyPi(doublyHost) == 6

let triplyHost:
    proc(g: proc(h: proc(f: proc(x: int): int {.closure.}): int {.closure.}):
      int {.closure.}): int {.closure.} =
  proc(g: proc(h: proc(f: proc(x: int): int {.closure.}): int {.closure.}):
      int {.closure.}): int =
    g(proc(f: proc(x: int): int {.closure.}): int = f(5))
doAssert triply(triplyHost) == 6
doAssert eponymCompiledRepr_triply(triplyHost) == 6

let doublyBoolHost:
    proc(g: proc(f: proc(x: bool): bool {.closure.}): bool {.closure.}):
      bool {.closure.} =
  proc(g: proc(f: proc(x: bool): bool {.closure.}): bool {.closure.}): bool =
    g(proc(x: bool): bool = not x)
let doublyBoolIntHost:
    proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}):
      int {.closure.} =
  proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}): int =
    g(proc(x: int): int = 1 - x)
let doublyBoolBadHost:
    proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}):
      int {.closure.} =
  proc(g: proc(f: proc(x: int): int {.closure.}): int {.closure.}): int = 2
doAssert doublyBool(doublyBoolHost) == false
doAssert eponymCompiledRepr_doublyBool(doublyBoolIntHost) == 0
# The direct boundary still rejects a noncanonical Bool encoding
# returned through the doubly higher-order callback.
var doublyRejected = false
try:
  discard eponymCompiledRepr_doublyBool(doublyBoolBadHost)
except ValueError as err:
  doublyRejected = err.msg.contains("Bool")
doAssert doublyRejected,
  "direct boundary rejects noncanonical doubly higher-order Bool"

echo "test_lambda_callback_arg: passed"
