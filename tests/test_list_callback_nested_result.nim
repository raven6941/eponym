## A List of callbacks may return a recursively composed Option/List value.
import std/[options, strutils]
import eponym_mac

type NatListCallback = proc(n: int): Option[seq[int]] {.closure.}

let singletonOrAbsent: NatListCallback =
  proc(n: int): Option[seq[int]] =
    if n == 0: none(seq[int]) else: some(@[n, n + 1])

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc firstCallbackResult(amount: Nat,
      fs: List[Pi(k: Nat, Option[List[Nat]])]): Option[List[Nat]] =
    listElim[Pi(k: Nat, Option[List[Nat]]),
      lam(xs: List[Pi(k: Nat, Option[List[Nat]])]) => Option[List[Nat]]](
      none (List Nat),
      lam(f: Pi(k: Nat, Option[List[Nat]])) =>
        lam(tail: List[Pi(k: Nat, Option[List[Nat]])]) =>
        lam(ih: Option[List[Nat]]) => f amount,
      fs)
  requireCompiled()

let callbacks: seq[NatListCallback] = @[singletonOrAbsent]
let empty: seq[NatListCallback] = @[]
doAssert firstCallbackResult(1, empty).isNone
doAssert eponymCompiledRepr_firstCallbackResult(1, empty).isNone
doAssert firstCallbackResult(0, callbacks).isNone
doAssert eponymCompiledRepr_firstCallbackResult(0, callbacks).isNone
doAssert firstCallbackResult(1, callbacks) == some(@[1, 2])
doAssert eponymCompiledRepr_firstCallbackResult(1, callbacks) == some(@[1, 2])

let negativeNested: NatListCallback = proc(n: int): Option[seq[int]] = some(@[-1])
var typedRejected = false
try:
  discard firstCallbackResult(1, @[negativeNested])
except ValueError as error:
  typedRejected = "negative" in error.msg
doAssert typedRejected

var directRejected = false
try:
  discard eponymCompiledRepr_firstCallbackResult(1, @[negativeNested])
except ValueError as error:
  directRejected = "negative" in error.msg
doAssert directRejected

var negativeArgumentRejected = false
try:
  discard eponymCompiledRepr_firstCallbackResult(-1, callbacks)
except ValueError as error:
  negativeArgumentRejected = "negative" in error.msg
doAssert negativeArgumentRejected

echo "test_list_callback_nested_result: recursive callback result validation passed"
