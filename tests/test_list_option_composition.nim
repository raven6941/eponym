## Strict List[Option[Nat]] direct-codegen and boundary coverage.
import std/options
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)

  proc keepOptions(values: List[Option[Nat]]): List[Option[Nat]] = values
  proc optionCount(values: List[Option[Nat]]): Nat =
    length (Option Nat) values
  requireCompiled()

doAssert keepOptions(@[]) == @[]
doAssert keepOptions(@[none(int), some(2)]) == @[none(int), some(2)]
doAssert optionCount(@[none(int), some(2), some(4)]) == 3
doAssert eponymCompiledRepr_keepOptions(@[none(int), some(7)]) ==
  @[none(int), some(7)]
doAssert eponymCompiledRepr_optionCount(@[none(int), some(2)]) == 2

var rejected = false
try:
  discard keepOptions(@[some(-1)])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected, "typed List[Option[Nat]] boundary validates nested Nat"

rejected = false
try:
  discard eponymCompiledRepr_keepOptions(@[some(-1)])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected,
  "direct List[Option[Nat]] boundary validates nested Nat"

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)

  proc keepOptionPoints(values: List[Option[Sig(Nat, Bool)]]):
      List[Option[Sig(Nat, Bool)]] = values
  requireCompiled()

doAssert keepOptionPoints(@[none((int, bool)), some((4, true))]) ==
  @[none((int, bool)), some((4, true))]
doAssert eponymCompiledRepr_keepOptionPoints(
  @[none((int, int)), some((4, 1))]) == @[none((int, int)), some((4, 1))]

rejected = false
try:
  discard eponymCompiledRepr_keepOptionPoints(@[some((4, 2))])
except ValueError as err:
  rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
doAssert rejected,
  "direct List[Option[Sigma]] boundary validates Bool-as-int payload"

rejected = false
try:
  discard keepOptionPoints(@[some((-1, true))])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected,
  "typed List[Option[Sigma]] boundary validates Nat payload"

echo "test_list_option_composition: strict List Option composition passed"
