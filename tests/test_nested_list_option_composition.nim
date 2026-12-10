## Nested List/Option closure across typed and direct runtime boundaries.
import std/options
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeOption(Option)

  proc keepNestedLists(values: List[List[Nat]]): List[List[Nat]] = values
  proc keepOptionalList(value: Option[List[Nat]]): Option[List[Nat]] = value
  proc keepListOfOptionalLists(
      values: List[Option[List[Nat]]]): List[Option[List[Nat]]] = values
  proc keepListOfProducts(
      values: List[Sig(Option[Nat], List[Nat])]):
      List[Sig(Option[Nat], List[Nat])] = values
  requireCompiled()

let nested = @[@[1, 2], @[], @[3]]
doAssert keepNestedLists(nested) == nested
doAssert eponymCompiledRepr_keepNestedLists(nested) == nested

let optionalList = some(@[4, 5])
doAssert keepOptionalList(optionalList) == optionalList
doAssert eponymCompiledRepr_keepOptionalList(optionalList) == optionalList
doAssert keepOptionalList(none(seq[int])).isNone
doAssert eponymCompiledRepr_keepOptionalList(none(seq[int])).isNone

let listOfOptionalLists = @[
  none(seq[int]), some(@[6, 7]), some(newSeq[int]())]
doAssert keepListOfOptionalLists(listOfOptionalLists) == listOfOptionalLists
doAssert eponymCompiledRepr_keepListOfOptionalLists(listOfOptionalLists) ==
  listOfOptionalLists

let listOfProducts = @[(none(int), @[8]), (some(9), newSeq[int]())]
doAssert keepListOfProducts(listOfProducts) == listOfProducts
doAssert eponymCompiledRepr_keepListOfProducts(listOfProducts) == listOfProducts

for reject in [
    proc() = discard keepNestedLists(@[@[-1]]),
    proc() = discard eponymCompiledRepr_keepNestedLists(@[@[-1]]),
    proc() = discard keepOptionalList(some(@[-1])),
    proc() = discard eponymCompiledRepr_keepOptionalList(some(@[-1])),
    proc() = discard keepListOfOptionalLists(@[some(@[-1])]),
    proc() = discard eponymCompiledRepr_keepListOfOptionalLists(@[some(@[-1])]),
    proc() = discard keepListOfProducts(@[(none(int), @[-1])]),
    proc() = discard eponymCompiledRepr_keepListOfProducts(
      @[(none(int), @[-1])])]:
  var rejected = false
  try:
    reject()
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "nested public boundary rejects a negative Nat"

echo "test_nested_list_option_composition: passed"
