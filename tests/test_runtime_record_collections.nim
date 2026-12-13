## #805: derived finite record products compose through runtime collections.

import std/options
import eponym_mac

eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  record(CountPair):
    field(left, Nat)
    field(right, Nat)
  runtimeDerive(CountPair)
  runtimeList(List)
  runtimeOption(Option)
  proc listIdentity(values: List[CountPair]): List[CountPair] = values
  proc optionIdentity(value: Option[CountPair]): Option[CountPair] = value
  proc leftCount(value: CountPair): Nat = value.left
  proc listOptionIdentity(values: List[Option[CountPair]]):
      List[Option[CountPair]] = values
  requireCompiled()

template dependentRecordCollectionMustFail(): untyped =
  eponymBlock:
    import "../lib/nat.ep"
    import "../lib/vec.ep"
    import "../lib/list.ep"
    postulate(Int, Univ)
    runtimeType(Int, int)
    runtimeType(Nat, int)
    runtimeVector(Vec)
    record(IndexedRecord):
      field(size, Nat)
      field(items, Vec[Int, size])
    runtimeDerive(IndexedRecord)
    proc identity(values: List[IndexedRecord]): List[IndexedRecord] = values
    requireCompiled()

const dependentRecordCollectionRejected =
  not compiles(dependentRecordCollectionMustFail())

eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  record(CountCell):
    field(count, Nat)
    field(copy, Nat)
  runtimeDerive(CountCell)
  runtimeVector(Vec)
  proc vectorIdentity(values: Vec[CountCell, 2]): Vec[CountCell, 2] = values
  requireCompiled()

when isMainModule:
  let valid = listIdentity(@[(f0: 2, f1: 5)])
  doAssert valid == @[(f0: 2, f1: 5)]
  doAssert leftCount((f0: 2, f1: 5)) == 2
  let optionValue = optionIdentity(some((f0: 2, f1: 5))).get
  doAssert optionValue[0] == 2
  let validNested = listOptionIdentity(@[some((f0: 2, f1: 5)), none[(int, int)]()])
  doAssert validNested.len == 2
  var rejected = false
  try:
    discard listIdentity(@[(f0: -1, f1: 5)])
  except ValueError:
    rejected = true
  doAssert rejected, "Nat fields inside List[derived record] must be validated"
  rejected = false
  try:
    discard optionIdentity(some((f0: -1, f1: 5)))
  except ValueError:
    rejected = true
  doAssert rejected, "Nat fields inside Option[derived record] must be validated"
  rejected = false
  try:
    discard listOptionIdentity(@[some((f0: -1, f1: 5))])
  except ValueError:
    rejected = true
  doAssert rejected, "Nat fields inside List[Option[derived record]] must be validated"
  let validVec = vectorIdentity([(f0: 3, f1: 3), (f0: 4, f1: 4)])
  doAssert validVec[1][0] == 4
  rejected = false
  try:
    discard vectorIdentity([(f0: -1, f1: 3), (f0: 4, f1: 4)])
  except ValueError:
    rejected = true
  doAssert rejected, "Nat fields inside Vec[derived record] must be validated"
  doAssert dependentRecordCollectionRejected,
    "dependent product layouts must remain fail-closed"
