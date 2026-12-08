import runtime_indexed_family_producer
import runtime_indexed_family_consumer
import runtime_indexed_relation_producer
import runtime_indexed_relation_consumer
import fixtures/runtime_indexed_family_host
import eponym_embed

when defined(eponymRuntimeBridgeTests):
  import eponym_init
  import std/os
  import runtime_indexed_family_codec
  import runtime_indexed_relation_codec
  let codecGlobals = getGlobalsDir(parentDir(currentSourcePath()),
    "import \"fixtures/runtime_indexed_family_generic.ep\"")
  let relationCodecGlobals = getGlobalsDir(parentDir(currentSourcePath()),
    "import \"fixtures/runtime_indexed_relation.ep\"")
  let crossFamilyGlobals = getGlobalsDir(parentDir(currentSourcePath()),
    "import \"fixtures/runtime_indexed_cross_family.ep\"")
  let relationShape = runtimeIndexedFamilyShape(relationCodecGlobals,
    "IndexedRelation")
  let relationNode = relationShape.constructors[1]
  doAssert relationNode.indexArgumentPosition == 1
  doAssert relationNode.recursiveArgumentPositions == @[2]
  doAssert relationNode.recursiveArgumentIndices[0].kind == rnieArgument
  doAssert relationNode.recursiveArgumentIndices[0].argumentPosition == 0
  doAssert relationNode.vectorPayloadIndices[0].argumentPosition == 0
  let relationSumShape = relationShape.constructors[3]
  doAssert relationSumShape.resultIndex.kind == rnieAdd
  doAssert relationSumShape.resultIndex.left[].argumentPosition == 0
  doAssert relationSumShape.resultIndex.right[].argumentPosition == 1
  let relationWithSumChildShape = relationShape.constructors[4]
  doAssert relationWithSumChildShape.recursiveArgumentIndices[0].kind == rnieAdd
  doAssert relationWithSumChildShape.vectorPayloadIndices[0].kind == rnieAdd
  let crossFamilyShape = runtimeIndexedFamilyShape(crossFamilyGlobals, "CExpr")
  doAssert not crossFamilyShape.hasIndex
  doAssert crossFamilyShape.maxChildren == 2
  let addShape = crossFamilyShape.constructors[1]
  doAssert addShape.recursiveArgumentPositions == @[0, 1]
  let logSumShape = crossFamilyShape.constructors[2]
  doAssert logSumShape.payloadArgumentPositions == @[1]
  doAssert logSumShape.externalIndexedFamilyArguments == @[1]
  doAssert logSumShape.externalIndexedFamilyNames == @["VExpr"]
  doAssert logSumShape.externalIndexedFamilyIndices.len == 1
  doAssert logSumShape.externalIndexedFamilyIndices[0].kind == tV
  doAssert int(logSumShape.externalIndexedFamilyIndices[0].idx) == 0
  let expectedGenericIndexed2 = callRuntimeValue(
    runtimeGlobalValue(codecGlobals, "GenericIndexed"),
    @[natToValue(2, codecGlobals)])
  proc rejectsWrongIndexedValue(value: RuntimeValue): bool =
    try:
      validateRuntimeValueAgainstType(value, expectedGenericIndexed2,
        codecGlobals)
    except ValueError:
      return true
    false
  let rawWrongIndex = callRuntimeValue(
    runtimeGlobalValue(codecGlobals, "genericScalar"), @[
      natToValue(1, codecGlobals),
      toHostValueWithType(8.0, runtimeGlobalValue(codecGlobals, "Float"))])
  let rawWrongTag = runtimeGlobalValue(codecGlobals, "genericEmpty")
  let rawWrongSpine = callRuntimeValue(
    runtimeGlobalValue(codecGlobals, "genericScalar"),
    @[natToValue(2, codecGlobals)])
  doAssert rejectsWrongIndexedValue(rawWrongIndex)
  doAssert rejectsWrongIndexedValue(rawWrongTag)
  doAssert rejectsWrongIndexedValue(rawWrongSpine)

let empty = makeEmpty()
doAssert runtimeIndexedFamilyConstructor(empty) == 0
doAssert runtimeIndexedFamilyIndex(empty) == 0
doAssert runtimeIndexedFamilyPayload(empty).isA

let scalar = makeScalar(2, 4.5)
doAssert runtimeIndexedFamilyConstructor(scalar) == 1
doAssert runtimeIndexedFamilyIndex(scalar) == 2
let scalarPayload = runtimeIndexedFamilyPayload(scalar)
doAssert not scalarPayload.isA and scalarPayload.b.isA
doAssert scalarPayload.b.a.field0 == 4.5

let vector = makeVector(2, @[1.0, 3.0])
doAssert runtimeIndexedFamilyConstructor(vector) == 2
let vectorPayload = runtimeIndexedFamilyPayload(vector)
doAssert vectorPayload.b.b.isA
doAssert vectorPayload.b.b.a.field0 == @[1.0, 3.0]
var rejected = false
try:
  discard makeVector(2, @[1.0])
except ValueError:
  rejected = true
doAssert rejected

let opaque = makeOpaque(2, HostToken(id: 17))
let opaquePayload = runtimeIndexedFamilyPayload(opaque)
doAssert opaquePayload.b.b.b.isA
doAssert opaquePayload.b.b.b.a.field0.id == 17

let pair = makePair(2, scalar, vector)
doAssert runtimeIndexedFamilyConstructor(pair) == 4
doAssert runtimeIndexedFamilyIndex(pair) == 2
doAssert runtimeIndexedFamilyChild(pair, 0) == scalar
doAssert runtimeIndexedFamilyChild(pair, 1) == vector
doAssert runtimeIndexedFamilyChild(passThrough(2, pair), 1) == vector
when defined(eponymRuntimeBridgeTests):
  let codecPair = codecRoundTrip(2, pair)
  doAssert runtimeIndexedFamilyConstructor(codecPair) == 4
  doAssert runtimeIndexedFamilyConstructor(
    runtimeIndexedFamilyChild(codecPair, 1)) == 2
  doAssert runtimeIndexedFamilyPayload(
    runtimeIndexedFamilyChild(codecPair, 1)).b.b.a.field0 == @[1.0, 3.0]
rejected = false
try:
  discard passThrough(3, pair)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard makePair(2, makeScalar(1, 2.0), vector)
except ValueError:
  rejected = true
doAssert rejected

when defined(eponymRuntimeBridgeTests):
  # Host mutation after construction must be caught at both direct and Value
  # boundaries, including when the malformed node is nested in a parent.
  let missingChild = makePair(2, scalar, vector)
  testClearRuntimeIndexedFamilyChild(missingChild, 1)
  rejected = false
  try:
    discard passThrough(2, missingChild)
  except ValueError:
    rejected = true
  doAssert rejected

  var shortPayload = runtimeIndexedFamilyPayload(vector)
  shortPayload.b.b.a.field0.setLen(1)
  testSetRuntimeIndexedFamilyPayload(vector, shortPayload)
  for reject in [false, true]:
    rejected = false
    try:
      if reject:
        discard codecRoundTrip(2, pair)
      else:
        discard passThrough(2, pair)
    except ValueError:
      rejected = true
    doAssert rejected

  let malformedTag = makeScalar(2, 8.0)
  testSetRuntimeIndexedFamilyConstructor(malformedTag, 0)
  rejected = false
  try:
    discard passThrough(2, malformedTag)
  except ValueError:
    rejected = true
  doAssert rejected

  rejected = false
  try:
    discard passThrough(1, makeEmpty())
  except ValueError:
    rejected = true
  doAssert rejected # fixed constructor index must match the family index

  let extraChild = makeEmpty()
  testSetRuntimeIndexedFamilyChild(extraChild, 0, makeScalar(0, 1.0))
  rejected = false
  try:
    discard passThrough(0, extraChild)
  except ValueError:
    rejected = true
  doAssert rejected

  let wrongFamily = makeScalar(2, 8.0)
  testSetRuntimeIndexedFamilyIdentity(wrongFamily, "another-family")
  rejected = false
  try:
    discard passThrough(2, wrongFamily)
  except ValueError:
    rejected = true
  doAssert rejected

let relationEmpty = makeRelationEmpty()
let relationMiddle = makeRelationNode(0, 1, relationEmpty, @[])
let relationRoot = makeRelationNode(1, 4, relationMiddle, @[42])
doAssert runtimeIndexedFamilyIndex(relationRoot) == 4
doAssert runtimeIndexedFamilyChildExpectedIndex(relationRoot, 0) == 1
doAssert runtimeIndexedFamilyIndex(
  runtimeIndexedFamilyChild(relationRoot, 0)) == 1
doAssert validateRelation(4, relationRoot) == relationRoot
doAssert relationSize(4, relationRoot) == 2
rejected = false
try:
  discard makeRelationNode(1, 4, relationMiddle, @[])
except ValueError:
  rejected = true
doAssert rejected

let matrixRelation = makeRelationMatVec(1, 3,
  @[@[10], @[20], @[30]], relationMiddle)
doAssert runtimeIndexedFamilyIndex(matrixRelation) == 3
doAssert runtimeIndexedFamilyChildExpectedIndex(matrixRelation, 0) == 1
doAssert validateRelation(3, matrixRelation) == matrixRelation
doAssert relationSize(3, matrixRelation) == 2
let relationLeft = makeRelationNode(0, 2, relationEmpty, @[])
let relationRight = makeRelationNode(0, 3, relationEmpty, @[])
let relationCombined = makeRelationSum(2, 3, relationLeft, relationRight)
doAssert runtimeIndexedFamilyIndex(relationCombined) == 5
doAssert validateRelation(5, relationCombined) == relationCombined
doAssert relationSize(5, relationCombined) == 2
let relationWithChild = makeRelationWithSumChild(2, 3, 7,
  relationCombined, @[10, 20, 30, 40, 50])
doAssert runtimeIndexedFamilyIndex(relationWithChild) == 7
doAssert runtimeIndexedFamilyChildExpectedIndex(relationWithChild, 0) == 5
doAssert validateRelation(7, relationWithChild) == relationWithChild
doAssert relationSize(7, relationWithChild) == 3
rejected = false
try:
  discard validateRelation(4, relationCombined)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard makeRelationWithSumChild(2, 3, 7, relationCombined, @[1])
except ValueError:
  rejected = true
doAssert rejected
let relationLargest = makeRelationNode(0, high(int), relationEmpty, @[])
let relationOne = makeRelationNode(0, 1, relationEmpty, @[])
rejected = false
try:
  discard makeRelationSum(high(int), 1, relationLargest, relationOne)
except ValueError:
  rejected = true
doAssert rejected
when defined(eponymRuntimeBridgeTests):
  let encodedRelationCombined = relationCodecRoundTrip(5, relationCombined)
  doAssert runtimeIndexedFamilyIndex(encodedRelationCombined) == 5
  let encodedRelationWithChild = relationCodecRoundTrip(7, relationWithChild)
  doAssert runtimeIndexedFamilyChildExpectedIndex(
    encodedRelationWithChild, 0) == 5
  doAssert relationSize(7, encodedRelationWithChild) == 3
  rejected = false
  try:
    discard relationCodecRoundTrip(4, relationCombined)
  except ValueError:
    rejected = true
  doAssert rejected

  let forgedSumIndex = makeRelationSum(2, 3, relationLeft, relationRight)
  testSetRuntimeIndexedFamilyIndex(forgedSumIndex, 6)
  for useCodec in [false, true]:
    rejected = false
    try:
      if useCodec:
        discard relationCodecRoundTrip(6, forgedSumIndex)
      else:
        discard validateRelation(6, forgedSumIndex)
    except ValueError:
      rejected = true
    doAssert rejected

  let encodedRelationRoot = relationCodecRoundTrip(4, relationRoot)
  doAssert runtimeIndexedFamilyIndex(encodedRelationRoot) == 4
  doAssert runtimeIndexedFamilyIndex(
    runtimeIndexedFamilyChild(encodedRelationRoot, 0)) == 1
  let encodedMatrixRelation = relationCodecRoundTrip(3, matrixRelation)
  doAssert runtimeIndexedFamilyIndex(encodedMatrixRelation) == 3
  doAssert runtimeIndexedFamilyIndex(
    runtimeIndexedFamilyChild(encodedMatrixRelation, 0)) == 1
  # Exported init helpers can forge metadata unless each node's result and
  # child indices are checked against the checked constructor descriptor.
  let forgedResultIndex = makeRelationNode(1, 4, relationMiddle, @[42])
  testSetRuntimeIndexedFamilyIndex(forgedResultIndex, 5)
  for useCodec in [false, true]:
    rejected = false
    try:
      if useCodec:
        discard relationCodecRoundTrip(5, forgedResultIndex)
      else:
        discard validateRelation(5, forgedResultIndex)
    except ValueError:
      rejected = true
    doAssert rejected # stored index must match constructor resultIndex

  let forgedChildIndex = makeRelationNode(1, 4, relationMiddle, @[42])
  let alternateChild = makeRelationNode(0, 2, relationEmpty, @[])
  testSetRuntimeIndexedFamilyChild(forgedChildIndex, 0, alternateChild)
  testSetRuntimeIndexedFamilyChildExpectedIndex(forgedChildIndex, 0, 2)
  for useCodec in [false, true]:
    rejected = false
    try:
      if useCodec:
        discard relationCodecRoundTrip(4, forgedChildIndex)
      else:
        discard validateRelation(4, forgedChildIndex)
    except ValueError:
      rejected = true
    doAssert rejected # stored child index must match childIndex argument

  # Malformed host mutation after construction must still fail at both typed
  # and Value boundaries.
  var malformedMatrixPayload = runtimeIndexedFamilyPayload(matrixRelation)
  malformedMatrixPayload.b.b.a.field1[0].setLen(0)
  testSetRuntimeIndexedFamilyPayload(matrixRelation,
    malformedMatrixPayload)
  for useCodec in [false, true]:
    rejected = false
    try:
      if useCodec:
        discard relationCodecRoundTrip(3, matrixRelation)
      else:
        discard validateRelation(3, matrixRelation)
    except ValueError:
      rejected = true
    doAssert rejected
rejected = false
try:
  discard makeRelationMatVec(1, 3, @[@[10], @[20]], relationMiddle)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard makeRelationMatVec(1, 3,
    @[@[10, 11], @[20, 21], @[30, 31]], relationMiddle)
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_indexed_family_generic: generic typed representation passed"
