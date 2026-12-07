import runtime_indexed_family_producer
import runtime_indexed_family_consumer
import fixtures/runtime_indexed_family_host
import eponym_embed

when defined(eponymRuntimeBridgeTests):
  import eponym_init
  import std/os
  import runtime_indexed_family_codec
  let codecGlobals = getGlobalsDir(parentDir(currentSourcePath()),
    "import \"fixtures/runtime_indexed_family_generic.ep\"")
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

echo "test_runtime_indexed_family_generic: generic typed representation passed"
