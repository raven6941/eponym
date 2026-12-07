import runtime_indexed_family_producer
import runtime_indexed_family_consumer
import fixtures/runtime_indexed_family_host
import eponym_embed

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

echo "test_runtime_indexed_family_generic: generic typed representation passed"
