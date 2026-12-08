## Issue #735: validate scalar domains through structurally mapped records.

import runtime_nested_record_scalar_case
import runtime_nested_record_scalar_host
import ../src/eponym/eponym_embed

let valid = makeScalarRecordBox(0,
  HostScalarCell(value: 3, enabled: 1, nestedValues: @[5, 6],
    pair: (f0: 8, f1: 1)))
doAssert copyScalarRecordBox(0, valid).runtimeIndexedFamilyConstructor == 0

var negativeNatRejected = false
var negativeNat = valid
var negativeNatPayload = runtimeIndexedFamilyPayload(negativeNat)
negativeNatPayload.field0.value = -1
negativeNat.testSetRuntimeIndexedFamilyPayload(negativeNatPayload)
try:
  discard copyScalarRecordBox(0, negativeNat)
except ValueError:
  negativeNatRejected = true
doAssert negativeNatRejected, "reject a host-mutated Nat field in a record"

var invalidBoolRejected = false
var invalidBool = valid
var invalidBoolPayload = runtimeIndexedFamilyPayload(invalidBool)
invalidBoolPayload.field0.enabled = 2
invalidBool.testSetRuntimeIndexedFamilyPayload(invalidBoolPayload)
try:
  discard copyScalarRecordBox(0, invalidBool)
except ValueError:
  invalidBoolRejected = true
doAssert invalidBoolRejected,
  "reject a host-mutated Bool-as-int field in a record"

var nestedNatRejected = false
var nestedNat = valid
var nestedNatPayload = runtimeIndexedFamilyPayload(nestedNat)
nestedNatPayload.field0.nestedValues[1] = -1
nestedNat.testSetRuntimeIndexedFamilyPayload(nestedNatPayload)
try:
  discard copyScalarRecordBox(0, nestedNat)
except ValueError:
  nestedNatRejected = true
doAssert nestedNatRejected,
  "compose record validation with nested List scalar validation"

var sigmaNatRejected = false
var sigmaNat = valid
var sigmaNatPayload = runtimeIndexedFamilyPayload(sigmaNat)
sigmaNatPayload.field0.pair[0] = -1
sigmaNat.testSetRuntimeIndexedFamilyPayload(sigmaNatPayload)
try:
  discard copyScalarRecordBox(0, sigmaNat)
except ValueError:
  sigmaNatRejected = true
doAssert sigmaNatRejected, "validate Nat inside a structural Sigma field"

var sigmaBoolRejected = false
var sigmaBool = valid
var sigmaBoolPayload = runtimeIndexedFamilyPayload(sigmaBool)
sigmaBoolPayload.field0.pair[1] = 2
sigmaBool.testSetRuntimeIndexedFamilyPayload(sigmaBoolPayload)
try:
  discard copyScalarRecordBox(0, sigmaBool)
except ValueError:
  sigmaBoolRejected = true
doAssert sigmaBoolRejected,
  "validate Bool-as-int inside a structural Sigma field"

let validBatch = makeScalarBatchBox(0,
  HostScalarBatch(cells: @[
    HostScalarCell(value: 2, enabled: 0, nestedValues: @[1],
      pair: (f0: 3, f1: 1))]))
doAssert copyScalarBatchBox(0, validBatch).runtimeIndexedFamilyConstructor == 0

var nestedRecordNatRejected = false
var nestedRecordNat = validBatch
var nestedRecordPayload = runtimeIndexedFamilyPayload(nestedRecordNat)
nestedRecordPayload.field0.cells[0].value = -1
nestedRecordNat.testSetRuntimeIndexedFamilyPayload(nestedRecordPayload)
try:
  discard copyScalarBatchBox(0, nestedRecordNat)
except ValueError:
  nestedRecordNatRejected = true
doAssert nestedRecordNatRejected,
  "compose List scalar validation with a structurally mapped record"

echo "test_runtime_nested_record_scalar: passed"
