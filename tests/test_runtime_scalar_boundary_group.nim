## Issue #728: host-mutated Nat and Bool-as-int payloads are rejected at the
## external boundary during the existing mutual-family tree traversal.

import runtime_scalar_boundary_group_producer
import runtime_scalar_boundary_group_consumer
import ../src/eponym/eponym_embed
import std/options

let leafValue = scalarLeaf()
doAssert leafValue.runtimeIndexedFamilyFamilyTag == 0
doAssert leafValue.runtimeIndexedFamilyConstructor == 0

let value = scalarValueExpr(0, 42)
doAssert value.runtimeIndexedFamilyFamilyTag == 0
doAssert value.runtimeIndexedFamilyConstructor == 2
doAssert scalarCopyExpr(0, value).runtimeIndexedFamilyConstructor == 2

var negativeNatRejected = false
var negativeNatValue = value
var negativeNatPayload = runtimeIndexedFamilyPayload(negativeNatValue)
negativeNatPayload.b.b.a.field0 = -1
negativeNatValue.testSetRuntimeIndexedFamilyPayload(negativeNatPayload)
try:
  discard scalarCopyExpr(0, negativeNatValue)
except ValueError:
  negativeNatRejected = true
doAssert negativeNatRejected,
  "reject a host-mutated negative Nat payload at the external boundary"

let flagValue = scalarFlag(0, true)
doAssert flagValue.runtimeIndexedFamilyConstructor == 3
doAssert scalarCopyExpr(0, flagValue).runtimeIndexedFamilyConstructor == 3
var invalidBoolRejected = false
var invalidBoolValue = flagValue
var invalidBoolPayload = runtimeIndexedFamilyPayload(invalidBoolValue)
invalidBoolPayload.b.b.b.a.field0 = 2
invalidBoolValue.testSetRuntimeIndexedFamilyPayload(invalidBoolPayload)
try:
  discard scalarCopyExpr(0, invalidBoolValue)
except ValueError:
  invalidBoolRejected = true
doAssert invalidBoolRejected,
  "reject a host-mutated non-canonical Bool-as-int payload"

let vectorValue = scalarVectorExpr(2, @[3, 4])
doAssert scalarCopyExpr(2, vectorValue).runtimeIndexedFamilyConstructor == 4
var negativeNestedNatRejected = false
var negativeNestedNatValue = vectorValue
var negativeNestedNatPayload = runtimeIndexedFamilyPayload(
  negativeNestedNatValue)
negativeNestedNatPayload.b.b.b.b.a.field0[1] = -1
negativeNestedNatValue.testSetRuntimeIndexedFamilyPayload(
  negativeNestedNatPayload)
try:
  discard scalarCopyExpr(2, negativeNestedNatValue)
except ValueError:
  negativeNestedNatRejected = true
doAssert negativeNestedNatRejected,
  "reject a host-mutated negative Nat nested in a Vec payload"

let boolVectorValue = scalarBoolVectorExpr(2, @[true, false])
var invalidNestedBoolRejected = false
var invalidNestedBoolValue = boolVectorValue
var invalidNestedBoolPayload = runtimeIndexedFamilyPayload(
  invalidNestedBoolValue)
invalidNestedBoolPayload.b.b.b.b.b.a.field0[0] = 2
invalidNestedBoolValue.testSetRuntimeIndexedFamilyPayload(
  invalidNestedBoolPayload)
try:
  discard scalarCopyExpr(2, invalidNestedBoolValue)
except ValueError:
  invalidNestedBoolRejected = true
doAssert invalidNestedBoolRejected,
  "reject a host-mutated non-canonical Bool nested in a Vec payload"

let optionValue = scalarOptionExpr(0, some(7))
var invalidNestedOptionNatRejected = false
var invalidNestedOptionValue = optionValue
var invalidNestedOptionPayload = runtimeIndexedFamilyPayload(
  invalidNestedOptionValue)
invalidNestedOptionPayload.b.b.b.b.b.b.a.field0 = some(-1)
invalidNestedOptionValue.testSetRuntimeIndexedFamilyPayload(
  invalidNestedOptionPayload)
try:
  discard scalarCopyExpr(0, invalidNestedOptionValue)
except ValueError:
  invalidNestedOptionNatRejected = true
doAssert invalidNestedOptionNatRejected,
  "reject a host-mutated negative Nat nested in an Option payload"

let patternValue = scalarIntoPattern(0, leafValue)
doAssert patternValue.runtimeIndexedFamilyFamilyTag == 1
doAssert patternValue.runtimeIndexedFamilyConstructor == 7
doAssert patternValue.runtimeIndexedFamilyChildExpectedFamily(0) == 0
doAssert scalarCopyPattern(0, patternValue).runtimeIndexedFamilyFamilyTag == 1

let exprValue = scalarIntoExpr(0, patternValue)
doAssert exprValue.runtimeIndexedFamilyFamilyTag == 0
doAssert exprValue.runtimeIndexedFamilyConstructor == 1
doAssert exprValue.runtimeIndexedFamilyChildExpectedFamily(0) == 1
doAssert scalarCopyExpr(0, exprValue).runtimeIndexedFamilyConstructor == 1

patternValue.testSetRuntimeIndexedFamilyFamilyTag(0)
var wrongRootFamilyRejected = false
try:
  discard scalarIntoExpr(0, patternValue)
except ValueError:
  wrongRootFamilyRejected = true
doAssert wrongRootFamilyRejected, "reject a host-mutated root family tag"
patternValue.testSetRuntimeIndexedFamilyFamilyTag(1)

exprValue.testSetRuntimeIndexedFamilyChildExpectedFamily(0, 0)
var wrongChildFamilyRejected = false
try:
  discard scalarIntoPattern(0, exprValue)
except ValueError:
  wrongChildFamilyRejected = true
doAssert wrongChildFamilyRejected,
  "reject a host-mutated child family expectation"
exprValue.testSetRuntimeIndexedFamilyChildExpectedFamily(0, 1)

exprValue.testSetRuntimeIndexedFamilyChildExpectedIndex(0, 1)
var wrongChildIndexRejected = false
try:
  discard scalarIntoPattern(0, exprValue)
except ValueError:
  wrongChildIndexRejected = true
doAssert wrongChildIndexRejected, "reject a host-mutated child index"

exprValue.testSetRuntimeIndexedFamilyChildExpectedIndex(0, 0)
exprValue.testSetRuntimeIndexedFamilyConstructor(3)
var wrongConstructorTagRejected = false
try:
  discard scalarIntoPattern(0, exprValue)
except ValueError:
  wrongConstructorTagRejected = true
doAssert wrongConstructorTagRejected,
  "reject a constructor tag that disagrees with its payload layout"

echo "test_runtime_scalar_boundary_group: cross-family wrappers passed"
