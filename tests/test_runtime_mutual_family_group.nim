## Issue #721: separate producer and consumer blocks derive one compatible
## runtime node type and validate cross-family children at typed boundaries.

import runtime_mutual_family_group_producer
import runtime_mutual_family_group_consumer
import ../src/eponym/eponym_embed

let leafValue = groupLeaf()
doAssert leafValue.runtimeIndexedFamilyFamilyTag == 0
doAssert leafValue.runtimeIndexedFamilyConstructor == 0

let value = groupValueExpr(0, 42)
doAssert value.runtimeIndexedFamilyFamilyTag == 0
doAssert value.runtimeIndexedFamilyConstructor == 2
doAssert groupCopyExpr(0, value).runtimeIndexedFamilyConstructor == 2

let patternValue = groupIntoPattern(0, leafValue)
doAssert patternValue.runtimeIndexedFamilyFamilyTag == 1
doAssert patternValue.runtimeIndexedFamilyConstructor == 3
doAssert patternValue.runtimeIndexedFamilyChildExpectedFamily(0) == 0
doAssert groupCopyPattern(0, patternValue).runtimeIndexedFamilyFamilyTag == 1

let exprValue = groupIntoExpr(0, patternValue)
doAssert exprValue.runtimeIndexedFamilyFamilyTag == 0
doAssert exprValue.runtimeIndexedFamilyConstructor == 1
doAssert exprValue.runtimeIndexedFamilyChildExpectedFamily(0) == 1
doAssert groupCopyExpr(0, exprValue).runtimeIndexedFamilyConstructor == 1
doAssert groupExprCount(0, leafValue) == 0
doAssert groupPatternCount(0, patternValue) == 1
doAssert groupExprCount(0, exprValue) == 2
doAssert groupExprCount(0, value) == 1

patternValue.testSetRuntimeIndexedFamilyFamilyTag(0)
var wrongRootFamilyRejected = false
try:
  discard groupIntoExpr(0, patternValue)
except ValueError:
  wrongRootFamilyRejected = true
doAssert wrongRootFamilyRejected, "reject a host-mutated root family tag"
patternValue.testSetRuntimeIndexedFamilyFamilyTag(1)

exprValue.testSetRuntimeIndexedFamilyChildExpectedFamily(0, 0)
var wrongChildFamilyRejected = false
try:
  discard groupIntoPattern(0, exprValue)
except ValueError:
  wrongChildFamilyRejected = true
doAssert wrongChildFamilyRejected,
  "reject a host-mutated child family expectation"
exprValue.testSetRuntimeIndexedFamilyChildExpectedFamily(0, 1)

exprValue.testSetRuntimeIndexedFamilyChildExpectedIndex(0, 1)
var wrongChildIndexRejected = false
try:
  discard groupIntoPattern(0, exprValue)
except ValueError:
  wrongChildIndexRejected = true
doAssert wrongChildIndexRejected, "reject a host-mutated child index"

exprValue.testSetRuntimeIndexedFamilyChildExpectedIndex(0, 0)
exprValue.testSetRuntimeIndexedFamilyConstructor(3)
var wrongConstructorTagRejected = false
try:
  discard groupIntoPattern(0, exprValue)
except ValueError:
  wrongConstructorTagRejected = true
doAssert wrongConstructorTagRejected,
  "reject a constructor tag that disagrees with its payload layout"

echo "test_runtime_mutual_family_group: cross-family wrappers passed"
