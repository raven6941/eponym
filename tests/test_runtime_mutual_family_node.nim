## Issue #721: the shared node boundary preserves family tags for recursive
## children and rejects a host-mutated family identity.

import ../src/eponym/eponym_embed

type
  PayloadA = tuple[field0: int]
  PayloadB = tuple[field0: int]
  GroupLayout = RuntimeEither[PayloadA, PayloadB]
  GroupNode = RuntimeIndexedFamily["ExprPattern", GroupLayout, 1]

let exprLeaf = GroupLayout(isA: true, a: (field0: 7))
let patternLeaf = GroupLayout(isA: false, b: (field0: 9))
let pattern = initRuntimeIndexedFamilyGroupNode["ExprPattern", GroupLayout, 1](
  1, 1, 2, patternLeaf, @[], @[], @[])
let expr = initRuntimeIndexedFamilyGroupNode["ExprPattern", GroupLayout, 1](
  0, 0, 3, exprLeaf, @[], @[1], @[2], pattern)

let familyTags = [0, 1]
let fixedIndices = [-1, -1]
let childCounts = [1, 0]
let childFamilyTags = [1, -1]

validateRuntimeIndexedFamilyGroupValueShallow(expr, 0, 3, familyTags,
  fixedIndices, childCounts, childFamilyTags)
validateRuntimeIndexedFamilyGroupValueShallow(pattern, 1, 2, familyTags,
  fixedIndices, childCounts, childFamilyTags)

proc rejectsChildFamily(node: GroupNode): bool =
  try:
    validateRuntimeIndexedFamilyGroupValueShallow(node, 0, 3, familyTags,
      fixedIndices, childCounts, childFamilyTags)
    false
  except ValueError:
    true

pattern.testSetRuntimeIndexedFamilyFamilyTag(0)
doAssert rejectsChildFamily(expr), "reject a mutated child family tag"
pattern.testSetRuntimeIndexedFamilyFamilyTag(1)

expr.testSetRuntimeIndexedFamilyChildExpectedFamily(0, 0)
doAssert rejectsChildFamily(expr), "reject a mutated expected child family"

echo "test_runtime_mutual_family_node: family-tag validation passed"
