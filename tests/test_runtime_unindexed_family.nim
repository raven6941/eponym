import runtime_unindexed_family_producer
import runtime_unindexed_family_codec
import eponym_embed

let expression = makeExpression(3, @[1, 2, 3], @[@[1, 0, 0], @[0, 1, 0]])
doAssert countRows(expression) == 12
doAssert runtimeIndexedFamilyIndex(expression) == 0
when defined(eponymRuntimeBridgeTests):
  let roundTripped = roundTrip(expression)
  doAssert runtimeIndexedFamilyIndex(roundTripped) == 0
  doAssert countRows(roundTripped) == 12

echo "test_runtime_unindexed_family: unindexed CExpr construction passed"
