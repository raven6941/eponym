## Narrow typed recursive representation for same-index indexed families.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

type FVec = seq[float64]

eponymBlock:
  import "fixtures/runtime_indexed_nat_recursive.ep"
  runtimeType(Nat, int)
  runtimeType(VectorData, FVec)
  runtimeIndexedNatRecursive(VExpr)
  requireCompiled()

  proc makeVar(n: Nat): VExpr[n] = vVar(n)
  proc makeData(n: Nat, values: VectorData[n]): VExpr[n] =
    vData(n, values)
  proc makeMinus(n: Nat, left, right: VExpr[n]): VExpr[n] =
    vMinus(n, left, right)
  proc nodeCount(n: Nat, expr: VExpr[n]): Nat = vExprElim (lam(i: Nat) => lam(v: VExpr[i]) => Nat) (lam(i: Nat) => suc zero) (lam(i: Nat) => lam(values: VectorData[i]) => suc zero) (lam(i: Nat) => lam(left: VExpr[i]) => lam(leftCount: Nat) => lam(right: VExpr[i]) => lam(rightCount: Nat) => suc(add leftCount rightCount)) n expr

static:
  doAssert declared(eponymCompiledRepr_makeVar)
  doAssert declared(eponymCompiledRepr_makeData)
  doAssert declared(eponymCompiledRepr_makeMinus)
  doAssert declared(eponymCompiledRepr_nodeCount)

let variable = makeVar(3)
doAssert runtimeIndexedNatConstructor(variable) == 0
doAssert runtimeIndexedNatIndex(variable) == 3

let data = makeData(3, @[1.0, 2.0, 3.0])
doAssert runtimeIndexedNatConstructor(data) == 1
doAssert runtimeIndexedNatRecursivePayload(data) == @[1.0, 2.0, 3.0]

let difference = makeMinus(3, variable, data)
doAssert runtimeIndexedNatConstructor(difference) == 2
doAssert runtimeIndexedNatIndex(runtimeIndexedNatRecursiveLeft(difference)) == 3
doAssert runtimeIndexedNatIndex(runtimeIndexedNatRecursiveRight(difference)) == 3
doAssert nodeCount(3, difference) == 3

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat_recursive.ep\"")
let encoded = runtimeIndexedNatRecursiveToValue(difference, globals,
  "VExpr", 3)
let decoded = valueToRuntimeIndexedNatRecursive(encoded, difference, globals,
  "VExpr", 3)
doAssert runtimeIndexedNatConstructor(decoded) == 2
doAssert runtimeIndexedNatConstructor(runtimeIndexedNatRecursiveLeft(decoded)) == 0
doAssert runtimeIndexedNatRecursivePayload(
  runtimeIndexedNatRecursiveRight(decoded)) == @[1.0, 2.0, 3.0]

let indexedPayloadType = callRuntimeValue(eval(globals["VectorData"].tm, @[]),
  @[natToValue(3, globals)])
let malformedPayload = toHostValueWithType(@[9.0], indexedPayloadType)
let malformedData = callRuntimeValue(eval(globals["vData"].tm, @[]), @[
  natToValue(3, globals), malformedPayload])
var rejected = false
try:
  discard valueToRuntimeIndexedNatRecursive(malformedData, data, globals,
    "VExpr", 3)
except ValueError:
  rejected = true
doAssert rejected

rejected = false
try:
  discard makeMinus(4, variable, data)
except ValueError:
  rejected = true
doAssert rejected

rejected = false
try:
  discard makeData(2, @[1.0, 2.0, 3.0])
except ValueError:
  rejected = true
doAssert rejected

let forgedChild = initRuntimeIndexedNatRecursiveVariant[
  "recursive-test"](0, 2, @[], nil, nil)
rejected = false
try:
  discard initRuntimeIndexedNatRecursiveVariant[
    "recursive-test"](2, 3, @[], forgedChild, forgedChild)
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_indexed_nat_recursive: typed recursive path passed"
