## Typed Mat-vector constructor with checked two-dimensional host shape.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

type FVec = seq[float64]
type FMat = seq[seq[float64]]

eponymBlock:
  import "fixtures/runtime_indexed_nat_matvec.ep"
  runtimeType(Nat, int)
  runtimeType(VectorData, FVec)
  runtimeType(Mat, FMat)
  runtimeIndexedNatRecursive(VExpr)
  requireCompiled()

  proc makeVar(n: Nat): VExpr[n] = vVar(n)
  proc makeMatVec(m: Nat, n: Nat, matrix: Mat[m, n],
      expr: VExpr[n]): VExpr[m] = vMatVec(m, n, matrix, expr)
  proc nodeCount(n: Nat, expr: VExpr[n]): Nat = vExprElim (lam(i: Nat) => lam(v: VExpr[i]) => Nat) (lam(i: Nat) => suc zero) (lam(i: Nat) => lam(values: VectorData[i]) => suc zero) (lam(i: Nat) => lam(left: VExpr[i]) => lam(leftCount: Nat) => lam(right: VExpr[i]) => lam(rightCount: Nat) => suc(add leftCount rightCount)) (lam(m: Nat) => lam(n: Nat) => lam(matrix: Mat[m, n]) => lam(expr: VExpr[n]) => lam(ih: Nat) => suc ih) n expr

static:
  doAssert declared(eponymCompiledRepr_makeMatVec)
  doAssert declared(eponymCompiledRepr_nodeCount)

let child = makeVar(3)
let matrix: FMat = @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]
let resultExpr = makeMatVec(2, 3, matrix, child)
doAssert nodeCount(2, resultExpr) == 2
doAssert runtimeIndexedNatConstructor(resultExpr) == 3
doAssert runtimeIndexedNatIndex(resultExpr) == 2
doAssert runtimeIndexedNatRecursiveInputIndex(resultExpr) == 3
doAssert runtimeIndexedNatRecursiveMatrix(resultExpr) == matrix
doAssert runtimeIndexedNatIndex(runtimeIndexedNatRecursiveLeft(resultExpr)) == 3

var rejected = false
try:
  discard nodeCount(3, resultExpr)
except ValueError:
  rejected = true
doAssert rejected

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat_matvec.ep\"")
let encoded = runtimeIndexedNatRecursiveToValue(resultExpr, globals,
  "VExpr", 2)
let decoded = valueToRuntimeIndexedNatRecursive(encoded, resultExpr, globals,
  "VExpr", 2)
doAssert runtimeIndexedNatConstructor(decoded) == 3
doAssert runtimeIndexedNatRecursiveInputIndex(decoded) == 3
doAssert runtimeIndexedNatRecursiveMatrix(decoded) == matrix

rejected = false
try:
  discard makeMatVec(2, 3, @[@[1.0, 2.0], @[3.0, 4.0]], child)
except ValueError:
  rejected = true
doAssert rejected

rejected = false
try:
  discard makeMatVec(2, 3, matrix, makeVar(2))
except ValueError:
  rejected = true
doAssert rejected

# A forged host value can carry the right Mat type witness but malformed shape.
let forgedMatType = callRuntimeValue(eval(globals["Mat"].tm, @[]), @[
  natToValue(2, globals), natToValue(3, globals)])
let forgedMatrix = toHostValueWithType(@[@[1.0, 2.0]], forgedMatType)
let forgedValue = callRuntimeValue(eval(globals["vMatVec"].tm, @[]), @[
  natToValue(2, globals), natToValue(3, globals), forgedMatrix,
  runtimeIndexedNatRecursiveToValue(child, globals, "VExpr", 3)])
rejected = false
try:
  discard valueToRuntimeIndexedNatRecursive(forgedValue, resultExpr, globals,
    "VExpr", 2)
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_indexed_nat_matvec: typed matrix path passed"
