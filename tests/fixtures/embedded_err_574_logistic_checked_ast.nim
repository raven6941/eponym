## Positive #574 regression for the bounded checked CExpr wrapper.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init

type FMat = seq[seq[float64]]
type FVec = seq[float64]

eponymBlock:
  import "runtime_cexpr_logsum.ep"
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeType(Mat, FMat)
  runtimeType(VectorData, FVec)
  runtimeVector(Vec)
  runtimeIndexedNatRecursive(VExpr)
  runtimeCExprLogSum(CExpr, VExpr)
  requireCompiled()

  proc lrTerm(m: Nat, n: Nat, a: Mat[m, n], b: VectorData[m]): CExpr =
    vLogSum[m](vMinus[m](vMatVec[m, n](a, vVar[n]()), vData[m](b)))
  proc executeChecked(m: Nat, n: Nat, a: Mat[m, n],
      b: VectorData[m]): CExpr = lrTerm(m, n, a, b)

static:
  doAssert declared(eponymCompiledRepr_lrTerm)
  doAssert declared(eponymCompiledRepr_executeChecked)

let matrix: FMat = @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]
let labels: FVec = @[1.0, 0.0]
let checked = executeChecked(2, 3, matrix, labels)
doAssert runtimeCExprLogSumIndex(checked) == 2
let ast = runtimeCExprLogSumExpression(checked)
doAssert runtimeIndexedNatConstructor(ast) == 2
doAssert runtimeIndexedNatIndex(ast) == 2

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"runtime_cexpr_logsum.ep\"")
let encoded = runtimeCExprLogSumToValue(checked, globals, "CExpr", "vLogSum",
  "VExpr")
const familyKey = normalizedPath(parentDir(currentSourcePath()) /
  "runtime_cexpr_logsum.ep") & "#VExpr"
var rejected = false
try:
  discard initRuntimeCExprLogSum[familyKey](3, ast)
except ValueError:
  rejected = true
doAssert rejected
let decoded = valueToRuntimeCExprLogSum[familyKey](encoded, globals, "CExpr",
  "vLogSum", "VExpr")
doAssert runtimeCExprLogSumIndex(decoded) == 2
doAssert runtimeIndexedNatConstructor(runtimeCExprLogSumExpression(decoded)) == 2

let wrongChild = callRuntimeValue(eval(globals["vVar"].tm, @[]),
  @[natToValue(3, globals)])
let wrongIndexValue = callRuntimeValue(eval(globals["vLogSum"].tm, @[]), @[
  natToValue(2, globals), wrongChild])
rejected = false
try:
  discard valueToRuntimeCExprLogSum[familyKey](wrongIndexValue, globals,
    "CExpr", "vLogSum", "VExpr")
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_cexpr_logsum: direct wrapper path passed"
