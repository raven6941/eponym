## Positive #574 regression for the bounded checked CExpr wrapper.
import std/[math, os, tables]
import eponym_mac
import eponym_embed
import eponym_init

type FMat = seq[seq[float64]]
type FVec = seq[float64]

# These are explicit trusted runtime kernels. The checked methods decide
# which kernels to call while traversing the typed AST.
proc hostDataToEvalVector(values: FVec): FVec = values
proc hostSubtractEvalVectors(left, right: FVec): FVec =
  if left.len != right.len:
    raise newException(ValueError, "checked residual vector length mismatch")
  result = newSeq[float64](left.len)
  for i in 0 ..< left.len: result[i] = left[i] - right[i]
proc hostEvalMatVec(matrix: FMat, vector: FVec): FVec =
  if matrix.len == 0:
    raise newException(ValueError, "checked matrix must have at least one row")
  result = newSeq[float64](matrix.len)
  for i, row in matrix:
    if row.len != vector.len:
      raise newException(ValueError, "checked matrix/vector shape mismatch")
    for j, x in row: result[i] += x * vector[j]
proc hostSoftplusSum(values: FVec): float64 =
  for z in values:
    result += (if z > 0: z + ln(1.0 + exp(-z)) else: ln(1.0 + exp(z)))

eponymBlock:
  import "runtime_cexpr_logsum.ep"
  postulate(EvalVector, Univ)
  postulate(dataToEvalVector, Pi(n: Nat, VectorData[n] -> EvalVector))
  postulate(subEvalVectors, EvalVector -> EvalVector -> EvalVector)
  postulate(evalMatVec, Pi(m: Nat, n: Nat,
    Mat[m, n] -> EvalVector -> EvalVector))
  postulate(softplusSum, EvalVector -> Float)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeType(Mat, FMat)
  runtimeType(VectorData, FVec)
  runtimeType(EvalVector, FVec)
  runtimeVector(Vec)
  runtimeIndexedNatRecursive(VExpr)
  runtimeCExprLogSum(CExpr, VExpr)
  bindPostulate(dataToEvalVector, hostDataToEvalVector,
    VectorData, EvalVector)
  bindPostulate(subEvalVectors, hostSubtractEvalVectors,
    EvalVector, EvalVector, EvalVector)
  bindPostulate(evalMatVec, hostEvalMatVec,
    Mat, EvalVector, EvalVector)
  bindPostulate(softplusSum, hostSoftplusSum, EvalVector, Float)
  requireCompiled()

  proc lrTerm(m: Nat, n: Nat, a: Mat[m, n], b: VectorData[m]): CExpr =
    vLogSum[m](vMinus[m](vMatVec[m, n](a, vVar[n]()), vData[m](b)))
  proc executeChecked(m: Nat, n: Nat, a: Mat[m, n],
      b: VectorData[m]): CExpr = lrTerm(m, n, a, b)
  proc evalResidual(n: Nat, variable: EvalVector,
      expression: VExpr[n]): EvalVector = vExprElim (lam(i: Nat) => lam(e: VExpr[i]) => EvalVector) (lam(i: Nat) => variable) (lam(i: Nat) => lam(values: VectorData[i]) => dataToEvalVector(i, values)) (lam(i: Nat) => lam(left: VExpr[i]) => lam(leftValue: EvalVector) => lam(right: VExpr[i]) => lam(rightValue: EvalVector) => subEvalVectors(leftValue, rightValue)) (lam(m: Nat) => lam(n: Nat) => lam(matrix: Mat[m, n]) => lam(child: VExpr[n]) => lam(childValue: EvalVector) => evalMatVec(m, n, matrix, childValue)) n expression
  proc checkedLogisticLoss(variable: EvalVector,
      expression: CExpr): Float = cExprElim (lam(c: CExpr) => Float) (lam(rows: Nat) => lam(ast: VExpr[rows]) => softplusSum(evalResidual(rows, variable, ast))) expression

static:
  doAssert declared(eponymCompiledRepr_lrTerm)
  doAssert declared(eponymCompiledRepr_executeChecked)
  doAssert declared(eponymCompiledRepr_evalResidual)
  doAssert declared(eponymCompiledRepr_checkedLogisticLoss)

let matrix: FMat = @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]
let labels: FVec = @[1.0, 0.0]
let checked = executeChecked(2, 3, matrix, labels)
doAssert runtimeCExprLogSumIndex(checked) == 2
let weights = @[0.25, -0.5, 1.0]
let checkedLoss = checkedLogisticLoss(weights, checked)
var hostLoss = 0.0
for i, row in matrix:
  var z = -labels[i]
  for j, x in row: z += x * weights[j]
  hostLoss += (if z > 0: z + ln(1.0 + exp(-z)) else: ln(1.0 + exp(z)))
doAssert abs(checkedLoss - hostLoss) < 1e-12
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

echo "test_runtime_cexpr_logsum: checked logistic AST evaluation passed"
