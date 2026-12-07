## Positive #574 regression for the bounded checked CExpr wrapper.
import std/[math, os, tables]
import eponym_mac
import eponym_embed
import eponym_init

type FMat = seq[seq[float64]]
type FVec = seq[float64]
type EvalEnvironment = FVec

# These are explicit trusted runtime kernels. The checked methods decide
# which kernels to call while traversing the typed AST.
proc hostDataToVector(values: FVec): FVec = values
proc hostSubtractScalars(left, right: float64): float64 = left - right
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
proc hostAdd(left, right: float64): float64 = left + right
proc hostMultiply(left, right: float64): float64 = left * right
# The checked Vec result boundary enforces the requested length.
proc hostLookupVar(environment: EvalEnvironment): FVec = environment

eponymBlock:
  import "runtime_cexpr_logsum.ep"
  postulate(EvalEnv, Univ)
  postulate(floatSub, Float -> Float -> Float)
  postulate(dataToVector, Pi(n: Nat, VectorData[n] -> Vec[Float, n]))
  postulate(evalMatVec, Pi(m: Nat, n: Nat,
    Mat[m, n] -> Vec[Float, n] -> Vec[Float, m]))
  postulate(lookupVar, Pi(n: Nat, EvalEnv -> Vec[Float, n]))
  postulate(softplusSum, Pi(n: Nat, Vec[Float, n] -> Float))
  postulate(addFloat, Float -> Float -> Float)
  postulate(multiplyFloat, Float -> Float -> Float)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeType(Mat, FMat)
  runtimeType(VectorData, FVec)
  runtimeType(EvalEnv, EvalEnvironment)
  runtimeVector(Vec)
  runtimeIndexedNatRecursive(VExpr)
  runtimeCExpr(CExpr, VExpr)
  # These map each runtime value argument and result; Vec's Float element
  # type is read from the checked postulate signature.
  bindPostulate(floatSub, hostSubtractScalars, Float, Float, Float)
  bindPostulate(dataToVector, hostDataToVector, VectorData, Vec)
  bindPostulate(evalMatVec, hostEvalMatVec, Mat, Vec, Vec)
  bindPostulate(lookupVar, hostLookupVar, EvalEnv, Vec)
  bindPostulate(softplusSum, hostSoftplusSum, Vec, Float)
  bindPostulate(addFloat, hostAdd, Float, Float, Float)
  bindPostulate(multiplyFloat, hostMultiply, Float, Float, Float)
  proc subVectors(n: Nat, left, right: Vec[Float, n]): Vec[Float, n] =
    vzipWith[Float, Float, Float, n](lam(x: Float) => lam(y: Float) =>
      floatSub(x, y), left, right)
  requireCompiled()

  proc lrTerm(m: Nat, n: Nat, a: Mat[m, n], b: VectorData[m]): CExpr =
    vLogSum[m](vMinus[m](vMatVec[m, n](a, vVar[n]()), vData[m](b)))
  proc constantExpression(value: Float): CExpr = cConst(value)
  proc combineExpressions(left, right: CExpr): CExpr = cAdd(left, right)
  proc scaleExpression(factor: Float, expression: CExpr): CExpr =
    cScale(factor, expression)
  proc executeChecked(m: Nat, n: Nat, a: Mat[m, n],
      b: VectorData[m]): CExpr = lrTerm(m, n, a, b)
  proc evalResidual(n: Nat, environment: EvalEnv,
      expression: VExpr[n]): Vec[Float, n] = vExprElim (lam(i: Nat) => lam(e: VExpr[i]) => Vec Float[i]) (lam(i: Nat) => lookupVar(i, environment)) (lam(i: Nat) => lam(values: VectorData[i]) => dataToVector(i, values)) (lam(i: Nat) => lam(left: VExpr[i]) => lam(leftValue: Vec Float[i]) => lam(right: VExpr[i]) => lam(rightValue: Vec Float[i]) => subVectors(i, leftValue, rightValue)) (lam(m: Nat) => lam(n: Nat) => lam(matrix: Mat[m, n]) => lam(child: VExpr[n]) => lam(childValue: Vec Float[n]) => evalMatVec(m, n, matrix, childValue)) n expression
  proc checkedLogisticLoss(environment: EvalEnv,
      expression: CExpr): Float = cExprElim (lam(c: CExpr) => Float) (lam(left: CExpr) => lam(leftValue: Float) => lam(right: CExpr) => lam(rightValue: Float) => addFloat(leftValue, rightValue)) (lam(rows: Nat) => lam(ast: VExpr[rows]) => softplusSum(rows, evalResidual(rows, environment, ast))) (lam(value: Float) => value) (lam(factor: Float) => lam(child: CExpr) => lam(childValue: Float) => multiplyFloat(factor, childValue)) expression

static:
  doAssert declared(eponymCompiledRepr_lrTerm)
  doAssert declared(eponymCompiledRepr_executeChecked)
  doAssert declared(eponymCompiledRepr_constantExpression)
  doAssert declared(eponymCompiledRepr_scaleExpression)
  doAssert declared(eponymCompiledRepr_evalResidual)
  doAssert declared(eponymCompiledRepr_checkedLogisticLoss)
  doAssert declared(eponymCompiledRepr_subVectors)

let matrix: FMat = @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]]
let labels: FVec = @[1.0, 0.0]
let checked = executeChecked(2, 3, matrix, labels)
doAssert runtimeCExprLogSumIndex(checked) == 2
let weights: EvalEnvironment = @[0.25, -0.5, 1.0]
let checkedLoss = checkedLogisticLoss(weights, checked)
var hostLoss = 0.0
for i, row in matrix:
  var z = -labels[i]
  for j, x in row: z += x * weights[j]
  hostLoss += (if z > 0: z + ln(1.0 + exp(-z)) else: ln(1.0 + exp(z)))
doAssert abs(checkedLoss - hostLoss) < 1e-12
let constant = constantExpression(2.5)
doAssert checkedLogisticLoss(weights, constant) == 2.5
let scaledConstant = scaleExpression(2.0, constant)
doAssert checkedLogisticLoss(weights, scaledConstant) == 5.0
let scaledChecked = scaleExpression(2.0, combineExpressions(checked, constant))
doAssert abs(checkedLogisticLoss(weights, scaledChecked) -
  (2.0 * checkedLoss + 5.0)) < 1e-12
let combined = combineExpressions(checked, checked)
doAssert abs(checkedLogisticLoss(weights, combined) - 2.0 * checkedLoss) < 1e-12
let shifted = combineExpressions(checked, constant)
doAssert abs(checkedLogisticLoss(weights, shifted) - (checkedLoss + 2.5)) < 1e-12
doAssert subVectors(3, @[1.0, 2.0, 3.0], @[0.5, 2.5, 1.0]) ==
  @[0.5, -0.5, 2.0]
doAssert subVectors(0, @[], @[]) == @[]
var rejectedLeftZipLength = false
try:
  discard subVectors(3, @[1.0, 2.0], @[0.5, 2.5, 1.0])
except ValueError:
  rejectedLeftZipLength = true
doAssert rejectedLeftZipLength
var rejectedRightZipLength = false
try:
  discard subVectors(3, @[1.0, 2.0, 3.0], @[0.5, 2.5])
except ValueError:
  rejectedRightZipLength = true
doAssert rejectedRightZipLength
var rejectedWrongEnvironmentLength = false
try:
  discard checkedLogisticLoss(@[0.25, -0.5], checked)
except ValueError:
  rejectedWrongEnvironmentLength = true
doAssert rejectedWrongEnvironmentLength
let ast = runtimeCExprLogSumExpression(checked)
doAssert runtimeIndexedNatConstructor(ast) == 2
doAssert runtimeIndexedNatIndex(ast) == 2
validateRuntimeIndexedNatValueShallow(ast, 2)
var shallowIndexRejected = false
try:
  validateRuntimeIndexedNatValueShallow(ast, 3)
except ValueError:
  shallowIndexRejected = true
doAssert shallowIndexRejected

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"runtime_cexpr_logsum.ep\"")
let encoded = runtimeCExprToValue(checked, globals, "CExpr", "vLogSum",
  "cAdd", "VExpr", "cConst", "cScale")
let combinedEncoded = runtimeCExprToValue(combined, globals, "CExpr",
  "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
let constantEncoded = runtimeCExprToValue(constant, globals, "CExpr",
  "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
let scaledEncoded = runtimeCExprToValue(scaledChecked, globals, "CExpr",
  "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
const familyKey = normalizedPath(parentDir(currentSourcePath()) /
  "runtime_cexpr_logsum.ep") & "#VExpr"
var rejectedNilAddChild = false
try:
  discard initRuntimeCExprAdd[familyKey](nil, checked)
except ValueError:
  rejectedNilAddChild = true
doAssert rejectedNilAddChild
var rejectedNilRoot = false
try:
  discard runtimeCExprTag(default(RuntimeCExpr[familyKey]))
except ValueError:
  rejectedNilRoot = true
doAssert rejectedNilRoot
var rejected = false
try:
  discard initRuntimeCExprLogSum[familyKey](3, ast)
except ValueError:
  rejected = true
doAssert rejected
let decoded = valueToRuntimeCExpr[familyKey](encoded, globals, "CExpr",
  "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
doAssert runtimeCExprLogSumIndex(decoded) == 2
doAssert runtimeIndexedNatConstructor(runtimeCExprLogSumExpression(decoded)) == 2
let combinedDecoded = valueToRuntimeCExpr[familyKey](combinedEncoded, globals,
  "CExpr", "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
doAssert abs(checkedLogisticLoss(weights, combinedDecoded) - 2.0 * checkedLoss) < 1e-12
let constantDecoded = valueToRuntimeCExpr[familyKey](constantEncoded, globals,
  "CExpr", "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
doAssert checkedLogisticLoss(weights, constantDecoded) == 2.5
let scaledDecoded = valueToRuntimeCExpr[familyKey](scaledEncoded, globals,
  "CExpr", "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
doAssert abs(checkedLogisticLoss(weights, scaledDecoded) -
  (2.0 * checkedLoss + 5.0)) < 1e-12
var rejectedNilScaleChild = false
try:
  discard initRuntimeCExprScale[familyKey](2.0, nil)
except ValueError:
  rejectedNilScaleChild = true
doAssert rejectedNilScaleChild

let wrongChild = callRuntimeValue(eval(globals["vVar"].tm, @[]),
  @[natToValue(3, globals)])
let wrongIndexValue = callRuntimeValue(eval(globals["vLogSum"].tm, @[]), @[
  natToValue(2, globals), wrongChild])
rejected = false
try:
  discard valueToRuntimeCExpr[familyKey](wrongIndexValue, globals,
    "CExpr", "vLogSum", "cAdd", "VExpr", "cConst", "cScale")
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_cexpr_logsum: checked logistic AST evaluation passed"
