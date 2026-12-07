## Tests for the checked logistic regression program (issue #555).
import std/math
import ../examples/embedded/logistic_lbfgs as logistic
import ../src/eponym/eponym_embed

proc sameVExpr[key: static[string]](a, b:
    RuntimeIndexedNatRecursiveVariant[key]): bool =
  let constructor = runtimeIndexedNatConstructor(a)
  if constructor != runtimeIndexedNatConstructor(b) or
      runtimeIndexedNatIndex(a) != runtimeIndexedNatIndex(b):
    return false
  case constructor
  of 0:
    true
  of 1:
    runtimeIndexedNatRecursivePayload(a) ==
      runtimeIndexedNatRecursivePayload(b)
  of 2:
    sameVExpr(runtimeIndexedNatRecursiveLeft(a),
      runtimeIndexedNatRecursiveLeft(b)) and
      sameVExpr(runtimeIndexedNatRecursiveRight(a),
        runtimeIndexedNatRecursiveRight(b))
  of 3:
    runtimeIndexedNatRecursiveInputIndex(a) ==
      runtimeIndexedNatRecursiveInputIndex(b) and
      runtimeIndexedNatRecursiveMatrix(a) ==
        runtimeIndexedNatRecursiveMatrix(b) and
      sameVExpr(runtimeIndexedNatRecursiveLeft(a),
        runtimeIndexedNatRecursiveLeft(b))
  else:
    false

static:
  # Positive control for the negative below: the same call with a
  # 2-vector DOES compile, so the failure is the size, not the shape.
  doAssert compiles(
    logistic.lbfgs([0.0, 0.0],
      proc(x: array[2, float]): float =
        logistic.hostLogisticLoss(logistic.smallA, logistic.smallB, @[x[0], x[1]]),
      proc(x: array[2, float]): array[2, float] =
        let g = logistic.hostLogisticGrad(logistic.smallA, logistic.smallB, @[x[0], x[1]])
        [g[0], g[1]]))
  # A wrong-size call does not compile: the initial point is a 3-vector
  # while the closures are over array[2, float]. The Nim-side size check
  # is the array instantiation; the Eponym-side dimension check lives
  # inside the block (cf. the 18a/18b negatives), and the boundary
  # wrappers take seqs and check lengths at runtime (checkShapes).
  doAssert not compiles(
    logistic.lbfgs([0.0, 0.0, 0.0],
      proc(x: array[2, float]): float =
        logistic.hostLogisticLoss(logistic.smallA, logistic.smallB, @[x[0], x[1]]),
      proc(x: array[2, float]): array[2, float] =
        let g = logistic.hostLogisticGrad(logistic.smallA, logistic.smallB, @[x[0], x[1]])
        [g[0], g[1]]))

when isMainModule:
  # The runtime path constructs the checked logistic AST. It does not evaluate
  # that AST or remove trust in the host loss and gradient implementations.
  let checkedTerm = logistic.lrTerm(4, 2, logistic.smallA, logistic.smallB)
  let checkedProblem = logistic.lrProb(4, 2, logistic.smallA, logistic.smallB)
  doAssert logistic.minimize(checkedTerm) == checkedTerm
  doAssert runtimeCExprLogSumIndex(checkedTerm) == 4
  doAssert runtimeCExprLogSumIndex(checkedProblem) == 4
  doAssert sameVExpr(runtimeCExprLogSumExpression(checkedTerm),
    runtimeCExprLogSumExpression(checkedProblem))
  let combined = logistic.combineLosses(checkedTerm, checkedTerm)
  doAssert abs(logistic.checkedLogisticLoss(@[0.25, -0.75], combined) -
    2.0 * logistic.checkedLogisticLoss(@[0.25, -0.75], checkedTerm)) < 1e-12
  let shifted = logistic.combineLosses(checkedTerm,
    logistic.constantLoss(1.25))
  doAssert abs(logistic.checkedLogisticLoss(@[0.25, -0.75], shifted) -
    (logistic.checkedLogisticLoss(@[0.25, -0.75], checkedTerm) + 1.25)) <
      1e-12

  # The weights are real Vecs: the identity map runs through the checked
  # `vecElim` definition, and the entry check rejects a wrong length.
  let mapped = logistic.mapWeights(2, @[0.25, -0.75])
  doAssert mapped == @[0.25, -0.75]
  doAssert logistic.checkedSubtractVectors(3, @[1.0, 2.0, 3.0],
    @[0.5, 2.5, 1.0]) == @[0.5, -0.5, 2.0]
  doAssert logistic.checkedSubtractVectors(0, @[], @[]) == @[]
  var malformedDataRejected = false
  try:
    discard logistic.lrTerm(4, 2, logistic.smallA, @[0.1, 0.2, 0.3])
  except ValueError:
    malformedDataRejected = true
  doAssert malformedDataRejected
  var leftLengthRaised = false
  try:
    discard logistic.checkedSubtractVectors(3, @[1.0, 2.0],
      @[0.5, 2.5, 1.0])
  except ValueError:
    leftLengthRaised = true
  doAssert leftLengthRaised
  var rightLengthRaised = false
  try:
    discard logistic.checkedSubtractVectors(3, @[1.0, 2.0, 3.0],
      @[0.5, 2.5])
  except ValueError:
    rightLengthRaised = true
  doAssert rightLengthRaised
  var raised = false
  try:
    discard logistic.mapWeights(3, @[0.25, -0.75])
  except ValueError:
    raised = true
  doAssert raised
  let checked = logistic.runCheckedSmall()
  let checkedAst = logistic.runCheckedAstSmall()
  let plain = logistic.runPlainSmall()
  let arr = logistic.runArraySmall()
  # Both paths converge to the analytic optimum w* = (0.5, 0.5).
  for r in [checked, checkedAst, plain]:
    doAssert r.gradNorm < 1e-8
    doAssert abs(r.weights[0] - 0.5) < 1e-6
    doAssert abs(r.weights[1] - 0.5) < 1e-6
  doAssert abs(checked.loss - plain.loss) < 1e-9
  doAssert abs(checkedAst.loss - checked.loss) < 1e-9
  # The sized-array LBFGS agrees with the seq[float] path.
  doAssert abs(arr.weights[0] - checked.weights[0]) < 1e-9
  doAssert abs(arr.weights[1] - checked.weights[1]) < 1e-9
  doAssert abs(arr.loss - checked.loss) < 1e-9
  echo "test_logistic_lbfgs: small checked/plain/array agree at w* = (0.5, 0.5)"
