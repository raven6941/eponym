## Build a small indexed AST through checked Eponym constructors and direct
## typed Nim adapters. The indexed families intentionally erase their
## dimensions in the host representation, which is called out by runtimeType.

import eponym_mac

type
  MatHost = seq[seq[float]]
  VectorHost = seq[float]
  ExprHost = ref object
    kind: string
    left, right: ExprHost
    mat: MatHost
    values: VectorHost
  CostHost = ref object
    kind: string
    expr: ExprHost

proc hostVariable(): ExprHost = ExprHost(kind: "variable")
proc hostData(values: VectorHost): ExprHost =
  ExprHost(kind: "data", values: values)
proc hostMinus(a, b: ExprHost): ExprHost =
  ExprHost(kind: "minus", left: a, right: b)
proc hostMatVec(a: MatHost, e: ExprHost): ExprHost =
  ExprHost(kind: "matvec", left: e, mat: a)
proc hostLogSum(e: ExprHost): CostHost =
  CostHost(kind: "logsum", expr: e)

eponymBlock:
  import "../lib/nat.ep"
  postulate(Mat, Nat -> Nat -> Univ)
  postulate(VectorData, Nat -> Univ)
  postulate(Expr, Nat -> Univ)
  postulate(Cost, Univ)
  postulate(variable, Pi(n: Nat, Expr[n]))
  postulate(dataExpr, Pi(n: Nat, VectorData[n] -> Expr[n]))
  postulate(minus, Pi(n: Nat, Expr[n] -> Expr[n] -> Expr[n]))
  postulate(matVec, Pi(m: Nat, n: Nat,
    Mat[m, n] -> Expr[n] -> Expr[m]))
  postulate(logSum, Pi(n: Nat, Expr[n] -> Cost))
  runtimeType(Nat, int)
  runtimeType(Mat, MatHost)
  runtimeType(VectorData, VectorHost)
  runtimeType(Expr, ExprHost)
  runtimeType(Cost, CostHost)
  bindPostulate(variable, hostVariable, Expr)
  bindPostulate(dataExpr, hostData, VectorData, Expr)
  bindPostulate(minus, hostMinus, Expr, Expr, Expr)
  bindPostulate(matVec, hostMatVec, Mat, Expr, Expr)
  bindPostulate(logSum, hostLogSum, Expr, Cost)

  proc objective(m, n: Nat, a: Mat[m, n], b: VectorData[m]): Cost =
    logSum[m](minus[m](matVec[m, n](a, variable[n]()), dataExpr[m](b)))

static:
  doAssert declared(eponymCompiledRepr_objective)

let ast = objective(2, 3,
  @[@[1.0, 2.0, 3.0], @[4.0, 5.0, 6.0]], @[1.0, -1.0])
doAssert ast.kind == "logsum"
doAssert ast.expr.kind == "minus"
doAssert ast.expr.left.kind == "matvec"
doAssert ast.expr.left.left.kind == "variable"
doAssert ast.expr.right.kind == "data"
doAssert ast.expr.right.values == @[1.0, -1.0]
echo "test_indexed_host_ast: direct typed AST path passed"
