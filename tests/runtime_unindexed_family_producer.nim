import eponym_mac
import eponym_embed

type Matrix = seq[seq[int]]

eponymBlock:
  import "fixtures/runtime_indexed_cross_family.ep"
  runtimeType(Nat, int)
  runtimeType(Mat, Matrix)
  runtimeVector(Vec)
  runtimeIndexedFamily(VExpr)
  runtimeIndexedFamily(CExpr)
  requireCompiled()

  proc sumValues(n: Nat, expression: VExpr[n]): Nat =
    vExprElim (lam(i: Nat) => lam(v: VExpr[i]) => Nat) (lam(i: Nat) => i) (lam(i: Nat) => lam(values: Vec Nat i) => i) (lam(i: Nat) => lam(left: VExpr[i]) => lam(leftCount: Nat) => lam(right: VExpr[i]) => lam(rightCount: Nat) => add(leftCount, rightCount)) (lam(m: Nat) => lam(n: Nat) => lam(matrix: Mat[m, n]) => lam(child: VExpr[n]) => lam(childCount: Nat) => childCount) n expression

  proc countRows(expression: CExpr): Nat =
    cExprElim (lam(c: CExpr) => Nat) zero (lam(left: CExpr) => lam(leftRows: Nat) => lam(right: CExpr) => lam(rightRows: Nat) => add(leftRows, rightRows)) (lam(n: Nat) => lam(ast: VExpr[n]) => sumValues(n, ast)) expression

  proc makeExpression(n: Nat, values: Vec Nat n,
      matrix: Mat[2, n]): CExpr =
    cAdd(vLogSum[2](vMatVec[2, n](matrix, vMinus[n](vVar[n](), vData[n](values)))), vLogSum[2](vMatVec[2, n](matrix, vMinus[n](vVar[n](), vData[n](values)))))

export countRows, makeExpression
