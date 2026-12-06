import eponym_mac

type FVec = seq[float64]

eponymBlock:
  import "../../lib/nat.ep"
  postulate(VectorData, Nat -> Univ)
  data(VExpr, Nat -> Univ):
    proc vVar(n: Nat): VExpr[n]
    proc vData(n: Nat, values: VectorData[n]): VExpr[n]
    proc vMinus(n: Nat, left, right: VExpr[n]): VExpr[n]
  data(CExpr, Univ):
    proc vLogSum(n: Nat, expr: VExpr[n]): CExpr
    proc cConst(): CExpr
  runtimeType(VectorData, FVec)
  runtimeIndexedNatRecursive(VExpr)
  runtimeCExprLogSum(CExpr, VExpr)
