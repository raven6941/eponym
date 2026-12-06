import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  postulate(VectorData, Nat -> Univ)
  postulate(Mat, Nat -> Nat -> Univ)
  data(VExpr, Nat -> Univ):
    proc vVar(n: Nat): VExpr[n]
    proc vData(n: Nat, values: VectorData[n]): VExpr[n]
    proc vMinus(n: Nat, left: VExpr[n], right: VExpr[n]): VExpr[n]
    proc vMatVec(m: Nat, n: Nat, matrix: Mat[m, n],
      expr: VExpr[n]): VExpr[m]
  runtimeIndexedNatRecursive(VExpr)

