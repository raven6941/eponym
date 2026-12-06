import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  postulate(VectorData, Nat -> Univ)
  data(CExpr, Univ):
    proc cConst(): CExpr
  runtimeIndexedNatRecursive(CExpr)

