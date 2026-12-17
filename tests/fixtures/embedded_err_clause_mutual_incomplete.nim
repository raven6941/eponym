import eponym_mac

eponymBlock:
  import "runtime_mutual_ho_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(exprSize, Pi({n: Nat}, Expr[n] -> Nat)):
      clause([eLeaf], suc(zero))
      clause([eFun(m, k)], suc(zero))
      clause([eDep(k)], suc(zero))

discard exprSize(0, eLeaf)
