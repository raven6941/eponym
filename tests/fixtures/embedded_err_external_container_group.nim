import eponym_mac

eponymBlock:
  import "runtime_external_container_group.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e

discard passExpr
