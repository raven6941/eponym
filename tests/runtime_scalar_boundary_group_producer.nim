import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_scalar_boundary_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc scalarLeaf(): Expr[zero] = eLeaf
  proc scalarIntoPattern(n: Nat, e: Expr[n]): Pattern[n] = pExpr n e
  proc scalarIntoExpr(n: Nat, p: Pattern[n]): Expr[n] = ePattern n p
  proc scalarValueExpr(n: Nat, value: Nat): Expr[n] = eValue n value
  proc scalarFlag(n: Nat, enabled: Bool): Expr[n] = eFlag n enabled
  requireCompiled()

export scalarLeaf, scalarIntoPattern, scalarIntoExpr, scalarValueExpr, scalarFlag
