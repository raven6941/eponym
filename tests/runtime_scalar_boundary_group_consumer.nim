import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_scalar_boundary_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc scalarCopyExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc scalarCopyPattern(n: Nat, p: Pattern[n]): Pattern[n] = p
  requireCompiled()

export scalarCopyExpr, scalarCopyPattern
