import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc groupCopyExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc groupCopyPattern(n: Nat, p: Pattern[n]): Pattern[n] = p
  requireCompiled()

export groupCopyExpr, groupCopyPattern
