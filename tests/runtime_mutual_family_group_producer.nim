import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc groupLeaf(): Expr[zero] = eLeaf
  proc groupIntoPattern(n: Nat, e: Expr[n]): Pattern[n] = pExpr n e
  proc groupIntoExpr(n: Nat, p: Pattern[n]): Expr[n] = ePattern n p
  proc groupValueExpr(n: Nat, value: Nat): Expr[n] = eValue n value
  requireCompiled()

export groupLeaf, groupIntoPattern, groupIntoExpr, groupValueExpr
