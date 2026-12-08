import eponym_mac
import eponym_embed
import std/options

eponymBlock:
  import "fixtures/runtime_scalar_boundary_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc scalarCopyExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc scalarCopyPattern(n: Nat, p: Pattern[n]): Pattern[n] = p
  requireCompiled()

export scalarCopyExpr, scalarCopyPattern
