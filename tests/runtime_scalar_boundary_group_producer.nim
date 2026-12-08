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
  proc scalarLeaf(): Expr[zero] = eLeaf
  proc scalarIntoPattern(n: Nat, e: Expr[n]): Pattern[n] = pExpr n e
  proc scalarIntoExpr(n: Nat, p: Pattern[n]): Expr[n] = ePattern n p
  proc scalarValueExpr(n: Nat, value: Nat): Expr[n] = eValue n value
  proc scalarFlag(n: Nat, enabled: Bool): Expr[n] = eFlag n enabled
  proc scalarVectorExpr(n: Nat, values: Vec Nat n): Expr[n] =
    eVector n values
  proc scalarBoolVectorExpr(n: Nat, values: Vec Bool n): Expr[n] =
    eFlagVector n values
  proc scalarOptionExpr(n: Nat, value: Option Nat): Expr[n] =
    eOption n value
  requireCompiled()

export scalarLeaf, scalarIntoPattern, scalarIntoExpr, scalarValueExpr,
  scalarFlag, scalarVectorExpr, scalarBoolVectorExpr, scalarOptionExpr
