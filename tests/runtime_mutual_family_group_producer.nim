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
  proc groupExprCount(n: Nat, e: Expr[n]): Nat = exprElim (lam(i: Nat) => lam(e: Expr[i]) => Nat) (lam(i: Nat) => lam(p: Pattern[i]) => Nat) zero (lam(i: Nat) => lam(p: Pattern[i]) => lam(ih: Nat) => suc ih) (lam(i: Nat) => lam(value: Nat) => suc zero) (lam(i: Nat) => lam(e: Expr[i]) => lam(ih: Nat) => suc ih) n e
  proc groupPatternCount(n: Nat, p: Pattern[n]): Nat = patternElim (lam(i: Nat) => lam(e: Expr[i]) => Nat) (lam(i: Nat) => lam(p: Pattern[i]) => Nat) zero (lam(i: Nat) => lam(p: Pattern[i]) => lam(ih: Nat) => suc ih) (lam(i: Nat) => lam(value: Nat) => suc zero) (lam(i: Nat) => lam(e: Expr[i]) => lam(ih: Nat) => suc ih) n p
  requireCompiled()

export groupLeaf, groupIntoPattern, groupIntoExpr, groupValueExpr,
  groupExprCount, groupPatternCount
