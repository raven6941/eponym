import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  import "../lib/bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc badExprFold(n: Nat, e: Expr[n]): Nat = exprElim (lam(i: Nat) => lam(e: Expr[i]) => Nat) (lam(i: Nat) => lam(p: Pattern[i]) => Bool) zero (lam(i: Nat) => lam(p: Pattern[i]) => lam(ih: Bool) => zero) (lam(i: Nat) => lam(value: Nat) => zero) (lam(i: Nat) => lam(e: Expr[i]) => lam(ih: Nat) => false) n e
  requireCompiled()
