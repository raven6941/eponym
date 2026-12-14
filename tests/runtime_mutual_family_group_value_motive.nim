## Indexed-family closure (#867): a mutual-group motive depending
## on the scrutinee value itself (not just the index) has no host
## denotation for its result obligations and must fail closed.
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  import "../lib/eq.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  proc valueMotiveFold(n: Nat, e: Expr[n]): Pi(x: Sig(e2: Expr[n], Eq[Expr[n], e2, e]), Nat) = exprElim (lam(i: Nat) => lam(node: Expr[i]) => Pi(x: Sig(e2: Expr[i], Eq[Expr[i], e2, node]), Nat)) (lam(i: Nat) => lam(node: Pattern[i]) => Pi(x: Sig(p2: Pattern[i], Eq[Pattern[i], p2, node]), Nat)) (lam(x: Sig(e2: Expr[zero], Eq[Expr[zero], e2, eLeaf])) => zero) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Pi(x: Sig(p2: Pattern[k], Eq[Pattern[k], p2, p]), Nat)) => lam(x: Sig(e2: Expr[k], Eq[Expr[k], e2, ePattern(k, p)])) => zero) (lam(k: Nat) => lam(value: Nat) => lam(x: Sig(e2: Expr[k], Eq[Expr[k], e2, eValue(k, value)])) => value) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Pi(x: Sig(e3: Expr[k], Eq[Expr[k], e3, e2]), Nat)) => lam(x: Sig(p2: Pattern[k], Eq[Pattern[k], p2, pExpr(k, e2)])) => zero) n e
  requireCompiled()
