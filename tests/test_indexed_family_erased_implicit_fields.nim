## Erased/implicit fields on a plain indexed family and a
## mutual group (#581 Gate 3 remainder): erased proof
## fields drop from the carrier (dummy fold binding),
## implicit scalar fields store and validate; folds
## compute through both, typed and direct.
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_erased_implicit_fields.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(FamE)
  runtimeIndexedFamilyGroup(ExprE, PatternE)
  requireCompiled()
  proc mkLeaf(): FamE[zero] = feLeaf
  proc mkProof(n: Nat, c: FamE[n]): FamE[suc(n)] =
    feProof(refl[Nat, zero], n, c)
  proc mkTag(n: Nat, m: Nat, c: FamE[n]): FamE[suc(n)] =
    feTag[m](n, c)
  proc famCount(n: Nat, t: FamE[n]): Nat =
    famEElim(lam(i: Nat) => lam(v: FamE[i]) => Nat,
             suc(zero),
             lam(h {.erased.}: Eq[Nat, zero, zero]) =>
               lam(n: Nat) => lam(c: FamE[n]) =>
                 lam(ih: Nat) => suc(ih),
             lam({m: Nat}) => lam(n: Nat) => lam(c: FamE[n]) =>
               lam(ih: Nat) => add(m, ih),
             n, t)
  proc mkExprLeaf(): ExprE[zero] = eeLeaf
  proc mkPattern(n: Nat, e: ExprE[n]): PatternE[n] = peExpr(n, e)
  proc mkExprProof(n: Nat, p: PatternE[n]): ExprE[suc(n)] =
    eeProof(refl[Nat, zero], n, p)
  proc mkExprTag(n: Nat, m: Nat, p: PatternE[n]): ExprE[suc(n)] =
    eeTag[m](n, p)
  proc exprCount(n: Nat, e: ExprE[n]): Nat =
    exprEElim(lam(i: Nat) => lam(v: ExprE[i]) => Nat,
              lam(i: Nat) => lam(v: PatternE[i]) => Nat,
              suc(zero),
              lam(h {.erased.}: Eq[Nat, zero, zero]) =>
                lam(n: Nat) => lam(p: PatternE[n]) =>
                  lam(ih: Nat) => suc(ih),
              lam({m: Nat}) => lam(n: Nat) =>
                lam(p: PatternE[n]) => lam(ih: Nat) =>
                  add(m, ih),
              lam(n: Nat) => lam(e: ExprE[n]) =>
                lam(ih: Nat) => suc(ih),
              n, e)

doAssert famCount(2, mkTag(1, 3, mkProof(0, mkLeaf()))) == 5
doAssert eponymCompiledRepr_famCount(2,
  mkTag(1, 3, mkProof(0, mkLeaf()))) == 5
doAssert exprCount(2, mkExprTag(1, 3,
  mkPattern(1, mkExprProof(0, mkPattern(0, mkExprLeaf()))))) == 7
doAssert eponymCompiledRepr_exprCount(2, mkExprTag(1, 3,
  mkPattern(1, mkExprProof(0, mkPattern(0, mkExprLeaf()))))) == 7

echo "erased/implicit fields ok"
