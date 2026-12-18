## Wrapper Vec container fold (#581 Gate 3 remainder): a
## fold through member/recursive Vec wrapper fields computes
## through the wrapper eliminator. Separate file: the
## combined block exceeds the macro VM iteration limit.
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_vec_containers_fold.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapG)
  runtimeIndexedFamily(TreeG)
  requireCompiled()
  proc mkLeaf(): TreeG[zero] = tgLeaf
  proc mkWVec(n: Nat, m: Nat, xs: Vec[TreeG[n], m]):
      WrapG[TreeG[n]] = wgVec[TreeG[n]](m, xs)
  proc mkWSome(n: Nat, x: TreeG[n]): WrapG[TreeG[n]] =
    wgSome[TreeG[n]](x)
  proc mkWRecVec(n: Nat, m: Nat, xs: Vec[WrapG[TreeG[n]], m]):
      WrapG[TreeG[n]] = wgRecVec[TreeG[n]](m, xs)
  proc mkWrap(n: Nat, p: WrapG[TreeG[n]]): TreeG[suc(n)] =
    tgWrap(n, p)
  proc count(n: Nat, t: TreeG[n]): Nat =
    treeGElim(lam(i: Nat) => lam(v: TreeG[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: WrapG (TreeG n)) =>
        lam(ih: WrapG (Sig(q: TreeG n, Nat))) =>
          wrapGElim[Sig(q: TreeG n, Nat),
            lam(w: WrapG (Sig(q: TreeG n, Nat))) => Nat,
            lam(m: Nat) => lam(xs: Vec[Sig(q: TreeG n, Nat), m]) =>
              vecElim[Sig(q: TreeG n, Nat),
                lam(i: Nat) =>
                  lam(v: Vec[Sig(q: TreeG n, Nat), i]) => Nat,
                suc(zero),
                lam(i: Nat) => lam(q: Sig(q: TreeG n, Nat)) =>
                  lam(tl: Vec[Sig(q: TreeG n, Nat), i]) =>
                    lam(acc: Nat) => add(snd(q), acc),
                m, xs],
            lam(m: Nat) =>
              lam(xs: Vec[WrapG[Sig(q: TreeG n, Nat)], m]) =>
                lam(acc: Vec[Sig(w: WrapG[Sig(q: TreeG n, Nat)],
                    Nat), m]) =>
                  vecElim[Sig(w: WrapG[Sig(q: TreeG n, Nat)],
                      Nat),
                    lam(i: Nat) => lam(v: Vec[Sig(w: WrapG[Sig(q:
                        TreeG n, Nat)], Nat), i]) => Nat,
                    suc(zero),
                    lam(i: Nat) =>
                      lam(a: Sig(w: WrapG[Sig(q: TreeG n, Nat)],
                          Nat)) =>
                        lam(tl: Vec[Sig(w: WrapG[Sig(q: TreeG n,
                            Nat)], Nat), i]) =>
                          lam(s: Nat) => add(snd(a), s),
                    m, acc],
            lam(q: Sig(q: TreeG n, Nat)) => suc(snd(q)),
            ih],
      n, t)

let leaf = mkLeaf()
doAssert count(1, mkWrap(0, mkWVec(0, 2, @[leaf, leaf]))) == 3
doAssert count(1,
  mkWrap(0, mkWRecVec(0, 2, @[mkWSome(0, leaf),
    mkWSome(0, leaf)]))) == 5

echo "wrapper Vec container fold ok"
