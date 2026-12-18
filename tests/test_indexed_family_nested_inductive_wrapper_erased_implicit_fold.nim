## Erased/implicit wrapper fields fold + clause (#581 Gate 3
## remainder): the eliminator fold computes through erased
## (dummy-bound) and implicit (stored) fields, and clause
## definitions over the wrapper compile with the same
## binder quantities. Separate file: one block carrying
## constructors, fold, and clauses exceeds the macro VM
## iteration limit.
import std/options
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_erased_implicit.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapE)
  runtimeIndexedFamily(TreeE)
  requireCompiled()
  proc mkLeaf(): TreeE[zero] = teLeaf
  proc mkProof(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weProof[TreeE[n]](refl[Nat, zero], x)
  proc mkTag(n: Nat, m: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weTag[TreeE[n]](m, x)
  proc mkImpl(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weImpl[TreeE[n]](x)
  proc mkNestImpl(n: Nat, w: WrapE[TreeE[n]]): WrapE[TreeE[n]] =
    weNestImpl[TreeE[n]](w)
  proc mkVec(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weVec[TreeE[n]](suc(suc(zero)),
      cons[Nat, suc(zero)](suc(zero),
        cons[Nat, zero](suc(zero), vecnil[Nat]())), x)
  proc mkWrap(n: Nat, p: WrapE[TreeE[n]]): TreeE[suc(n)] =
    teWrap(n, p)
  proc count(n: Nat, t: TreeE[n]): Nat =
    treeEElim(lam(i: Nat) => lam(v: TreeE[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: WrapE (TreeE n)) =>
               lam(ih: WrapE (Sig(q: TreeE n, Nat))) =>
                 wrapEElim[Sig(q: TreeE n, Nat),
                   lam(w: WrapE (Sig(q: TreeE n, Nat))) => Nat,
                   zero,
                   lam(h {.erased.}: Eq[Nat, zero, zero]) =>
                     lam(q: Sig(q: TreeE n, Nat)) => suc(snd(q)),
                   lam(k {.erased.}: Nat) =>
                     lam(q: Sig(q: TreeE n, Nat)) => suc(snd(q)),
                   lam(o {.erased.}: Option Nat) =>
                     lam(q: Sig(q: TreeE n, Nat)) => suc(snd(q)),
                   lam({m: Nat}) =>
                     lam(q: Sig(q: TreeE n, Nat)) =>
                       add(m, snd(q)),
                   lam({q: Sig(q: TreeE n, Nat)}) => suc(snd(q)),
                   lam(w: WrapE (Sig(q: TreeE n, Nat))) =>
                     lam(acc: Nat) => suc(acc),
                   lam({w: WrapE (Sig(q: TreeE n, Nat))}) =>
                     lam(acc: Nat) => suc(acc),
                   lam({o: Option (Sig(q: TreeE n, Nat))}) =>
                     optionElim[Sig(q: TreeE n, Nat),
                       lam(x: Option (Sig(q: TreeE n, Nat))) => Nat,
                       zero,
                       lam(q: Sig(q: TreeE n, Nat)) =>
                         suc(snd(q)),
                       o],
                   lam({m: Nat}) => lam(v: Vec Nat m) =>
                     lam(q: Sig(q: TreeE n, Nat)) =>
                       add(m, snd(q)),
                   ih],
             n, t)
let leaf = mkLeaf()
doAssert count(1, mkWrap(0, mkProof(0, leaf))) == 2
doAssert eponymCompiledRepr_count(1, mkWrap(0, mkProof(0, leaf))) == 2
doAssert count(1, mkWrap(0, mkTag(0, 3, leaf))) == 4
doAssert count(1, mkWrap(0, mkVec(0, leaf))) == 3
doAssert count(1, mkWrap(0, mkNestImpl(0, mkImpl(0, leaf)))) == 3

echo "wrapper erased/implicit fold ok"
