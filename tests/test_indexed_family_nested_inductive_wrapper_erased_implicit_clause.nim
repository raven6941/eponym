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
  def(wrapSize, Pi({A: Univ}, WrapE[A] -> Nat)):
    clause([weEmpty], zero)
    clause([weProof(h, x)], suc(zero))
    clause([weErasedNat(k, x)], suc(zero))
    clause([weErasedExt(o, x)], suc(zero))
    clause([weTag(m, x)], suc(m))
    clause([weImpl(x)], suc(zero))
    clause([weNest(w)], suc(wrapSize(w)))
    clause([weNestImpl(w)], suc(wrapSize(w)))
    clause([weOpt(x)], suc(zero))
    clause([weVec(m, v, x)], suc(m))



let leaf = mkLeaf()
doAssert wrapSize(mkTag(0, 3, leaf)) == 4
doAssert eponymCompiledRepr_wrapSize(mkTag(0, 3, leaf)) == 4
doAssert wrapSize(mkNestImpl(0, mkImpl(0, leaf))) == 2
doAssert wrapSize(mkVec(0, leaf)) == 3
doAssert wrapSize(mkProof(0, leaf)) == 1

echo "wrapper erased/implicit clause ok"
