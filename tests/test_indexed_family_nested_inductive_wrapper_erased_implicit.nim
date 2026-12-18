## Erased/implicit wrapper fields (#581 Gate 3 remainder):
## erased payload fields (proof, scalar, external) are
## dropped from the carrier and bind a dummy in the fold;
## implicit fields (scalar tag, member, recursive,
## container, Vec length) are stored and validated like
## explicit ones. A wrong-index implicit member/container
## leaf rejects at the typed and direct boundaries, and
## the fold and clause definitions compute through every
## constructor. Named rejections (erased member/recursive
## fields, index mentioning an erased field, implicit or
## erased wrapper parameter) are pinned in
## test_embedded_error_path.
import std/options
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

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
  proc mkErasedNat(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weErasedNat[TreeE[n]](suc(suc(zero)), x)
  proc mkErasedExt(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weErasedExt[TreeE[n]](some[Nat](suc(zero)), x)
  proc mkTag(n: Nat, m: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weTag[TreeE[n]](m, x)
  proc mkImpl(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weImpl[TreeE[n]](x)
  proc mkNest(n: Nat, w: WrapE[TreeE[n]]): WrapE[TreeE[n]] =
    weNest[TreeE[n]](w)
  proc mkNestImpl(n: Nat, w: WrapE[TreeE[n]]): WrapE[TreeE[n]] =
    weNestImpl[TreeE[n]](w)
  proc mkOpt(n: Nat, x: Option[TreeE[n]]): WrapE[TreeE[n]] =
    weOpt[TreeE[n]](x)
  proc mkVec(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weVec[TreeE[n]](suc(suc(zero)),
      cons[Nat, suc(zero)](suc(zero),
        cons[Nat, zero](suc(zero), vecnil[Nat]())), x)
  proc mkWrap(n: Nat, p: WrapE[TreeE[n]]): TreeE[suc(n)] =
    teWrap(n, p)
  proc passTree(n: Nat, t: TreeE[n]): TreeE[n] = t
let leaf = mkLeaf()
for p in [mkProof(0, leaf), mkErasedNat(0, leaf),
          mkErasedExt(0, leaf), mkTag(0, 3, leaf),
          mkImpl(0, leaf), mkNest(0, mkImpl(0, leaf)),
          mkNestImpl(0, mkImpl(0, leaf)),
          mkOpt(0, some(leaf)), mkVec(0, leaf)]:
  discard passTree(1, mkWrap(0, p))
  discard eponymCompiledRepr_passTree(mkWrap(0, p))


# Wrong-index implicit member leaf rejects (typed + direct).
let wrong = mkWrap(1, mkImpl(1, mkWrap(0, mkImpl(0, leaf))))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index implicit member (typed pass)",
  proc() = discard passTree(1, wrong))
expectReject("wrong-index implicit member (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrong))
# Wrong-index implicit container leaf rejects.
let wrongOpt = mkWrap(1,
  mkOpt(1, some(mkWrap(0, mkImpl(0, leaf)))))
wrongOpt.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index implicit container (typed pass)",
  proc() = discard passTree(1, wrongOpt))
expectReject("wrong-index implicit container (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrongOpt))

echo "wrapper erased/implicit ok"
