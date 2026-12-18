## Dependent-Sigma member Vec wrapper clause (#581 Gate 3
## remainder): clause definitions over the wrapper compute
## through dependent-Sigma member, recursive, deep-Option,
## and multi-Sigma fields. Separate file: one block carrying
## constructors, fold, and clauses exceeds the macro VM
## iteration limit.
import std/options
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_dep_sigma_vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapD)
  runtimeIndexedFamily(TreeD)
  requireCompiled()
  proc mkLeaf(): TreeD[zero] = tdLeaf
  proc mkWDepSig(n: Nat, s: Sig(m: Nat, Vec[TreeD[n], m])):
      WrapD[TreeD[n]] = wdDepSig[TreeD[n]](s)
  proc mkWDepRec(n: Nat,
      s: Sig(m: Nat, Vec[WrapD[TreeD[n]], m])):
      WrapD[TreeD[n]] = wdDepRec[TreeD[n]](s)
  proc mkWDepDeep(n: Nat,
      x: Option[Sig(m: Nat, Vec[TreeD[n], m])]):
      WrapD[TreeD[n]] = wdDepDeep[TreeD[n]](x)
  proc mkWDepMulti(n: Nat,
      s: Sig(m: Nat, Sig(k: Nat, Vec[TreeD[n], add(m, k)]))):
      WrapD[TreeD[n]] = wdDepMulti[TreeD[n]](s)
  proc mkWSome(n: Nat, x: TreeD[n]): WrapD[TreeD[n]] =
    wdSome[TreeD[n]](x)
  def(wrapSizeD, Pi({A: Univ}, WrapD[A] -> Nat)):
    clause([wdDepSig(s)], suc(fst(s)))
    clause([wdDepRec(s)], suc(fst(s)))
    clause([wdDepDeep(x)], suc(zero))
    clause([wdDepMulti(s)], suc(add(fst(s), fst(snd(s)))))
    clause([wdSome(x)], suc(zero))

let leaf = mkLeaf()
doAssert wrapSizeD(mkWDepSig(0, (2, @[leaf, leaf]))) == 3
doAssert eponymCompiledRepr_wrapSizeD(
  mkWDepSig(0, (2, @[leaf, leaf]))) == 3
doAssert wrapSizeD(
  mkWDepRec(0, (1, @[mkWSome(0, leaf)]))) == 2
doAssert wrapSizeD(
  mkWDepDeep(0, some((2, @[leaf, leaf])))) == 1
doAssert wrapSizeD(
  mkWDepMulti(0, (1, (2, @[leaf, leaf, leaf])))) == 4
doAssert wrapSizeD(mkWSome(0, leaf)) == 1

echo "wrapper dependent-Sigma Vec clause ok"
