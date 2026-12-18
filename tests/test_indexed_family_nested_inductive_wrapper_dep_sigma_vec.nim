## Dependent-Sigma member Vec wrapper fields (#581 Gate 3
## remainder): `Sig(m: Nat, Vec A m)`, recursive
## `Sig(m: Nat, Vec (Wrap A) m)`, deep
## `Option (Sig(m: Nat, Vec A m))`, and multi-Sigma
## `Sig(m: Nat, Sig(k: Nat, Vec A (add m k)))` inside a
## nested-inductive wrapper admit; boundary validation
## checks each Vec length against its Sigma binder (not an
## enclosing Sigma binder) and walks leaves at the
## descriptor expected index, at the Tree boundary, the
## standalone Wrap boundary, and an outer-Sigma boundary.
## A plain dependent-Sigma payload with no member leaf
## stays rejected by name (error fixtures).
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
  proc mkWrap(n: Nat, p: WrapD[TreeD[n]]): TreeD[suc(n)] =
    tdWrap(n, p)
  proc passTree(n: Nat, t: TreeD[n]): TreeD[n] = t
  proc passWrap(n: Nat, p: WrapD[TreeD[n]]): WrapD[TreeD[n]] = p
  proc passOuter(p: Sig(k: Nat, WrapD[TreeD[k]])):
      Sig(k: Nat, WrapD[TreeD[k]]) = p

let leaf = mkLeaf()
let tree1 = mkWrap(0, mkWSome(0, leaf))
let tree2 = mkWrap(1, mkWSome(1, tree1))
discard passTree(1, mkWrap(0, mkWDepSig(0, (2, @[leaf, leaf]))))
discard passTree(1, mkWrap(0,
  mkWDepRec(0, (1, @[mkWSome(0, leaf)]))))
discard passTree(1, mkWrap(0,
  mkWDepDeep(0, some((2, @[leaf, leaf])))))
discard passTree(1, mkWrap(0, mkWDepDeep(0, none(
  (int, seq[typeof(leaf)])))))
discard passTree(1, mkWrap(0,
  mkWDepMulti(0, (1, (2, @[leaf, leaf, leaf])))))
discard eponymCompiledRepr_passTree(
  mkWrap(0, mkWDepSig(0, (1, @[leaf]))))
discard passWrap(0, mkWDepSig(0, (2, @[leaf, leaf])))
discard passWrap(0, mkWDepDeep(0, some((1, @[leaf]))))
# Outer Sigma binder k=2, inner Sigma binder m=1: the inner
# length obligation reads m, not the enclosing k.
discard passOuter((2, mkWDepSig(2, (1, @[tree2]))))

# Forged Vec length (binder mutated after checked
# construction) rejects at Tree, standalone Wrap, and
# direct boundaries.
let forgedWrapNode = mkWDepSig(0, (2, @[leaf, leaf]))
let forgedTree = mkWrap(0, forgedWrapNode)
var forgedPayload = runtimeIndexedFamilyPayload(forgedWrapNode)
forgedPayload.a.field0 = (3, forgedPayload.a.field0[1])
testSetRuntimeIndexedFamilyPayload(forgedWrapNode, forgedPayload)
expectReject("wrong-length dep-Sigma Vec (typed Tree)",
  proc() = discard passTree(1, forgedTree))
expectReject("wrong-length dep-Sigma Vec (direct Tree)",
  proc() = discard eponymCompiledRepr_passTree(forgedTree))
expectReject("wrong-length dep-Sigma Vec (standalone Wrap)",
  proc() = discard passWrap(0, forgedWrapNode))
expectReject("wrong-length dep-Sigma Vec (direct standalone)",
  proc() = discard eponymCompiledRepr_passWrap(forgedWrapNode))

# Forged deep-Option length likewise, standalone included.
let forgedDeepNode = mkWDepDeep(0, some((2, @[leaf, leaf])))
let forgedDeepTree = mkWrap(0, forgedDeepNode)
var deepPayload = runtimeIndexedFamilyPayload(forgedDeepNode)
deepPayload.b.b.a.field0 =
  some((1, deepPayload.b.b.a.field0.get[1]))
testSetRuntimeIndexedFamilyPayload(forgedDeepNode, deepPayload)
expectReject("wrong-length deep dep-Sigma Vec (typed Tree)",
  proc() = discard passTree(1, forgedDeepTree))
expectReject("wrong-length deep dep-Sigma Vec (direct Tree)",
  proc() = discard eponymCompiledRepr_passTree(forgedDeepTree))
expectReject("wrong-length deep dep-Sigma Vec (standalone)",
  proc() = discard passWrap(0, forgedDeepNode))

# Forged multi-Sigma length: add 1 2 = 3, binder k mutated.
let forgedMultiNode = mkWDepMulti(0, (1, (2, @[leaf, leaf, leaf])))
let forgedMultiTree = mkWrap(0, forgedMultiNode)
var multiPayload = runtimeIndexedFamilyPayload(forgedMultiNode)
multiPayload.b.b.b.a.field0 =
  (1, (1, multiPayload.b.b.b.a.field0[1][1]))
testSetRuntimeIndexedFamilyPayload(forgedMultiNode, multiPayload)
expectReject("wrong-length multi-Sigma Vec (typed Tree)",
  proc() = discard passTree(1, forgedMultiTree))
expectReject("wrong-length multi-Sigma Vec (direct Tree)",
  proc() = discard eponymCompiledRepr_passTree(forgedMultiTree))
expectReject("wrong-length multi-Sigma Vec (standalone)",
  proc() = discard passWrap(0, forgedMultiNode))

# Outer-Sigma capture guard: length forged to the outer
# binder k=2 while the inner binder stays m=1 must reject.
let captureNode = mkWDepSig(2, (1, @[tree2]))
var capturePayload = runtimeIndexedFamilyPayload(captureNode)
capturePayload.a.field0[1].add(capturePayload.a.field0[1][0])
testSetRuntimeIndexedFamilyPayload(captureNode, capturePayload)
expectReject("dep-Sigma length forged to outer binder",
  proc() = discard passOuter((2, captureNode)))

# Wrong-index leaf inside the dependent Vec rejects at
# typed, direct, and standalone boundaries: built correct
# at index 1, then the leaf node's stored index is forged.
let wrongLeaf = mkWrap(0, mkWSome(0, mkLeaf()))
let wrongNode = mkWDepSig(1, (1, @[wrongLeaf]))
let wrong = mkWrap(1, wrongNode)
wrongLeaf.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index dep-Sigma leaf (typed Tree)",
  proc() = discard passTree(2, wrong))
expectReject("wrong-index dep-Sigma leaf (direct Tree)",
  proc() = discard eponymCompiledRepr_passTree(wrong))
expectReject("wrong-index dep-Sigma leaf (standalone Wrap)",
  proc() = discard passWrap(1, wrongNode))

echo "wrapper dependent-Sigma Vec positions ok"
