## Vec containers of an external indexed family inside a
## wrapper (#581 Gate 3 remainder): the Vec element index
## from an earlier scalar field, the Vec length from an
## earlier scalar field, a Sigma-first external leaf, and a
## deep Option-over-Vec external container admit at the
## typed, direct, standalone, and fold boundaries. A forged
## wrong Vec length, wrong-index element, and negative
## Sigma-first other component reject at every boundary.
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
  import "fixtures/runtime_nested_inductive_wrapper_external_vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(WrapE)
  runtimeIndexedFamily(TreeE)
  requireCompiled()
  proc mkLeaf(): TreeE[zero] = teLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkWVec(n: Nat, k: Nat, v: Vec[Fam[k], suc(zero)],
      x: TreeE[n]): WrapE[TreeE[n]] = weVecFam[TreeE[n]](k, v, x)
  proc mkWVecLen(n: Nat, m: Nat,
      v: Vec[Fam[suc(zero)], m], x: TreeE[n]):
      WrapE[TreeE[n]] = weVecLen[TreeE[n]](m, v, x)
  proc mkWSigFirst(n: Nat,
      s: Sig(q: Fam[suc(zero)], Nat), x: TreeE[n]):
      WrapE[TreeE[n]] = weSigFirst[TreeE[n]](s, x)
  proc mkWDeepVec(n: Nat,
      o: Option[Vec[Fam[suc(zero)], suc(zero)]], x: TreeE[n]):
      WrapE[TreeE[n]] = weDeepVec[TreeE[n]](o, x)
  proc mkWOne(n: Nat, x: TreeE[n]): WrapE[TreeE[n]] =
    weOne[TreeE[n]](x)
  proc mkWrap(n: Nat, p: WrapE[TreeE[n]]): TreeE[suc(n)] =
    teWrap(n, p)
  proc passTree(n: Nat, t: TreeE[n]): TreeE[n] = t
  proc passWrap(n: Nat, p: WrapE[TreeE[n]]): WrapE[TreeE[n]] = p
  proc count(n: Nat, t: TreeE[n]): Nat =
    treeEElim(lam(i: Nat) => lam(v: TreeE[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: WrapE (TreeE n)) =>
               lam(ih: WrapE (Sig(q: TreeE n, Nat))) =>
                 wrapEElim[Sig(q: TreeE n, Nat),
                   lam(w: WrapE (Sig(q: TreeE n, Nat))) => Nat,
                   lam(k: Nat) =>
                     lam(v: Vec (Fam k) (suc zero)) =>
                       lam(q: Sig(q: TreeE n, Nat)) =>
                         add(k, snd(q)),
                   lam(m: Nat) =>
                     lam(v: Vec (Fam (suc zero)) m) =>
                       lam(q: Sig(q: TreeE n, Nat)) =>
                         add(m, snd(q)),
                   lam(s: Sig(q: Fam (suc zero), Nat)) =>
                     lam(q: Sig(q: TreeE n, Nat)) =>
                       add(snd(s), snd(q)),
                   lam(o: Option (Vec (Fam (suc zero)) (suc zero))) =>
                     lam(q: Sig(q: TreeE n, Nat)) =>
                       add(suc(zero), snd(q)),
                   lam(q: Sig(q: TreeE n, Nat)) =>
                     add(suc(zero), snd(q)),
                   ih],
             n, t)

let leaf = mkLeaf()
let fam1 = mkFam1()
discard passTree(1, mkWrap(0, mkWVec(0, 1, @[fam1], leaf)))
discard passTree(1, mkWrap(0, mkWVecLen(0, 2, @[fam1, fam1], leaf)))
discard passTree(1, mkWrap(0, mkWSigFirst(0, (fam1, 3), leaf)))
discard passTree(1, mkWrap(0, mkWDeepVec(0, some(@[fam1]), leaf)))
discard passWrap(0, mkWVec(0, 1, @[fam1], leaf))
discard eponymCompiledRepr_passWrap(mkWVecLen(0, 1, @[fam1], leaf))
doAssert count(1, mkWrap(0, mkWVec(0, 1, @[fam1], leaf))) == 2
doAssert count(1, mkWrap(0, mkWVecLen(0, 2, @[fam1, fam1],
  leaf))) == 3
doAssert count(1, mkWrap(0, mkWSigFirst(0, (fam1, 3), leaf))) == 4
doAssert count(1, mkWrap(0, mkWDeepVec(0, some(@[fam1]),
  leaf))) == 2

# Forged wrong Vec length rejects everywhere.
let vecWrap = mkWVec(0, 1, @[mkFam1()], leaf)
let vecTree = mkWrap(0, vecWrap)
var vecPayload = runtimeIndexedFamilyPayload(vecWrap)
vecPayload.a.field0.setLen(2)
testSetRuntimeIndexedFamilyPayload(vecWrap, vecPayload)
expectReject("wrong Vec container length (typed)",
  proc() = discard passTree(1, vecTree))
expectReject("wrong Vec container length (direct)",
  proc() = discard eponymCompiledRepr_passTree(vecTree))
expectReject("wrong Vec container length (standalone typed)",
  proc() = discard passWrap(0, vecWrap))
expectReject("wrong Vec container length (standalone direct)",
  proc() = discard eponymCompiledRepr_passWrap(vecWrap))
expectReject("wrong Vec container length (fold)",
  proc() = discard eponymCompiledRepr_count(1, vecTree))

# Forged length against the earlier scalar field m rejects.
let lenWrap = mkWVecLen(0, 2, @[mkFam1(), mkFam1()], leaf)
let lenTree = mkWrap(0, lenWrap)
var lenPayload = runtimeIndexedFamilyPayload(lenWrap)
lenPayload.b.a.field0.setLen(1)
testSetRuntimeIndexedFamilyPayload(lenWrap, lenPayload)
expectReject("Vec length against earlier field (typed)",
  proc() = discard passTree(1, lenTree))
expectReject("Vec length against earlier field (direct)",
  proc() = discard eponymCompiledRepr_passTree(lenTree))
expectReject("Vec length against earlier field (fold)",
  proc() = discard eponymCompiledRepr_count(1, lenTree))

# Forged wrong-index Vec element (index is the earlier k).
let vecElem = mkFam1()
let vecElemTree = mkWrap(0, mkWVec(0, 1, @[vecElem], leaf))
vecElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Vec container element (typed)",
  proc() = discard passTree(1, vecElemTree))
expectReject("wrong-index Vec container element (direct)",
  proc() = discard eponymCompiledRepr_passTree(vecElemTree))
expectReject("wrong-index Vec container element (fold)",
  proc() = discard eponymCompiledRepr_count(1, vecElemTree))

# Forged negative Sigma-first other component rejects.
let sigWrap = mkWSigFirst(0, (mkFam1(), 3), leaf)
let sigTree = mkWrap(0, sigWrap)
var sigPayload = runtimeIndexedFamilyPayload(sigWrap)
sigPayload.b.b.a.field0[1] = -1
testSetRuntimeIndexedFamilyPayload(sigWrap, sigPayload)
expectReject("negative Sigma-first other (typed)",
  proc() = discard passTree(1, sigTree))
expectReject("negative Sigma-first other (direct)",
  proc() = discard eponymCompiledRepr_passTree(sigTree))
expectReject("negative Sigma-first other (standalone)",
  proc() = discard passWrap(0, sigWrap))
expectReject("negative Sigma-first other (fold)",
  proc() = discard eponymCompiledRepr_count(1, sigTree))

# Forged wrong-index deep Vec element rejects.
let deepElem = mkFam1()
let deepTree = mkWrap(0, mkWDeepVec(0, some(@[deepElem]), leaf))
deepElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index deep Vec element (typed)",
  proc() = discard passTree(1, deepTree))
expectReject("wrong-index deep Vec element (direct)",
  proc() = discard eponymCompiledRepr_passTree(deepTree))
expectReject("wrong-index deep Vec element (fold)",
  proc() = discard eponymCompiledRepr_count(1, deepTree))

echo "wrapper external Vec containers ok"
