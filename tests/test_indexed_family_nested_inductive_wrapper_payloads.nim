## Nested-inductive wrapper payload fields (#581 Gate 3
## remainder): a wrapper datatype carrying its own external
## family, Vec, Sigma, or container payload beside the member
## field admits at any chain position -- the wrapper node's
## payload fields validate in the chain walk at the typed and
## direct boundaries (external node at its descriptor index,
## Vec length, Sigma/container scalar domains), and a fold
## through the wrapper eliminator computes over the payload
## constructors. A container-of-family or higher-order payload
## inside the wrapper, a parameter under a container or in a
## Pi domain, and multi-parameter wrappers stay rejected by
## name. Wrong-index wrapped leaves still reject.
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
  import "fixtures/runtime_nested_inductive_wrapper_payloads.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkWExt(n: Nat, g: Fam[suc(zero)], x: Tree[n]):
      Wrap[Tree[n]] = wExt[Tree[n]](g, x)
  proc mkWVec(n: Nat, v: Vec[Nat, suc(suc(zero))], x: Tree[n]):
      Wrap[Tree[n]] = wVec[Tree[n]](v, x)
  proc mkWSig(n: Nat, s: Sig(k: Nat, Bool), x: Tree[n]):
      Wrap[Tree[n]] = wSig[Tree[n]](s, x)
  proc mkWOpt(n: Nat, o: Option[Nat], x: Tree[n]):
      Wrap[Tree[n]] = wOpt[Tree[n]](o, x)
  proc mkWNest(n: Nat, w: Wrap[Tree[n]]): Wrap[Tree[n]] =
    wNest[Tree[n]](w)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(n, p)
  proc mkOptWrap(n: Nat, p: Option[Wrap[Tree[n]]]): Tree[suc(n)] =
    tOptWrap(n, p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Wrap (Tree n)) =>
               lam(ih: Wrap (Sig(q: Tree n, Nat))) =>
                 wrapElim[Sig(q: Tree n, Nat),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) => Nat,
                   lam(g: Fam (suc zero)) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(suc(zero), snd(q)),
                   lam(v: Vec Nat (suc (suc zero))) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(suc(zero), snd(q)),
                   lam(s: Sig(k: Nat, Bool)) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(fst(s), snd(q)),
                   lam(o: Option Nat) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(suc(zero), snd(q)),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) =>
                     lam(acc: Nat) => acc,
                   ih],
             lam(n: Nat) => lam(p: Option (Wrap (Tree n))) =>
               lam(ih: Option (Sig(w: Wrap (Tree n),
                     Wrap (Sig(q: Tree n, Nat))))) =>
                 suc(zero),
             n, t)

let leaf = mkLeaf()
let fam1 = mkFam1()
discard passTree(1, mkWrap(0, mkWExt(0, fam1, leaf)))
discard passTree(1, mkWrap(0, mkWVec(0, @[3, 4], leaf)))
discard passTree(1, mkWrap(0, mkWSig(0, (5, true), leaf)))
discard passTree(1, mkWrap(0, mkWOpt(0, some(7), leaf)))
discard passTree(1, mkWrap(0, mkWOpt(0, none(int), leaf)))
discard passTree(1, mkOptWrap(0, some(mkWExt(0, fam1, leaf))))
discard passTree(2, mkWrap(1,
  mkWNest(1, mkWVec(1, @[1, 2], mkWrap(0, mkWSig(0, (0, false),
    leaf))))))
doAssert count(1, mkWrap(0, mkWExt(0, fam1, leaf))) == 2
doAssert count(1, mkWrap(0, mkWSig(0, (5, true), leaf))) == 6
doAssert eponymCompiledRepr_count(1,
  mkWrap(0, mkWVec(0, @[3, 4], leaf))) == 2
discard eponymCompiledRepr_passTree(mkWrap(0, mkWOpt(0, some(7),
  leaf)))

# Forged payload fields reject at both boundaries. The wrapper
# node is mutated after checked construction, then wrapped.
let forgedExtWrap = mkWExt(0, mkFam1(), leaf)
let forgedExt = mkWrap(0, forgedExtWrap)
var extPayload = runtimeIndexedFamilyPayload(forgedExtWrap)
extPayload.a.field0.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index external payload (typed)",
  proc() = discard passTree(1, forgedExt))
expectReject("wrong-index external payload (direct)",
  proc() = discard eponymCompiledRepr_passTree(forgedExt))

let forgedVecWrap = mkWVec(0, @[3, 4], leaf)
let forgedVec = mkWrap(0, forgedVecWrap)
var vecPayload = runtimeIndexedFamilyPayload(forgedVecWrap)
vecPayload.b.a.field0.setLen(1)
testSetRuntimeIndexedFamilyPayload(forgedVecWrap, vecPayload)
expectReject("wrong-length Vec payload (typed)",
  proc() = discard passTree(1, forgedVec))
expectReject("wrong-length Vec payload (direct)",
  proc() = discard eponymCompiledRepr_passTree(forgedVec))

let forgedVecElemWrap = mkWVec(0, @[3, 4], leaf)
let forgedVecElem = mkWrap(0, forgedVecElemWrap)
var vecElemPayload = runtimeIndexedFamilyPayload(forgedVecElemWrap)
vecElemPayload.b.a.field0[0] = -1
testSetRuntimeIndexedFamilyPayload(forgedVecElemWrap, vecElemPayload)
expectReject("negative Vec payload element (typed)",
  proc() = discard passTree(1, forgedVecElem))
expectReject("negative Vec payload element (direct)",
  proc() = discard eponymCompiledRepr_passTree(forgedVecElem))

let forgedSigWrap = mkWSig(0, (5, true), leaf)
let forgedSig = mkWrap(0, forgedSigWrap)
var sigPayload = runtimeIndexedFamilyPayload(forgedSigWrap)
sigPayload.b.b.a.field0 = (-1, true)
testSetRuntimeIndexedFamilyPayload(forgedSigWrap, sigPayload)
expectReject("negative Sigma payload component (typed)",
  proc() = discard passTree(1, forgedSig))
expectReject("negative Sigma payload component (direct)",
  proc() = discard eponymCompiledRepr_passTree(forgedSig))

let forgedOptWrap = mkWOpt(0, some(7), leaf)
let forgedOpt = mkWrap(0, forgedOptWrap)
var optPayload = runtimeIndexedFamilyPayload(forgedOptWrap)
optPayload.b.b.b.a.field0 = some(-1)
testSetRuntimeIndexedFamilyPayload(forgedOptWrap, optPayload)
expectReject("negative container payload element (typed)",
  proc() = discard passTree(1, forgedOpt))
expectReject("negative container payload element (direct)",
  proc() = discard eponymCompiledRepr_passTree(forgedOpt))

# Wrong-index wrapped leaf still rejects with payloads present.
let wrong = mkWrap(1, mkWExt(1, fam1,
  mkWrap(0, mkWOpt(0, some(1), leaf))))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index wrapped leaf (typed)",
  proc() = discard passTree(1, wrong))
expectReject("wrong-index wrapped leaf (direct)",
  proc() = discard eponymCompiledRepr_passTree(wrong))

echo "nested inductive wrapper payloads ok"
