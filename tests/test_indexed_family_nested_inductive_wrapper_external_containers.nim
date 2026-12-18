## Container-of-other-family wrapper payload fields (#581
## Gate 3 remainder): a wrapper datatype carrying
## Option/List/Sigma/deep containers of an external
## indexed family beside the member field admits; the
## elements validate at their descriptor index (the Sigma
## element index from its binder) at the typed and direct
## Tree boundaries and the standalone Wrap boundary. A
## forged wrong-index element and a forged Option count
## above one reject at every boundary. Vec layers are in
## the external-Vec companion test.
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
  import "fixtures/runtime_nested_inductive_wrapper_external_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkFam0(): Fam[zero] = fLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkWCont(n: Nat, o: Option[Fam[suc(zero)]],
      x: Tree[n]): Wrap[Tree[n]] = wContFam[Tree[n]](o, x)
  proc mkWList(n: Nat, xs: List[Fam[zero]], x: Tree[n]):
      Wrap[Tree[n]] = wListFam[Tree[n]](xs, x)
  proc mkWSig(n: Nat, s: Sig(m: Nat, Fam[m]), x: Tree[n]):
      Wrap[Tree[n]] = wSigFam[Tree[n]](s, x)
  proc mkWDeep(n: Nat, o: Option[List[Fam[suc(zero)]]],
      x: Tree[n]): Wrap[Tree[n]] = wDeepFam[Tree[n]](o, x)
  proc mkWNest(n: Nat, w: Wrap[Tree[n]]): Wrap[Tree[n]] =
    wNest[Tree[n]](w)
  proc mkWOne(n: Nat, x: Tree[n]): Wrap[Tree[n]] =
    wOne[Tree[n]](x)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(n, p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc passWrap(n: Nat, p: Wrap[Tree[n]]): Wrap[Tree[n]] = p

let leaf = mkLeaf()
let fam0 = mkFam0()
let fam1 = mkFam1()
discard passTree(1, mkWrap(0, mkWCont(0, some(fam1), leaf)))
discard passTree(1, mkWrap(0,
  mkWCont(0, none(typeof(fam1)), leaf)))
discard passTree(1, mkWrap(0, mkWList(0, @[fam0, fam0], leaf)))
discard passTree(1, mkWrap(0, mkWSig(0, (1, fam1), leaf)))
discard passTree(1, mkWrap(0, mkWDeep(0, some(@[fam1]), leaf)))
discard passTree(1, mkWrap(0,
  mkWDeep(0, none(seq[typeof(fam1)]), leaf)))
discard passTree(2, mkWrap(1, mkWNest(1,
  mkWCont(1, some(fam1), mkWrap(0, mkWOne(0, leaf))))))
discard passWrap(0, mkWCont(0, some(fam1), leaf))
discard eponymCompiledRepr_passTree(
  mkWrap(0, mkWCont(0, some(fam1), leaf)))
discard eponymCompiledRepr_passWrap(mkWSig(0, (1, fam1), leaf))

# Forged wrong-index Option element rejects everywhere.
let badElem = mkFam1()
let badWrap = mkWCont(0, some(badElem), leaf)
let badTree = mkWrap(0, badWrap)
badElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index container element (typed)",
  proc() = discard passTree(1, badTree))
expectReject("wrong-index container element (direct)",
  proc() = discard eponymCompiledRepr_passTree(badTree))
expectReject("wrong-index container element (standalone typed)",
  proc() = discard passWrap(0, badWrap))
expectReject("wrong-index container element (standalone direct)",
  proc() = discard eponymCompiledRepr_passWrap(badWrap))

# Forged Option count above one rejects everywhere.
let countWrap = mkWCont(0, some(mkFam1()), leaf)
let countTree = mkWrap(0, countWrap)
var countPayload = runtimeIndexedFamilyPayload(countWrap)
countPayload.a.field0.add(countPayload.a.field0[0])
testSetRuntimeIndexedFamilyPayload(countWrap, countPayload)
expectReject("Option count above one (typed)",
  proc() = discard passTree(1, countTree))
expectReject("Option count above one (direct)",
  proc() = discard eponymCompiledRepr_passTree(countTree))
expectReject("Option count above one (standalone typed)",
  proc() = discard passWrap(0, countWrap))
expectReject("Option count above one (standalone direct)",
  proc() = discard eponymCompiledRepr_passWrap(countWrap))

# Forged Sigma element index (binder m = 1) rejects.
let sigElem = mkFam1()
let sigWrap = mkWSig(0, (1, sigElem), leaf)
let sigTree = mkWrap(0, sigWrap)
sigElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Sigma container element (typed)",
  proc() = discard passTree(1, sigTree))
expectReject("wrong-index Sigma container element (direct)",
  proc() = discard eponymCompiledRepr_passTree(sigTree))
expectReject("wrong-index Sigma container element (standalone)",
  proc() = discard passWrap(0, sigWrap))

# Forged List and deep-chain element indices reject.
let listElem = mkFam0()
let listTree = mkWrap(0, mkWList(0, @[listElem], leaf))
listElem.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index List container element (typed)",
  proc() = discard passTree(1, listTree))
expectReject("wrong-index List container element (direct)",
  proc() = discard eponymCompiledRepr_passTree(listTree))

let deepElem = mkFam1()
let deepWrap = mkWDeep(0, some(@[deepElem]), leaf)
let deepTree = mkWrap(0, deepWrap)
deepElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index deep container element (typed)",
  proc() = discard passTree(1, deepTree))
expectReject("wrong-index deep container element (direct)",
  proc() = discard eponymCompiledRepr_passTree(deepTree))
expectReject("wrong-index deep container element (standalone)",
  proc() = discard eponymCompiledRepr_passWrap(deepWrap))

echo "wrapper external containers ok"
