## Container-of-other-family wrapper fold (#581 Gate 3
## remainder): a fold through the wrapper eliminator over
## existential packages computes through Option/List/Sigma/
## deep containers of the external family -- the methods
## receive the checked container with no induction
## hypothesis for it -- and a forged wrong-index element or
## Option count above one rejects in the fold. Separate
## file: the combined block exceeds the macro VM iteration
## limit.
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
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Wrap (Tree n)) =>
               lam(ih: Wrap (Sig(q: Tree n, Nat))) =>
                 wrapElim[Sig(q: Tree n, Nat),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) => Nat,
                   lam(o: Option (Fam (suc zero))) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(optionElim[Fam[suc(zero)],
                             lam(o: Option[Fam[suc(zero)]]) =>
                               Nat](
                             zero,
                             lam(g: Fam[suc(zero)]) => suc(zero),
                             o),
                           snd(q)),
                   lam(xs: List (Fam zero)) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(length (Fam zero) xs, snd(q)),
                   lam(s: Sig(m: Nat, Fam m)) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(fst(s), snd(q)),
                   lam(o: Option (List (Fam (suc zero)))) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(suc(zero), snd(q)),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) =>
                     lam(acc: Nat) => acc,
                   lam(q: Sig(q: Tree n, Nat)) =>
                     add(suc(zero), snd(q)),
                   ih],
             n, t)

let leaf = mkLeaf()
let fam0 = mkFam0()
let fam1 = mkFam1()
doAssert count(1, mkWrap(0, mkWCont(0, some(fam1), leaf))) == 2
doAssert count(1, mkWrap(0,
  mkWCont(0, none(typeof(fam1)), leaf))) == 1
doAssert count(1, mkWrap(0, mkWList(0, @[fam0, fam0], leaf))) == 3
doAssert count(1, mkWrap(0, mkWSig(0, (1, fam1), leaf))) == 2
doAssert count(1, mkWrap(0, mkWDeep(0, some(@[fam1]), leaf))) == 2
doAssert count(2, mkWrap(1, mkWNest(1,
  mkWCont(1, some(fam1), mkWrap(0, mkWOne(0, leaf)))))) == 3
doAssert eponymCompiledRepr_count(1,
  mkWrap(0, mkWList(0, @[fam0], leaf))) == 2

let badElem = mkFam1()
let badTree = mkWrap(0, mkWCont(0, some(badElem), leaf))
badElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index container element (fold)",
  proc() = discard eponymCompiledRepr_count(1, badTree))

let countWrap = mkWCont(0, some(mkFam1()), leaf)
let countTree = mkWrap(0, countWrap)
var countPayload = runtimeIndexedFamilyPayload(countWrap)
countPayload.a.field0.add(countPayload.a.field0[0])
testSetRuntimeIndexedFamilyPayload(countWrap, countPayload)
expectReject("Option count above one (fold)",
  proc() = discard eponymCompiledRepr_count(1, countTree))

let sigElem = mkFam1()
let sigTree = mkWrap(0, mkWSig(0, (1, sigElem), leaf))
sigElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Sigma container element (fold)",
  proc() = discard eponymCompiledRepr_count(1, sigTree))

echo "wrapper external containers fold ok"
