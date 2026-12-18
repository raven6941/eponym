## Container-of-other-family wrapper clause (#581 Gate 3
## remainder): clause definitions pattern-match the
## container-of-external-family field (nested Option
## patterns) and compute through the wrapper and the tree.
## Separate file: one block carrying constructors, fold, and
## clauses exceeds the macro VM iteration limit.
import std/options
import eponym_mac
import eponym_embed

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
  def(wrapTag, Pi({A: Univ}, Wrap[A] -> Nat)):
    clause([wContFam(some(g), x)], suc(suc(zero)))
    clause([wContFam(none, x)], suc(zero))
    clause([wListFam(xs, x)], suc(length (Fam zero) xs))
    clause([wSigFam(s, x)], suc(fst(s)))
    clause([wDeepFam(o, x)], suc(zero))
    clause([wNest(w)], suc(wrapTag(w)))
    clause([wOne(x)], suc(zero))
  def(treeTag, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tWrap(m, p)], wrapTag(p))

let leaf = mkLeaf()
let fam0 = mkFam0()
let fam1 = mkFam1()
doAssert wrapTag(mkWCont(0, some(fam1), leaf)) == 2
doAssert wrapTag(mkWCont(0, none(typeof(fam1)), leaf)) == 1
doAssert wrapTag(mkWList(0, @[fam0, fam0], leaf)) == 3
doAssert wrapTag(mkWSig(0, (1, fam1), leaf)) == 2
doAssert wrapTag(mkWDeep(0, some(@[fam1]), leaf)) == 1
doAssert wrapTag(mkWNest(0, mkWOne(0, leaf))) == 2
doAssert treeTag(1, mkWrap(0, mkWCont(0, some(fam1), leaf))) == 2
doAssert eponymCompiledRepr_wrapTag(
  mkWCont(0, some(fam1), leaf)) == 2

echo "wrapper external containers clause ok"
