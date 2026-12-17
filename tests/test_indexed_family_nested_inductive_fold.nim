## Nested-inductive wrapper fold (#581 Gate 3 remainder):
## the induction hypothesis maps the wrapper over existential
## packages, so a fold through `Wrap (Tree n)` (and the
## Option-over-wrapper / wrapper-over-Option shapes) computes
## through the wrapper eliminator, and a wrong-index wrapped
## leaf rejects at the typed and direct fold boundaries.
## Separate file: the wrapper eliminator methods are
## compile-time expensive and one compilation carrying every
## shape exceeds the macro VM iteration limit.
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
  import "fixtures/runtime_nested_inductive_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc foldLeaf(): Tree[zero] = tLeaf
  proc foldWSome(n: Nat, x: Tree[n]): Wrap[Tree[n]] =
    wSome[Tree[n]](x)
  proc foldWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(n, p)
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Wrap (Tree n)) =>
               lam(ih: Wrap (Sig(q: Tree n, Nat))) =>
                 wrapElim[Sig(q: Tree n, Nat),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) => Nat,
                   suc(zero),
                   lam(q: Sig(q: Tree n, Nat)) => suc(snd(q)),
                   lam(a: Sig(q: Tree n, Nat)) =>
                     lam(b: Sig(q: Tree n, Nat)) =>
                       add(snd(a), snd(b)),
                   lam(tag: Nat) =>
                     lam(q: Sig(q: Tree n, Nat)) =>
                       add(tag, snd(q)),
                   lam(w: Wrap (Sig(q: Tree n, Nat))) =>
                     lam(acc: Nat) => acc,
                   lam(b: Bool) => suc(zero),
                   ih],
             lam(n: Nat) => lam(p: Option (Wrap (Tree n))) =>
               lam(ih: Option (Sig(w: Wrap (Tree n),
                     Wrap (Sig(q: Tree n, Nat))))) =>
                 optionElim[Sig(w: Wrap (Tree n),
                       Wrap (Sig(q: Tree n, Nat))),
                   lam(x: Option (Sig(w: Wrap (Tree n),
                         Wrap (Sig(q: Tree n, Nat))))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(w: Wrap (Tree n),
                         Wrap (Sig(q: Tree n, Nat)))) =>
                     suc(zero),
                   ih],
             lam(n: Nat) => lam(p: Wrap (Option (Tree n))) =>
               lam(ih: Wrap (Sig(o: Option (Tree n),
                     Option (Sig(q: Tree n, Nat))))) =>
                 wrapElim[Sig(o: Option (Tree n),
                       Option (Sig(q: Tree n, Nat))),
                   lam(w: Wrap (Sig(o: Option (Tree n),
                         Option (Sig(q: Tree n, Nat))))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(o: Option (Tree n),
                         Option (Sig(q: Tree n, Nat)))) =>
                     suc(zero),
                   lam(a: Sig(o: Option (Tree n),
                         Option (Sig(q: Tree n, Nat)))) =>
                     lam(b: Sig(o: Option (Tree n),
                           Option (Sig(q: Tree n, Nat)))) =>
                       suc(zero),
                   lam(tag: Nat) =>
                     lam(pkg: Sig(o: Option (Tree n),
                           Option (Sig(q: Tree n, Nat)))) =>
                       suc(zero),
                   lam(w: Wrap (Sig(o: Option (Tree n),
                         Option (Sig(q: Tree n, Nat))))) =>
                     lam(acc: Nat) => acc,
                   lam(b: Bool) => suc(zero),
                   ih],
             n, t)

let foldLeafNode = foldLeaf()
doAssert count(1, foldWrap(0, foldWSome(0, foldLeafNode))) == 2
doAssert count(2, foldWrap(1,
  foldWSome(1, foldWrap(0, foldWSome(0, foldLeafNode))))) == 3
doAssert eponymCompiledRepr_count(1,
  foldWrap(0, foldWSome(0, foldLeafNode))) == 2
let wrongFold = foldWrap(1,
  foldWSome(1, foldWrap(0, foldWSome(0, foldLeafNode))))
wrongFold.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index wrapped leaf (typed fold)",
  proc() = discard count(1, wrongFold))
expectReject("wrong-index wrapped leaf (direct fold)",
  proc() = discard eponymCompiledRepr_count(1, wrongFold))


echo "nested inductive fold ok"
