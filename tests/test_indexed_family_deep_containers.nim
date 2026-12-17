## Deeper nested container occurrences (#581 Gate 3 remainder):
## constructor fields built from Option/List/Vec/Sigma layers
## around an indexed family member at arbitrary depth
## (`Option (List (Pattern n))`, `Sig(m: Nat, Vec (Pattern m)
## m)`, ...) admit at elaboration and at runtime. Deeper
## layers store boxed inside the erased element sequence;
## construction extracts, read sites reconstruct, and
## validation walks every leaf at the descriptor expected
## index -- a wrong-index or wrong-family leaf rejects at the
## typed boundary, the direct entry, the eliminator fold, and
## the Value codec. The induction hypothesis packages each
## layer's element with its hypothesis recursively.
import std/options
import std/strutils
import ../src/eponym/elab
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
  import "fixtures/runtime_deep_containers.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkLeaf(): Expr[zero] = eLeaf
  proc mkPatLeaf(): Pattern[zero] = pLeaf
  proc mkPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkOptList(n: Nat, p: Option[List[Pattern[n]]]): Expr[n] =
    eOptList(n, p)
  proc mkListOpt(n: Nat, p: List[Option[Pattern[n]]]): Expr[n] =
    eListOpt(n, p)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc count(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
             lam(i: Nat) => lam(v: Pattern[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Option (List (Pattern n))) =>
               lam(ih: Option (Sig(xs: List (Pattern n),
                     List (Sig(q: Pattern n, Nat))))) =>
                 optionElim[Sig(xs: List (Pattern n),
                       List (Sig(q: Pattern n, Nat))),
                   lam(x: Option (Sig(xs: List (Pattern n),
                         List (Sig(q: Pattern n, Nat))))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(xs: List (Pattern n),
                         List (Sig(q: Pattern n, Nat)))) =>
                     listElim[Sig(q: Pattern n, Nat),
                       lam(ys: List (Sig(q: Pattern n, Nat))) =>
                         Nat](
                       suc(zero),
                       lam(q: Sig(q: Pattern n, Nat)) =>
                         lam(tail: List (Sig(q: Pattern n, Nat))) =>
                         lam(acc: Nat) => add(snd(q), acc),
                       snd(pkg)),
                   ih],
             lam(n: Nat) => lam(p: List (Option (Pattern n))) =>
               lam(ih: List (Sig(o: Option (Pattern n),
                     Option (Sig(q: Pattern n, Nat))))) =>
                 listElim[Sig(o: Option (Pattern n),
                       Option (Sig(q: Pattern n, Nat))),
                   lam(ys: List (Sig(o: Option (Pattern n),
                         Option (Sig(q: Pattern n, Nat))))) =>
                     Nat](
                   suc(zero),
                   lam(pkg: Sig(o: Option (Pattern n),
                         Option (Sig(q: Pattern n, Nat)))) =>
                     lam(tail: List (Sig(o: Option (Pattern n),
                           Option (Sig(q: Pattern n, Nat))))) =>
                     lam(acc: Nat) =>
                       add(optionElim[Sig(q: Pattern n, Nat),
                             lam(x: Option (Sig(q: Pattern n,
                                   Nat))) => Nat,
                             zero,
                             lam(q: Sig(q: Pattern n, Nat)) =>
                               snd(q),
                             snd(pkg)], acc),
                   ih),
             suc(zero),
             lam(n: Nat) => lam(e: Expr[n]) => lam(ih: Nat) =>
               suc(ih),
             n, e)

eponymBlock:
  import "fixtures/runtime_deep_containers_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkTreeLeaf(): Tree[zero] = tLeaf
  proc mkTreeOptList(n: Nat, p: Option[List[Tree[n]]]): Tree[n] =
    tOptList(n, p)
  proc mkTreeSigList(s: Sig(m: Nat, List[Tree[m]])): Tree[zero] =
    tSigList(s)
  proc mkTreeListSig(p: List[Sig(m: Nat, Tree[m])]): Tree[zero] =
    tListSig(p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc treeCount(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Option (List (Tree n))) =>
               lam(ih: Option (Sig(xs: List (Tree n),
                     List (Sig(q: Tree n, Nat))))) =>
                 optionElim[Sig(xs: List (Tree n),
                       List (Sig(q: Tree n, Nat))),
                   lam(x: Option (Sig(xs: List (Tree n),
                         List (Sig(q: Tree n, Nat))))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(xs: List (Tree n),
                         List (Sig(q: Tree n, Nat)))) =>
                     listElim[Sig(q: Tree n, Nat),
                       lam(ys: List (Sig(q: Tree n, Nat))) => Nat](
                       suc(zero),
                       lam(q: Sig(q: Tree n, Nat)) =>
                         lam(tail: List (Sig(q: Tree n, Nat))) =>
                         lam(acc: Nat) => add(snd(q), acc),
                       snd(pkg)),
                   ih],
             lam(s: Sig(m: Nat, List (Tree m))) =>
               lam(ih: List (Sig(q: Tree (fst(s)), Nat))) =>
                 listElim[Sig(q: Tree (fst(s)), Nat),
                   lam(ys: List (Sig(q: Tree (fst(s)), Nat))) =>
                     Nat](
                   suc(zero),
                   lam(q: Sig(q: Tree (fst(s)), Nat)) =>
                     lam(tail: List (Sig(q: Tree (fst(s)),
                           Nat))) =>
                     lam(acc: Nat) => add(snd(q), acc),
                   ih),
             lam(p: List (Sig(m: Nat, Tree m))) =>
               lam(ih: List (Sig(s: Sig(m: Nat, Tree m), Nat))) =>
                 listElim[Sig(s: Sig(m: Nat, Tree m), Nat),
                   lam(ys: List (Sig(s: Sig(m: Nat, Tree m),
                         Nat))) => Nat](
                   suc(zero),
                   lam(pkg: Sig(s: Sig(m: Nat, Tree m), Nat)) =>
                     lam(tail: List (Sig(s: Sig(m: Nat, Tree m),
                           Nat))) =>
                     lam(acc: Nat) => add(snd(pkg), acc),
                   ih),
             n, t)

eponymBlock:
  import "fixtures/runtime_deep_containers_vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(VExpr, VPattern)
  requireCompiled()
  proc mkVLeaf(): VExpr[zero] = vLeaf
  proc mkVPatLeaf(): VPattern[zero] = vpLeaf
  proc mkVPat(n: Nat, e: VExpr[n]): VPattern[n] = vpExpr(n, e)
  proc mkVSigVec(s: Sig(m: Nat, Vec[VPattern[m], m])):
      VExpr[zero] =
    vSigVec(s)
  proc mkVVecOpt(n: Nat, k: Nat,
      p: Vec[Option[VPattern[n]], k]): VExpr[n] =
    vVecOpt(n, k, p)
  proc passVExpr(n: Nat, e: VExpr[n]): VExpr[n] = e
  proc vcount(n: Nat, e: VExpr[n]): Nat =
    vExprElim(lam(i: Nat) => lam(v: VExpr[i]) => Nat,
             lam(i: Nat) => lam(v: VPattern[i]) => Nat,
             suc(zero),
             lam(s: Sig(m: Nat, Vec (VPattern m) m)) =>
               lam(ih: Vec[Sig(q: VPattern (fst(s)), Nat),
                     fst(s)]) =>
                 vecElim[Sig(q: VPattern (fst(s)), Nat),
                   lam(i: Nat) =>
                     lam(v: Vec[Sig(q: VPattern (fst(s)), Nat),
                           i]) => Nat](
                   suc(zero),
                   lam(i: Nat) =>
                     lam(q: Sig(q: VPattern (fst(s)), Nat)) =>
                     lam(tail: Vec[Sig(q: VPattern (fst(s)),
                           Nat), i]) =>
                     lam(acc: Nat) => add(snd(q), acc),
                   fst(s), ih),
             lam(n: Nat) => lam(k: Nat) =>
               lam(p: Vec (Option (VPattern n)) k) =>
               lam(ih: Vec[Sig(o: Option (VPattern n),
                     Option (Sig(q: VPattern n, Nat))), k]) =>
                 vecElim[Sig(o: Option (VPattern n),
                       Option (Sig(q: VPattern n, Nat))),
                   lam(i: Nat) =>
                     lam(v: Vec[Sig(o: Option (VPattern n),
                           Option (Sig(q: VPattern n, Nat))),
                           i]) => Nat](
                   suc(zero),
                   lam(i: Nat) =>
                     lam(pkg: Sig(o: Option (VPattern n),
                           Option (Sig(q: VPattern n, Nat)))) =>
                     lam(tail: Vec[Sig(o: Option (VPattern n),
                           Option (Sig(q: VPattern n, Nat))),
                           i]) =>
                     lam(acc: Nat) =>
                       add(optionElim[Sig(q: VPattern n, Nat),
                             lam(x: Option (Sig(q: VPattern n,
                                   Nat))) => Nat,
                             zero,
                             lam(q: Sig(q: VPattern n, Nat)) =>
                               snd(q),
                             snd(pkg)], acc),
                   k, ih),
             suc(zero),
             lam(n: Nat) => lam(e: VExpr[n]) => lam(ih: Nat) =>
               suc(ih),
             n, e)

eponymBlock:
  import "fixtures/runtime_deep_containers_dtree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(DTree)
  requireCompiled()
  proc mkDLeaf(): DTree[zero] = dLeaf
  proc mkDOptOptList(n: Nat,
      p: Option[Option[List[DTree[n]]]]): DTree[n] =
    dOptOptList(n, p)
  proc passDTree(n: Nat, t: DTree[n]): DTree[n] = t
  proc dcount(n: Nat, t: DTree[n]): Nat =
    dTreeElim(lam(i: Nat) => lam(v: DTree[i]) => Nat,
             suc(zero),
             lam(n: Nat) =>
               lam(p: Option (Option (List (DTree n)))) =>
               lam(ih: Option (Sig(o: Option (List (DTree n)),
                     Option (Sig(xs: List (DTree n),
                       List (Sig(q: DTree n, Nat))))))) =>
                 optionElim[Sig(o: Option (List (DTree n)),
                       Option (Sig(xs: List (DTree n),
                         List (Sig(q: DTree n, Nat))))),
                   lam(x: Option (Sig(o: Option (List (DTree n)),
                         Option (Sig(xs: List (DTree n),
                           List (Sig(q: DTree n, Nat))))))) =>
                     Nat,
                   suc(zero),
                   lam(pkg: Sig(o: Option (List (DTree n)),
                         Option (Sig(xs: List (DTree n),
                           List (Sig(q: DTree n, Nat)))))) =>
                     optionElim[Sig(xs: List (DTree n),
                           List (Sig(q: DTree n, Nat))),
                       lam(x: Option (Sig(xs: List (DTree n),
                             List (Sig(q: DTree n, Nat))))) =>
                         Nat,
                       suc(zero),
                       lam(inner: Sig(xs: List (DTree n),
                             List (Sig(q: DTree n, Nat)))) =>
                         listElim[Sig(q: DTree n, Nat),
                           lam(ys: List (Sig(q: DTree n,
                                 Nat))) => Nat](
                           suc(zero),
                           lam(q: Sig(q: DTree n, Nat)) =>
                             lam(t: List (Sig(q: DTree n,
                                   Nat))) =>
                             lam(a: Nat) => add(snd(q), a),
                           snd(inner)),
                       snd(pkg)],
                   ih],
             n, t)

eponymBlock:
  import "fixtures/runtime_deep_containers_stree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(STree)
  requireCompiled()
  proc mkSLeaf(): STree[zero] = sLeaf
  proc mkSSigOpt(s: Sig(m: Nat, Option[STree[m]])): STree[zero] =
    sSigOpt(s)
  proc mkSOptSig(p: Option[Sig(m: Nat, STree[m])]): STree[zero] =
    sOptSig(p)
  proc passSTree(n: Nat, t: STree[n]): STree[n] = t
  proc scount(n: Nat, t: STree[n]): Nat =
    sTreeElim(lam(i: Nat) => lam(v: STree[i]) => Nat,
             suc(zero),
             lam(s: Sig(m: Nat, Option (STree m))) =>
               lam(ih: Option (Sig(q: STree (fst(s)), Nat))) =>
                 optionElim[Sig(q: STree (fst(s)), Nat),
                   lam(x: Option (Sig(q: STree (fst(s)),
                         Nat))) => Nat,
                   suc(zero),
                   lam(q: Sig(q: STree (fst(s)), Nat)) =>
                     suc(snd(q)),
                   ih],
             lam(p: Option (Sig(m: Nat, STree m))) =>
               lam(ih: Option (Sig(s: Sig(m: Nat, STree m),
                     Nat))) =>
                 optionElim[Sig(s: Sig(m: Nat, STree m), Nat),
                   lam(x: Option (Sig(s: Sig(m: Nat,
                         STree m), Nat))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(s: Sig(m: Nat, STree m),
                         Nat)) => suc(snd(pkg)),
                   ih],
             n, t)

eponymBlock:
  import "fixtures/runtime_deep_containers_vtree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(VTree)
  requireCompiled()
  proc mkVTreeLeaf(): VTree[zero] = vtLeaf
  proc mkVTreeVecSig(k: Nat,
      p: Vec[Sig(m: Nat, VTree[m]), k]): VTree[zero] =
    vtVecSig(k, p)
  proc passVTree(n: Nat, t: VTree[n]): VTree[n] = t
  proc vtcount(n: Nat, t: VTree[n]): Nat =
    vTreeElim(lam(i: Nat) => lam(v: VTree[i]) => Nat,
             suc(zero),
             lam(k: Nat) =>
               lam(p: Vec (Sig(m: Nat, VTree m)) k) =>
               lam(ih: Vec[Sig(s: Sig(m: Nat, VTree m),
                     Nat), k]) =>
                 vecElim[Sig(s: Sig(m: Nat, VTree m), Nat),
                   lam(i: Nat) =>
                     lam(v: Vec[Sig(s: Sig(m: Nat, VTree m),
                           Nat), i]) => Nat](
                   suc(zero),
                   lam(i: Nat) =>
                     lam(pkg: Sig(s: Sig(m: Nat, VTree m),
                           Nat)) =>
                     lam(tail: Vec[Sig(s: Sig(m: Nat,
                           VTree m), Nat), i]) =>
                     lam(acc: Nat) => add(snd(pkg), acc),
                   k, ih),
             n, t)

let patLeaf = mkPatLeaf()
let dtreeLeaf = mkDLeaf()
let streeLeaf = mkSLeaf()
let vtreeLeaf = mkVTreeLeaf()
doAssert count(0, mkOptList(0, some(@[patLeaf,
  mkPat(0, mkLeaf())]))) == 4
doAssert count(0, mkOptList(0, none(typeof(@[patLeaf])))) == 1
doAssert count(0, mkOptList(0, some(newSeq[typeof(patLeaf)]()))) == 1
doAssert count(0, mkListOpt(0, @[some(patLeaf),
  none(typeof(patLeaf)), some(mkPat(0, mkLeaf()))])) == 4
doAssert scount(0, mkSSigOpt((0, some(streeLeaf)))) == 2
doAssert scount(0, mkSSigOpt((0, none(typeof(streeLeaf))))) == 1
doAssert scount(0, mkSOptSig(some((0, streeLeaf)))) == 2
doAssert scount(0, passSTree(0,
  mkSOptSig(some((0, streeLeaf))))) == 2
doAssert dcount(0, mkDOptOptList(0, some(some(@[dtreeLeaf])))) == 2
doAssert dcount(0, mkDOptOptList(0,
  some(none(typeof(@[dtreeLeaf]))))) == 1
doAssert dcount(0, passDTree(0,
  mkDOptOptList(0, some(some(@[dtreeLeaf]))))) == 2
doAssert count(0, passExpr(0, mkOptList(0, some(@[patLeaf])))) == 2
doAssert eponymCompiledRepr_count(0,
  mkListOpt(0, @[some(patLeaf)])) == 2
doAssert count(0, eponymCompiledRepr_passExpr(
  mkOptList(0, some(@[patLeaf])))) == 2

let treeLeaf = mkTreeLeaf()
doAssert treeCount(0, mkTreeOptList(0, some(@[treeLeaf,
  treeLeaf]))) == 3
doAssert treeCount(0, mkTreeSigList((0, @[treeLeaf]))) == 2
doAssert treeCount(0, mkTreeListSig(@[(0, treeLeaf),
  (0, treeLeaf)])) == 3
doAssert treeCount(0, passTree(0,
  mkTreeOptList(0, some(@[treeLeaf])))) == 2
doAssert eponymCompiledRepr_treeCount(0,
  mkTreeListSig(@[(0, treeLeaf)])) == 2

let vpatLeaf = mkVPatLeaf()
doAssert vcount(0, mkVSigVec((2, @[mkVPat(2, mkVVecOpt(2, 0,
  newSeq[Option[typeof(vpatLeaf)]]())), mkVPat(2,
  mkVVecOpt(2, 1, @[none(typeof(vpatLeaf))]))]))) == 5
doAssert vcount(0, mkVVecOpt(0, 2, @[some(vpatLeaf),
  none(typeof(vpatLeaf))])) == 2
doAssert vtcount(0, mkVTreeVecSig(2, @[(0, vtreeLeaf),
  (0, vtreeLeaf)])) == 3
doAssert vtcount(0, passVTree(0,
  mkVTreeVecSig(1, @[(0, vtreeLeaf)]))) == 2

# Wrong-index leaf rejects at both boundaries and in the fold:
# built at index 1, outer node re-indexed to 0 by mutation.
let wrongIndex = mkOptList(1, some(@[mkPat(1, mkOptList(1,
  none(typeof(@[patLeaf]))))]))
wrongIndex.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index deep leaf (typed pass)",
  proc() = discard passExpr(0, wrongIndex))
expectReject("wrong-index deep leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passExpr(wrongIndex))
expectReject("wrong-index deep leaf (typed fold)",
  proc() = discard count(0, wrongIndex))
expectReject("wrong-index deep leaf (direct fold)",
  proc() = discard eponymCompiledRepr_count(0, wrongIndex))

let wrongTree = mkTreeOptList(1, some(@[mkTreeOptList(1,
  none(typeof(@[treeLeaf])))]))
wrongTree.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index deep Tree leaf (typed pass)",
  proc() = discard passTree(0, wrongTree))
expectReject("wrong-index deep Tree leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrongTree))
expectReject("wrong-index deep Tree leaf (typed fold)",
  proc() = discard treeCount(0, wrongTree))

# Dependent Sigma inside a container: the leaf index follows
# the boxed other component.
expectReject("deep dependent Sigma leaf index follows other",
  proc() = discard mkSOptSig(some((1, streeLeaf))))
expectReject("deep dependent Sigma Vec length follows other",
  proc() = discard mkVSigVec((1, @[vpatLeaf, vpatLeaf])))

# Wrong-family leaf rejects.
let familyElement = mkPatLeaf()
let wrongFamily = mkOptList(0, some(@[familyElement]))
familyElement.testSetRuntimeIndexedFamilyFamilyTag(0)
expectReject("wrong-family deep leaf (typed pass)",
  proc() = discard passExpr(0, wrongFamily))
expectReject("wrong-family deep leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passExpr(wrongFamily))
expectReject("wrong-family deep leaf (typed fold)",
  proc() = discard count(0, wrongFamily))
familyElement.testSetRuntimeIndexedFamilyFamilyTag(1)

# Value codec round-trip through deep container fields, and
# rejection of a wrong-index leaf on encode.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_deep_containers_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  proc passTreeV(t: Tree[zero]): Tree[zero] = t
  runtimeValue(passTreeV)

doAssert treeCount(0, passTreeV(mkTreeOptList(0,
  some(@[treeLeaf, treeLeaf])))) == 3
doAssert treeCount(0, passTreeV(mkTreeSigList((0,
  @[treeLeaf])))) == 2
doAssert treeCount(0, passTreeV(mkTreeListSig(@[(0, treeLeaf),
  (0, treeLeaf)]))) == 3
expectReject("codec wrong-index deep leaf",
  proc() = discard passTreeV(wrongTree))

# Elaborator: arbitrary depth admits; indirect and negative
# occurrences stay rejected by name.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Option, [A: Univ], Univ) where
| none : Option A
| some (value : A) : Option A
data(List, [A: Univ], Univ) where
| nil : List A
| cons (x : A) (xs : List A) : List A
"""
proc accepts(src: string): bool =
  try:
    discard elabCheck(prelude & src)
    true
  except ElabError:
    false
proc rejects(src, fragment: string): bool =
  try:
    discard elabCheck(prelude & src)
    false
  except ElabError as e:
    fragment in e.msg

doAssert accepts("""
mutual
data(Expr, Nat -> Univ) where
| eDeep (n : Nat) (p : Option (List (Pattern n))) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""")
doAssert accepts("""
data(Tree, Nat -> Univ) where
| tDeep (n : Nat) (p : List (Option (Sig(m: Nat, Tree m)))) : Tree n
""")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eBad (n : Nat) (k : Pattern n -> Expr n) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "not strictly positive")
doAssert rejects("""
data(Tree, Nat -> Univ) where
| tBad (n : Nat) (p : Option (Tree n -> Tree n)) : Tree n
""", "indirect occurrences are not supported")

echo "deep container occurrences ok"
