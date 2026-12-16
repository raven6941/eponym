## Nested container occurrences (#581 Gate 3 missing plumbing): a
## constructor field `Option`/`List`/`Vec`/`Sigma` of an indexed
## family member (mutual group or single family, parameterized
## included) admits at elaboration and at runtime. The structural
## layout cannot spell its own node type, so elements store
## type-erased as a `seq[RootRef]` (a Sigma field stores the other
## component beside it); construction extracts, read sites
## reconstruct, and validation walks every element -- a
## wrong-index or wrong-family element rejects at the typed
## boundary, the direct entry, the eliminator fold, and the Value
## codec. The induction hypothesis maps the container over
## existential packages `Sig(p: Target idx, C idx p)` (Sigma: the
## member's fold directly), so a method can consume each element
## with its fold. Deeper nesting, indirect occurrences, and
## negative occurrences stay rejected by name.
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
  import "fixtures/runtime_mutual_nested_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkLeaf(): Expr[zero] = eLeaf
  proc mkPatLeaf(): Pattern[zero] = pLeaf
  proc mkPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkOpt(n: Nat, o: Option[Pattern[n]]): Expr[n] = eOpt(n, o)
  proc mkList(n: Nat, xs: List[Pattern[n]]): Expr[n] = eList(n, xs)
  proc mkSig(s: Sig(m: Nat, Pattern[m])): Expr[zero] = eSig(s)
  proc mkSigFirst(n: Nat, s: Sig(p: Pattern[n], Nat)): Expr[n] =
    eSigFirst(n, s)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc count(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
             lam(i: Nat) => lam(v: Pattern[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(o: Option[Pattern[n]]) =>
               lam(ih: Option[Sig(p: Pattern[n], Nat)]) =>
                 optionElim[Sig(p: Pattern[n], Nat),
                   lam(x: Option[Sig(p: Pattern[n], Nat)]) => Nat,
                   suc(zero),
                   lam(p: Sig(p: Pattern[n], Nat)) => suc(snd(p)),
                   ih],
             lam(n: Nat) => lam(xs: List[Pattern[n]]) =>
               lam(ih: List[Sig(p: Pattern[n], Nat)]) =>
                 listElim[Sig(p: Pattern[n], Nat),
                   lam(ys: List[Sig(p: Pattern[n], Nat)]) => Nat](
                   suc(zero),
                   lam(p: Sig(p: Pattern[n], Nat)) =>
                     lam(tail: List[Sig(p: Pattern[n], Nat)]) =>
                     lam(acc: Nat) => add(snd(p), acc),
                   ih),
             lam(s: Sig(m: Nat, Pattern[m])) => lam(ih: Nat) => suc(ih),
             lam(n: Nat) => lam(s: Sig(p: Pattern[n], Nat)) =>
               lam(ih: Nat) => add(suc(ih), snd(s)),
             suc(zero),
             lam(n: Nat) => lam(e: Expr[n]) => lam(ih: Nat) => suc(ih),
             lam(n: Nat) => lam(o: Option[Expr[n]]) =>
               lam(ih: Option[Sig(p: Expr[n], Nat)]) =>
                 optionElim[Sig(p: Expr[n], Nat),
                   lam(x: Option[Sig(p: Expr[n], Nat)]) => Nat,
                   suc(zero),
                   lam(p: Sig(p: Expr[n], Nat)) => suc(snd(p)),
                   ih],
             n, e)
eponymBlock:
  import "fixtures/runtime_nested_containers_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkTreeLeaf(): Tree[zero] = tLeaf
  proc mkTreeOpt(n: Nat, o: Option[Tree[n]]): Tree[n] = tOpt(n, o)
  proc mkTreeList(n: Nat, xs: List[Tree[n]]): Tree[n] = tList(n, xs)
  proc mkTreeSig(s: Sig(m: Nat, Tree[m])): Tree[zero] = tSig(s)
  proc mkTreeSigFirst(n: Nat, s: Sig(p: Tree[n], Bool)): Tree[n] =
    tSigFirst(n, s)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc treeCount(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(o: Option[Tree[n]]) =>
               lam(ih: Option[Sig(p: Tree[n], Nat)]) =>
                 optionElim[Sig(p: Tree[n], Nat),
                   lam(x: Option[Sig(p: Tree[n], Nat)]) => Nat,
                   suc(zero),
                   lam(p: Sig(p: Tree[n], Nat)) => suc(snd(p)),
                   ih],
             lam(n: Nat) => lam(xs: List[Tree[n]]) =>
               lam(ih: List[Sig(p: Tree[n], Nat)]) =>
                 listElim[Sig(p: Tree[n], Nat),
                   lam(ys: List[Sig(p: Tree[n], Nat)]) => Nat](
                   suc(zero),
                   lam(p: Sig(p: Tree[n], Nat)) =>
                     lam(tail: List[Sig(p: Tree[n], Nat)]) =>
                     lam(acc: Nat) => add(snd(p), acc),
                   ih),
             lam(s: Sig(m: Nat, Tree[m])) => lam(ih: Nat) => suc(ih),
             lam(n: Nat) => lam(s: Sig(p: Tree[n], Bool)) =>
               lam(ih: Nat) => suc(ih),
             n, t)

eponymBlock:
  import "fixtures/runtime_nested_containers_vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(VExpr, VPattern)
  requireCompiled()
  proc mkVLeaf(): VExpr[zero] = vLeaf
  proc mkVPatLeaf(): VPattern[zero] = vpLeaf
  proc mkVVec(n: Nat, k: Nat, xs: Vec[VPattern[n], k]): VExpr[n] =
    vVec(n, k, xs)
  proc passVExpr(n: Nat, e: VExpr[n]): VExpr[n] = e
  proc vCount(n: Nat, e: VExpr[n]): Nat =
    vExprElim(lam(i: Nat) => lam(v: VExpr[i]) => Nat,
              lam(i: Nat) => lam(v: VPattern[i]) => Nat,
              suc(zero),
              lam(n: Nat) => lam(k: Nat) =>
                lam(xs: Vec[VPattern[n], k]) =>
                lam(ih: Vec[Sig(p: VPattern[n], Nat), k]) =>
                  vecElim[Sig(p: VPattern[n], Nat),
                    lam(i: Nat) =>
                      lam(v: Vec[Sig(p: VPattern[n], Nat), i]) => Nat](
                    suc(zero),
                    lam(i: Nat) => lam(p: Sig(p: VPattern[n], Nat)) =>
                      lam(tail: Vec[Sig(p: VPattern[n], Nat), i]) =>
                      lam(acc: Nat) => add(snd(p), acc),
                    k, ih),
              suc(zero),
              lam(n: Nat) => lam(e: VExpr[n]) => lam(ih: Nat) =>
                suc(ih),
              n, e)
eponymBlock:
  import "fixtures/runtime_nested_containers_vec_tree.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(VTree)
  requireCompiled()
  proc mkVTreeLeaf(): VTree[zero] = vtLeaf
  proc mkVTreeVec(n: Nat, k: Nat, xs: Vec[VTree[n], k]): VTree[n] =
    vtVec(n, k, xs)
  proc passVTree(n: Nat, t: VTree[n]): VTree[n] = t
  proc vTreeCount(n: Nat, t: VTree[n]): Nat =
    vTreeElim(lam(i: Nat) => lam(v: VTree[i]) => Nat,
              suc(zero),
              lam(n: Nat) => lam(k: Nat) => lam(xs: Vec[VTree[n], k]) =>
                lam(ih: Vec[Sig(p: VTree[n], Nat), k]) =>
                  vecElim[Sig(p: VTree[n], Nat),
                    lam(i: Nat) =>
                      lam(v: Vec[Sig(p: VTree[n], Nat), i]) => Nat](
                    suc(zero),
                    lam(i: Nat) => lam(p: Sig(p: VTree[n], Nat)) =>
                      lam(tail: Vec[Sig(p: VTree[n], Nat), i]) =>
                      lam(acc: Nat) => add(snd(p), acc),
                    k, ih),
              n, t)


eponymBlock:
  import "fixtures/runtime_mutual_nested_containers_parameterized.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc mkGALeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkGAOpt(n: Nat, o: Option[GB[Nat, n]]): GA[Nat, n] =
    gaOpt[Nat](n, o)
  proc mkGASig(s: Sig(x: Nat, GB[Nat, zero])): GA[Nat, zero] =
    gaSig[Nat](s)
  proc mkGBLeaf(): GB[Nat, zero] = gbLeaf[Nat]
  proc mkGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)
  proc passGA(n: Nat, a: GA[Nat, n]): GA[Nat, n] = a
  proc gaCount(n: Nat, a: GA[Nat, n]): Nat =
    gAElim[Nat, lam(i: Nat) => lam(v: GA[Nat, i]) => Nat,
           lam(i: Nat) => lam(v: GB[Nat, i]) => Nat,
           suc(zero),
           lam(n: Nat) => lam(o: Option[GB[Nat, n]]) =>
             lam(ih: Option[Sig(p: GB[Nat, n], Nat)]) =>
               optionElim[Sig(p: GB[Nat, n], Nat),
                 lam(x: Option[Sig(p: GB[Nat, n], Nat)]) => Nat,
                 suc(zero),
                 lam(p: Sig(p: GB[Nat, n], Nat)) => suc(snd(p)),
                 ih],
           lam(s: Sig(x: Nat, GB[Nat, zero])) => lam(ih: Nat) =>
             add(suc(ih), fst(s)),
           suc(zero),
           lam(n: Nat) => lam(a: GA[Nat, n]) => lam(ih: Nat) => suc(ih),
           n, a]

# Mutual group: construction, pass-through, eliminator IH packages.
let patLeaf = mkPatLeaf()
doAssert count(0, mkOpt(0, some(patLeaf))) == 2
doAssert count(0, mkOpt(0, none(typeof(patLeaf)))) == 1
doAssert count(0, mkList(0, @[patLeaf, mkPat(0, mkLeaf())])) == 4
doAssert count(0, mkSig((0, patLeaf))) == 2
doAssert count(0, mkSigFirst(0, (patLeaf, 5))) == 7
doAssert count(0, passExpr(0, mkList(0, @[patLeaf]))) == 2
doAssert eponymCompiledRepr_count(0, mkOpt(0, some(patLeaf))) == 2
doAssert count(0, eponymCompiledRepr_passExpr(
  mkList(0, @[patLeaf]))) == 2

# Single family: same shapes.
let treeLeaf = mkTreeLeaf()
doAssert treeCount(0, mkTreeOpt(0, some(treeLeaf))) == 2
doAssert treeCount(0, mkTreeList(0, @[treeLeaf, treeLeaf])) == 3
doAssert treeCount(0, mkTreeSig((0, treeLeaf))) == 2
doAssert treeCount(0, mkTreeSigFirst(0, (treeLeaf, true))) == 2
doAssert treeCount(0, passTree(0, mkTreeOpt(0, some(treeLeaf)))) == 2
doAssert eponymCompiledRepr_treeCount(0,
  mkTreeList(0, @[treeLeaf])) == 2

# Vec container, mutual and single.
doAssert vCount(0, mkVVec(0, 2, @[mkVPatLeaf(), mkVPatLeaf()])) == 3
doAssert vTreeCount(0, mkVTreeVec(0, 2,
  @[mkVTreeLeaf(), mkVTreeLeaf()])) == 3
doAssert vCount(0, passVExpr(0, mkVVec(0, 1, @[mkVPatLeaf()]))) == 2
doAssert eponymCompiledRepr_vTreeCount(0,
  mkVTreeVec(0, 1, @[mkVTreeLeaf()])) == 2
let wrongVec = mkVTreeVec(1, 1, @[mkVTreeVec(1, 0, @[])])
wrongVec.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Vec element (typed pass)",
  proc() = discard passVTree(0, wrongVec))
expectReject("wrong-index Vec element (direct pass)",
  proc() = discard eponymCompiledRepr_passVTree(wrongVec))
expectReject("wrong-index Vec element (typed fold)",
  proc() = discard vTreeCount(0, wrongVec))

# Parameterized mutual group, Sigma other component a parameter.
doAssert gaCount(0, mkGAOpt(0, some(mkGBLeaf()))) == 2
doAssert gaCount(0, mkGASig((7, mkGBLeaf()))) == 9
doAssert gaCount(0, passGA(0, mkGAOpt(0, some(mkGB(0, mkGALeaf()))))) == 3

# Wrong-index element rejects at both boundaries and in the fold.
# The element is a Pattern at index 1 inside an Option expecting
# Pattern 0, built through the checked constructor at its own
# index and smuggled past the host type by construction at n = 1
# then re-indexed by mutation of the outer node's stored index.
let wrongIndex = mkOpt(1, some(mkPat(1, mkOpt(1, none(
  typeof(mkPatLeaf()))))))
wrongIndex.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Option element (typed pass)",
  proc() = discard passExpr(0, wrongIndex))
expectReject("wrong-index Option element (direct pass)",
  proc() = discard eponymCompiledRepr_passExpr(wrongIndex))
expectReject("wrong-index Option element (typed fold)",
  proc() = discard count(0, wrongIndex))
expectReject("wrong-index Option element (direct fold)",
  proc() = discard eponymCompiledRepr_count(0, wrongIndex))

let wrongTree = mkTreeList(1, @[mkTreeOpt(1, some(mkTreeOpt(1,
  none(typeof(treeLeaf)))))])
wrongTree.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index List element (typed pass)",
  proc() = discard passTree(0, wrongTree))
expectReject("wrong-index List element (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrongTree))
expectReject("wrong-index List element (typed fold)",
  proc() = discard treeCount(0, wrongTree))

# Dependent Sigma: element index follows the other component;
# mutating the stored other component after construction makes
# the element wrong-indexed for its position.
expectReject("dependent Sigma element index follows other component",
  proc() = discard mkSig((1, patLeaf)))

# Wrong-family element rejects: mutate the element's family tag.
let familyElement = mkPatLeaf()
let wrongFamily = mkOpt(0, some(familyElement))
familyElement.testSetRuntimeIndexedFamilyFamilyTag(0)
expectReject("wrong-family Option element (typed pass)",
  proc() = discard passExpr(0, wrongFamily))
expectReject("wrong-family Option element (direct pass)",
  proc() = discard eponymCompiledRepr_passExpr(wrongFamily))
expectReject("wrong-family Option element (typed fold)",
  proc() = discard count(0, wrongFamily))
familyElement.testSetRuntimeIndexedFamilyFamilyTag(1)

# Value codec round-trip through container fields, and rejection
# of a wrong-index element on encode.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_nested_containers_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  proc passTreeV(t: Tree[zero]): Tree[zero] = t
  runtimeValue(passTreeV)

doAssert treeCount(0, passTreeV(mkTreeOpt(0, some(treeLeaf)))) == 2
doAssert treeCount(0, passTreeV(mkTreeList(0,
  @[treeLeaf, treeLeaf]))) == 3
doAssert treeCount(0, passTreeV(mkTreeSig((0, treeLeaf)))) == 2
doAssert treeCount(0, passTreeV(mkTreeSigFirst(0,
  (treeLeaf, true)))) == 2
expectReject("codec wrong-index List element",
  proc() = discard passTreeV(wrongTree))

# Elaborator: deeper nesting and indirect occurrences stay
# rejected by name; one container level admits.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Option, Univ -> Univ) where
| none (A : Univ) : Option A
| some (A : Univ) (x : A) : Option A
data(List, Univ -> Univ) where
| nil (A : Univ) : List A
| cons (A : Univ) (x : A) (xs : List A) : List A
"""
proc rejects(src, fragment: string): bool =
  try:
    discard elabCheck(prelude & src)
    false
  except ElabError as e:
    fragment in e.msg

doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eDeep (n : Nat) (p : Option (List (Pattern n))) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "nested, higher-order, or unsupported family occurrence")
doAssert rejects("""
data(Tree, Nat -> Univ) where
| tDeep (n : Nat) (p : Option (List (Tree n))) : Tree n
""", "deeper nested occurrences are not supported")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eBad (n : Nat) (k : Pattern n -> Expr n) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "not strictly positive")

echo "nested container occurrences ok"
