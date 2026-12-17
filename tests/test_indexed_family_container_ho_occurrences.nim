## Container-of-higher-order occurrences (#581 Gate 3 missing
## plumbing): a constructor field `Option (Nat -> Tree n)`,
## `List`/`Vec`/`Sigma` of a higher-order occurrence, and deeper
## nestings admit at elaboration and at runtime, single-family,
## mutual, and parameterized. The stored closure boxes type-erased
## (`EponymHoBox`) inside the erased element sequence; construction
## extracts, read sites reconstruct a validating wrapper, and the
## produced node is checked for family and index on every
## invocation -- a wrong-index or wrong-family produced node
## rejects when the method field or the induction hypothesis is
## invoked. The IH maps the container over existential packages
## `Sig(k: Pi tele. Target idx, Pi tele. C idx (k tele...))`
## (Sigma: the leaf hypothesis directly). The Value codec fails
## closed, like a direct higher-order field. Negative occurrences
## stay rejected by name.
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
  import "fixtures/runtime_container_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkOptFun(n: Nat, o: Option[Pi(m: Nat, Tree[n])]): Tree[n] =
    tOptFun(n, o)
  proc mkOptDep(o: Option[Pi(m: Nat, Tree[m])]): Tree[zero] =
    tOptDep(o)
  proc mkListFun(n: Nat, xs: List[Pi(m: Nat, Tree[n])]): Tree[n] =
    tListFun(n, xs)
  proc mkSigFun(s: Sig(m: Nat, Pi(k: Nat, Tree[m]))): Tree[zero] =
    tSigFun(s)
  proc mkSigFirstFun(n: Nat,
      s: Sig(k: Pi(m: Nat, Tree[n]), Nat)): Tree[n] =
    tSigFirstFun(n, s)
  proc mkBoolFun(o: Option[Pi(b: Bool, Tree[zero])]): Tree[zero] =
    tBoolFun(o)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
eponymBlock:
  import "fixtures/runtime_container_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(o: Option[Pi(m: Nat, Tree[n])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat)),
            lam(x: Option[Sig(k: Pi(m: Nat, Tree[n]),
              Pi(m: Nat, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat))) =>
              suc(snd(p)(zero)),
            ih],
      lam(o: Option[Pi(m: Nat, Tree[m])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Tree[m]), Pi(m: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(m: Nat, Tree[m]), Pi(m: Nat, Nat)),
            lam(x: Option[Sig(k: Pi(m: Nat, Tree[m]),
              Pi(m: Nat, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Tree[m]), Pi(m: Nat, Nat))) =>
              suc(snd(p)(suc(zero))),
            ih],
      lam(n: Nat) => lam(xs: List[Pi(m: Nat, Tree[n])]) =>
        lam(ih: List[Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat))]) =>
          listElim[Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat)),
            lam(ys: List[Sig(k: Pi(m: Nat, Tree[n]),
              Pi(m: Nat, Nat))]) => Nat](
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Tree[n]), Pi(m: Nat, Nat))) =>
              lam(tail: List[Sig(k: Pi(m: Nat, Tree[n]),
                Pi(m: Nat, Nat))]) =>
              lam(acc: Nat) => add(snd(p)(zero), acc),
            ih),
      lam(s: Sig(m: Nat, Pi(k: Nat, Tree[m]))) =>
        lam(ih: Pi(k: Nat, Nat)) => suc(ih(zero)),
      lam(n: Nat) => lam(s: Sig(k: Pi(m: Nat, Tree[n]), Nat)) =>
        lam(ih: Pi(m: Nat, Nat)) => add(suc(ih(zero)), snd(s)),
      lam(o: Option[Pi(b: Bool, Tree[zero])]) =>
        lam(ih: Option[Sig(k: Pi(b: Bool, Tree[zero]),
            Pi(b: Bool, Nat))]) =>
          optionElim[Sig(k: Pi(b: Bool, Tree[zero]),
              Pi(b: Bool, Nat)),
            lam(x: Option[Sig(k: Pi(b: Bool, Tree[zero]),
              Pi(b: Bool, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(b: Bool, Tree[zero]),
                Pi(b: Bool, Nat))) => suc(snd(p)(true)),
            ih],
      n, t)
eponymBlock:
  import "fixtures/runtime_container_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc getOptFun(n: Nat, t: Tree[n]): Option[Pi(m: Nat, Tree[n])] =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) =>
        Option[Pi(m: Nat, Tree[i])],
      none[Pi(m: Nat, Tree[zero])](),
      lam(n: Nat) => lam(o: Option[Pi(m: Nat, Tree[n])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Tree[n]),
          Pi(m: Nat, Option[Pi(m: Nat, Tree[n])]))]) => o,
      lam(o: Option[Pi(m: Nat, Tree[m])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Tree[m]),
          Pi(m: Nat, Option[Pi(k: Nat, Tree[m])]))]) =>
          none[Pi(m: Nat, Tree[zero])](),
      lam(n: Nat) => lam(xs: List[Pi(m: Nat, Tree[n])]) =>
        lam(ih: List[Sig(k: Pi(m: Nat, Tree[n]),
          Pi(m: Nat, Option[Pi(m: Nat, Tree[n])]))]) =>
          none[Pi(m: Nat, Tree[n])](),
      lam(s: Sig(m: Nat, Pi(k: Nat, Tree[m]))) =>
        lam(ih: Pi(k: Nat, Option[Pi(m: Nat, Tree[fst(s)])])) =>
          none[Pi(m: Nat, Tree[zero])](),
      lam(n: Nat) => lam(s: Sig(k: Pi(m: Nat, Tree[n]), Nat)) =>
        lam(ih: Pi(m: Nat, Option[Pi(m: Nat, Tree[n])])) =>
          none[Pi(m: Nat, Tree[n])](),
      lam(o: Option[Pi(b: Bool, Tree[zero])]) =>
        lam(ih: Option[Sig(k: Pi(b: Bool, Tree[zero]),
          Pi(b: Bool, Option[Pi(m: Nat, Tree[zero])]))]) =>
          none[Pi(m: Nat, Tree[zero])](),
      n, t)

eponymBlock:
  import "fixtures/runtime_container_ho_vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(VTree)
  requireCompiled()
  proc mkVLeaf(): VTree[zero] = vLeaf
  proc mkVVecFun(n: Nat, k: Nat,
      xs: Vec[Pi(m: Nat, VTree[n]), k]): VTree[n] =
    vVecFun(n, k, xs)
  proc mkVVecDep(k: Nat,
      xs: Vec[Pi(m: Nat, VTree[m]), k]): VTree[zero] =
    vVecDep(k, xs)
  proc passVTree(n: Nat, t: VTree[n]): VTree[n] = t
  proc vCount(n: Nat, t: VTree[n]): Nat =
    vTreeElim(lam(i: Nat) => lam(v: VTree[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(k: Nat) =>
        lam(xs: Vec[Pi(m: Nat, VTree[n]), k]) =>
        lam(ih: Vec[Sig(f: Pi(m: Nat, VTree[n]), Pi(m: Nat, Nat)), k]) =>
          vecElim[Sig(f: Pi(m: Nat, VTree[n]), Pi(m: Nat, Nat)),
            lam(i: Nat) => lam(ys: Vec[Sig(f: Pi(m: Nat, VTree[n]),
              Pi(m: Nat, Nat)), i]) => Nat](
            suc(zero),
            lam(i: Nat) =>
              lam(p: Sig(f: Pi(m: Nat, VTree[n]), Pi(m: Nat, Nat))) =>
              lam(tail: Vec[Sig(f: Pi(m: Nat, VTree[n]),
                Pi(m: Nat, Nat)), i]) =>
              lam(acc: Nat) => add(snd(p)(zero), acc),
            k, ih),
      lam(k: Nat) => lam(xs: Vec[Pi(m: Nat, VTree[m]), k]) =>
        lam(ih: Vec[Sig(f: Pi(m: Nat, VTree[m]), Pi(m: Nat, Nat)), k]) =>
          vecElim[Sig(f: Pi(m: Nat, VTree[m]), Pi(m: Nat, Nat)),
            lam(i: Nat) => lam(ys: Vec[Sig(f: Pi(m: Nat, VTree[m]),
              Pi(m: Nat, Nat)), i]) => Nat](
            suc(zero),
            lam(i: Nat) =>
              lam(p: Sig(f: Pi(m: Nat, VTree[m]), Pi(m: Nat, Nat))) =>
              lam(tail: Vec[Sig(f: Pi(m: Nat, VTree[m]),
                Pi(m: Nat, Nat)), i]) =>
              lam(acc: Nat) => add(snd(p)(suc(zero)), acc),
            k, ih),
      n, t)

# Single family: construction, pass-through, IH invocation,
# method-field read site.
let leaf = mkLeaf()
let leafFun = proc(m: int): auto {.closure.} = leaf
doAssert count(0, mkOptFun(0, some(leafFun))) == 2
doAssert count(0, mkOptFun(0, none(typeof(leafFun)))) == 1
doAssert count(0, mkListFun(0, @[leafFun, leafFun])) == 3
doAssert count(0, mkSigFun((0, leafFun))) == 2
doAssert count(0, mkSigFirstFun(0, (leafFun, 5))) == 7
doAssert count(0, mkBoolFun(some(
  proc(b: bool): auto {.closure.} = leaf))) == 2
doAssert count(0, passTree(0, mkOptFun(0, some(leafFun)))) == 2
doAssert eponymCompiledRepr_count(0,
  mkListFun(0, @[leafFun])) == 2
doAssert getOptFun(0, mkOptFun(0, some(leafFun))).get()(0) == leaf
doAssert getOptFun(0, leaf).isNone

# Dependent telescope index: the produced node must sit at the
# invocation argument's index.
let depFun = proc(m: int): auto {.closure.} =
  if m == 0: leaf else: mkOptFun(m, none(typeof(leafFun)))
doAssert count(0, mkOptDep(some(depFun))) == 2

# Vec container of higher-order leaves.
let vLeaf = mkVLeaf()
let vLeafFun = proc(m: int): auto {.closure.} = vLeaf
doAssert vCount(0, mkVVecFun(0, 2, @[vLeafFun, vLeafFun])) == 3
doAssert vCount(0, passVTree(0,
  mkVVecFun(0, 1, @[vLeafFun]))) == 2
let vDepFun = proc(m: int): auto {.closure.} =
  if m == 0: vLeaf else: mkVVecFun(m, 0, @[])
doAssert vCount(0, mkVVecDep(1, @[vDepFun])) == 2

# Wrong-index produced node rejects on invocation: through the
# IH, through the method field read site, and at the direct
# entry. The closure is well-typed at the host surface (the node
# index is erased there); only the per-invocation check catches it.
let wrongFun = proc(m: int): auto {.closure.} =
  mkOptFun(1, none(typeof(leafFun)))
expectReject("wrong-index produced node (IH invocation)",
  proc() = discard count(0, mkOptFun(0, some(wrongFun))))
expectReject("wrong-index produced node (direct fold)",
  proc() = discard eponymCompiledRepr_count(0,
    mkOptFun(0, some(wrongFun))))
expectReject("wrong-index produced node (field read site)",
  proc() = discard getOptFun(0,
    mkOptFun(0, some(wrongFun))).get()(0))
expectReject("wrong-index produced node (List IH)",
  proc() = discard count(0, mkListFun(0, @[leafFun, wrongFun])))
expectReject("wrong-index produced node (Sigma IH)",
  proc() = discard count(0, mkSigFun((0, wrongFun))))
expectReject("dependent Sigma index follows other component",
  proc() = discard count(0, mkSigFun((1, leafFun))))
expectReject("wrong-index produced node (Vec IH)",
  proc() = discard vCount(0, mkVVecFun(0, 1, @[
    proc(m: int): auto {.closure.} =
      mkVVecFun(1, 0, @[])])))
# Dependent telescope: producing a leaf at m = 1 rejects.
expectReject("dependent telescope wrong-index produced node",
  proc() = discard count(0, mkOptDep(some(leafFun))))

eponymBlock:
  import "fixtures/runtime_container_ho_deep.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(DTree)
  requireCompiled()
  proc mkDLeaf(): DTree[zero] = dLeaf
  proc mkDDeepFun(n: Nat,
      o: Option[List[Pi(m: Nat, DTree[n])]]): DTree[n] =
    dDeepFun(n, o)
  proc mkDSigDeepFun(
      s: Sig(m: Nat, Option[Pi(k: Nat, DTree[m])])): DTree[zero] =
    dSigDeepFun(s)
  proc dCount(n: Nat, t: DTree[n]): Nat =
    dTreeElim(lam(i: Nat) => lam(v: DTree[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(o: Option[List[Pi(m: Nat, DTree[n])]]) =>
        lam(ih: Option[Sig(xs: List[Pi(m: Nat, DTree[n])],
            List[Sig(k: Pi(m: Nat, DTree[n]), Pi(m: Nat, Nat))])]) =>
          optionElim[Sig(xs: List[Pi(m: Nat, DTree[n])],
              List[Sig(k: Pi(m: Nat, DTree[n]), Pi(m: Nat, Nat))]),
            lam(x: Option[Sig(xs: List[Pi(m: Nat, DTree[n])],
              List[Sig(k: Pi(m: Nat, DTree[n]),
                Pi(m: Nat, Nat))])]) => Nat,
            suc(zero),
            lam(p: Sig(xs: List[Pi(m: Nat, DTree[n])],
                List[Sig(k: Pi(m: Nat, DTree[n]),
                  Pi(m: Nat, Nat))])) =>
              listElim[Sig(k: Pi(m: Nat, DTree[n]), Pi(m: Nat, Nat)),
                lam(ys: List[Sig(k: Pi(m: Nat, DTree[n]),
                  Pi(m: Nat, Nat))]) => Nat](
                suc(zero),
                lam(q: Sig(k: Pi(m: Nat, DTree[n]),
                    Pi(m: Nat, Nat))) =>
                  lam(tail: List[Sig(k: Pi(m: Nat, DTree[n]),
                    Pi(m: Nat, Nat))]) =>
                  lam(acc: Nat) => add(snd(q)(zero), acc),
                snd(p)),
            ih],
      lam(s: Sig(m: Nat, Option[Pi(k: Nat, DTree[m])])) =>
        lam(ih: Option[Sig(k: Pi(k: Nat, DTree[fst(s)]),
            Pi(k: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(k: Nat, DTree[fst(s)]),
              Pi(k: Nat, Nat)),
            lam(x: Option[Sig(k: Pi(k: Nat, DTree[fst(s)]),
              Pi(k: Nat, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(k: Nat, DTree[fst(s)]),
                Pi(k: Nat, Nat))) => suc(snd(p)(zero)),
            ih],
      n, t)

let dLeaf = mkDLeaf()
let dLeafFun = proc(m: int): auto {.closure.} = dLeaf
doAssert dCount(0, mkDDeepFun(0, some(@[dLeafFun, dLeafFun]))) == 3
doAssert dCount(0, mkDDeepFun(0,
  none(seq[typeof(dLeafFun)]))) == 1
doAssert dCount(0, mkDSigDeepFun((0, some(dLeafFun)))) == 2
expectReject("wrong-index produced node (deep IH)",
  proc() = discard dCount(0, mkDDeepFun(0, some(@[
    proc(m: int): auto {.closure.} =
      mkDDeepFun(1, none(seq[typeof(dLeafFun)]))]))))
expectReject("deep Sigma index follows other component",
  proc() = discard dCount(0, mkDSigDeepFun((1, some(dLeafFun)))))

eponymBlock:
  import "fixtures/runtime_container_ho_mutual.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkELeaf(): Expr[zero] = eLeaf
  proc mkPLeaf(): Pattern[zero] = pLeaf
  proc mkEOptFun(n: Nat,
      o: Option[Pi(m: Nat, Pattern[n])]): Expr[n] = eOptFun(n, o)
  proc mkEListFun(n: Nat,
      xs: List[Pi(m: Nat, Pattern[n])]): Expr[n] = eListFun(n, xs)
  proc mkPExpr(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkPOptFun(n: Nat,
      o: Option[Pi(m: Nat, Expr[n])]): Pattern[n] = pOptFun(n, o)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc eCount(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
      lam(i: Nat) => lam(v: Pattern[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(o: Option[Pi(m: Nat, Pattern[n])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Pattern[n]),
            Pi(m: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(m: Nat, Pattern[n]), Pi(m: Nat, Nat)),
            lam(x: Option[Sig(k: Pi(m: Nat, Pattern[n]),
              Pi(m: Nat, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Pattern[n]), Pi(m: Nat, Nat))) =>
              suc(snd(p)(zero)),
            ih],
      lam(n: Nat) => lam(xs: List[Pi(m: Nat, Pattern[n])]) =>
        lam(ih: List[Sig(k: Pi(m: Nat, Pattern[n]),
            Pi(m: Nat, Nat))]) =>
          listElim[Sig(k: Pi(m: Nat, Pattern[n]), Pi(m: Nat, Nat)),
            lam(ys: List[Sig(k: Pi(m: Nat, Pattern[n]),
              Pi(m: Nat, Nat))]) => Nat](
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Pattern[n]), Pi(m: Nat, Nat))) =>
              lam(tail: List[Sig(k: Pi(m: Nat, Pattern[n]),
                Pi(m: Nat, Nat))]) =>
              lam(acc: Nat) => add(snd(p)(zero), acc),
            ih),
      suc(zero),
      lam(n: Nat) => lam(e: Expr[n]) => lam(ih: Nat) => suc(ih),
      lam(n: Nat) => lam(o: Option[Pi(m: Nat, Expr[n])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, Expr[n]),
            Pi(m: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(m: Nat, Expr[n]), Pi(m: Nat, Nat)),
            lam(x: Option[Sig(k: Pi(m: Nat, Expr[n]),
              Pi(m: Nat, Nat))]) => Nat,
            suc(zero),
            lam(p: Sig(k: Pi(m: Nat, Expr[n]), Pi(m: Nat, Nat))) =>
              suc(snd(p)(zero)),
            ih],
      n, e)

let pLeaf = mkPLeaf()
let pLeafFun = proc(m: int): auto {.closure.} = pLeaf
doAssert eCount(0, mkEOptFun(0, some(pLeafFun))) == 2
doAssert eCount(0, mkEListFun(0, @[pLeafFun, pLeafFun])) == 3
doAssert eCount(0, passExpr(0, mkEOptFun(0, some(
  proc(m: int): auto {.closure.} =
    mkPOptFun(0, some(proc(k: int): auto {.closure.} =
      mkELeaf())))))) == 3
expectReject("wrong-index produced node (mutual IH)",
  proc() = discard eCount(0, mkEOptFun(0, some(
    proc(m: int): auto {.closure.} =
      mkPExpr(1, mkEOptFun(1, none(typeof(pLeafFun))))))))
# Wrong-family produced node: mutate the produced node's family
# tag; the per-invocation check rejects.
let familyLeaf = mkPLeaf()
let wrongFamily = mkEOptFun(0, some(
  proc(m: int): auto {.closure.} = familyLeaf))
familyLeaf.testSetRuntimeIndexedFamilyFamilyTag(0)
expectReject("wrong-family produced node (mutual IH)",
  proc() = discard eCount(0, wrongFamily))
familyLeaf.testSetRuntimeIndexedFamilyFamilyTag(1)
doAssert eCount(0, wrongFamily) == 2

eponymBlock:
  import "fixtures/runtime_container_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc mkGALeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkGBLeaf(): GB[Nat, zero] = gbLeaf[Nat]
  proc mkGAOptFun(n: Nat, x: Nat,
      o: Option[Pi(m: Nat, GB[Nat, n])]): GA[Nat, n] =
    gaOptFun[Nat](n, x, o)
  proc gaCount(n: Nat, a: GA[Nat, n]): Nat =
    gAElim[Nat, lam(i: Nat) => lam(v: GA[Nat, i]) => Nat,
      lam(i: Nat) => lam(v: GB[Nat, i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(x: Nat) =>
        lam(o: Option[Pi(m: Nat, GB[Nat, n])]) =>
        lam(ih: Option[Sig(k: Pi(m: Nat, GB[Nat, n]),
            Pi(m: Nat, Nat))]) =>
          optionElim[Sig(k: Pi(m: Nat, GB[Nat, n]), Pi(m: Nat, Nat)),
            lam(y: Option[Sig(k: Pi(m: Nat, GB[Nat, n]),
              Pi(m: Nat, Nat))]) => Nat,
            add(suc(zero), x),
            lam(p: Sig(k: Pi(m: Nat, GB[Nat, n]), Pi(m: Nat, Nat))) =>
              add(suc(snd(p)(zero)), x),
            ih],
      suc(zero),
      lam(n: Nat) => lam(a: GA[Nat, n]) => lam(ih: Nat) => suc(ih),
      n, a]

let gbLeaf = mkGBLeaf()
doAssert gaCount(0, mkGAOptFun(0, 5, some(
  proc(m: int): auto {.closure.} = gbLeaf))) == 7
expectReject("wrong-index produced node (parameterized IH)",
  proc() = discard gaCount(0, mkGAOptFun(0, 5, some(
    proc(m: int): auto {.closure.} =
      mkGAOptFun(1, 0, none(typeof(
        proc(m: int): auto {.closure.} = gbLeaf)))))))

# Elaborator: negative and indirect occurrences stay rejected.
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
data(Tree, Nat -> Univ) where
| tBad (n : Nat) (o : Option (Tree n -> Nat)) : Tree n
""", "must occur as a direct application")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eBad (n : Nat) (xs : List (Pattern n -> Expr n)) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "unsupported family occurrence")

echo "container-of-higher-order occurrences ok"
