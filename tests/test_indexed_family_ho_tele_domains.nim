## Compound higher-order telescope domains (#581 Gate 3
## remainder): a higher-order occurrence's telescope binders may
## be List, Vec (literal, constructor-argument, Sigma-dependent,
## and multi-binder dependent lengths), Option, Sigma, function,
## record, mapped datatype, and family-parameter domains -- not
## only Nat/Bool. The stored closure's carrier spells the
## compound domain (Vec as `seq`, the nested-callback position),
## invocation validates the argument's scalar leaves and Vec
## lengths, and a produced node of the wrong index rejects at
## the typed, direct, clause, and callback boundaries. The same
## domains admit inside container-of-higher-order leaves, mutual
## groups, and parameterized families. Before this slice the
## declaration rejected by name ("telescope domains must be Nat
## or Bool").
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

# List / Option / Sigma / function domains; dependent-length
# child index; clause form; wrong-index and forged-argument
# rejection.
eponymBlock:
  import "fixtures/runtime_ho_tele_domains.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(LTree)
  runtimeIndexedFamily(OTree)
  runtimeIndexedFamily(STree)
  runtimeIndexedFamily(FTree)
  requireCompiled()
  proc mkLeaf(): LTree[zero] = lLeaf
  proc mkList(k: Pi(xs: List Nat, LTree[zero])): LTree[zero] =
    lList(k)
  proc mkDep(k: Pi(xs: List Nat, LTree[length(Nat, xs)])):
      LTree[zero] = lDep(k)
  proc applyDep(f: Pi(xs: List Nat, LTree[length(Nat, xs)]),
      xs: List Nat): LTree[length(Nat, xs)] = f(xs)
  proc cnt(t: LTree[zero]): Nat =
    lTreeElim(lam(i: Nat) => lam(v: LTree[i]) => Nat, zero,
      lam(k: Pi(xs: List Nat, LTree[zero])) =>
        lam(ih: Pi(xs: List Nat, Nat)) => suc(ih(noNats)),
      lam(k: Pi(xs: List Nat, LTree[length(Nat, xs)])) =>
        lam(ih: Pi(xs: List Nat, Nat)) => suc(ih(twoNats)),
      zero, t)
  def(cntClause, Pi({n: Nat}, LTree[n] -> Nat)):
    clause([lLeaf], suc(zero))
    clause([lList(k)], suc(cntClause(k(noNats))))
    clause([lDep(k)], suc(cntClause(k(twoNats))))
  proc oLeafP(): OTree[zero] = oLeaf
  proc mkO(k: Pi(o: Option Nat, OTree[zero])): OTree[zero] =
    oOpt(k)
  proc cntO(t: OTree[zero]): Nat =
    oTreeElim(lam(i: Nat) => lam(v: OTree[i]) => Nat, zero,
      lam(k: Pi(o: Option Nat, OTree[zero])) =>
        lam(ih: Pi(o: Option Nat, Nat)) => suc(ih(noOpt)),
      zero, t)
  proc sLeafP(): STree[zero] = sLeaf
  proc mkS(k: Pi(s: Sig(a: Nat, Bool), STree[zero])):
      STree[zero] = sSig(k)
  proc cntS(t: STree[zero]): Nat =
    sTreeElim(lam(i: Nat) => lam(v: STree[i]) => Nat, zero,
      lam(k: Pi(s: Sig(a: Nat, Bool), STree[zero])) =>
        lam(ih: Pi(s: Sig(a: Nat, Bool), Nat)) => suc(ih(aPair)),
      zero, t)
  proc fLeafP(): FTree[zero] = fLeaf
  proc mkF(k: Pi(g: Nat -> Bool, FTree[zero])): FTree[zero] =
    fFun(k)
  proc cntF(t: FTree[zero]): Nat =
    fTreeElim(lam(i: Nat) => lam(v: FTree[i]) => Nat, zero,
      lam(k: Pi(g: Nat -> Bool, FTree[zero])) =>
        lam(ih: Pi(g: Nat -> Bool, Nat)) =>
          suc(ih(lam(x: Nat) => true)),
      zero, t)

let leafFun = proc(xs: seq[int]): auto {.closure.} = mkLeaf()
doAssert cnt(mkList(leafFun)) == 1
doAssert cntClause(0, mkList(leafFun)) == 2
let wrong = mkDep(leafFun)
expectReject("typed wrong-index produced node",
  proc() = discard cnt(wrong))
expectReject("direct wrong-index produced node",
  proc() = discard eponymCompiledRepr_cnt(wrong))
expectReject("clause wrong-index produced node",
  proc() = discard cntClause(0, wrong))
expectReject("callback forged telescope argument",
  proc() = discard applyDep(leafFun, @[-1]))
expectReject("callback wrong-index produced node",
  proc() = discard applyDep(leafFun, @[1, 2]))
let oFun = proc(o: Option[int]): auto {.closure.} = oLeafP()
doAssert cntO(mkO(oFun)) == 1
let sFun = proc(s: (int, bool)): auto {.closure.} = sLeafP()
doAssert cntS(mkS(sFun)) == 1
let fFun = proc(g: proc(x: int): bool {.closure.}): auto
    {.closure.} = fLeafP()
doAssert cntF(mkF(fFun)) == 1

# Vec domains: literal length, dependent constructor argument,
# Sigma-dependent length, two-binder dependent telescope.
eponymBlock:
  import "fixtures/runtime_ho_tele_vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(VTree)
  requireCompiled()
  proc vLeafP(): VTree[zero] = vLeaf
  proc mkV(k: Pi(v: Vec Nat (suc zero), VTree[zero])):
      VTree[zero] = vVec(k)
  proc applyV(f: Pi(v: Vec Nat (suc (suc zero)), VTree[zero]),
      v: Vec Nat (suc (suc zero))): VTree[zero] = f(v)
  proc cntV(t: VTree[zero]): Nat =
    vTreeElim(lam(i: Nat) => lam(v: VTree[i]) => Nat, zero,
      lam(k: Pi(v: Vec Nat (suc zero), VTree[zero])) =>
        lam(ih: Pi(v: Vec Nat (suc zero), Nat)) => suc(ih(oneNat)),
      lam(n: Nat) => lam(k: Pi(v: Vec Nat n, VTree[n])) =>
        lam(ih: Pi(v: Vec Nat n, Nat)) => suc(zero),
      lam(k: Pi(s: Sig(a: Nat, Vec Nat a), VTree[zero])) =>
        lam(ih: Pi(s: Sig(a: Nat, Vec Nat a), Nat)) =>
          suc(ih(sigVec)),
      lam(k: Pi(n: Nat, Pi(v: Vec Nat n, VTree[n]))) =>
        lam(ih: Pi(n: Nat, Pi(v: Vec Nat n, Nat))) =>
          suc(ih(suc(suc(zero)), twoVec)),
      zero, t)

let vFun = proc(v: seq[int]): auto {.closure.} = vLeafP()
doAssert cntV(mkV(vFun)) == 1
expectReject("callback wrong Vec length",
  proc() = discard applyV(vFun, @[1]))
expectReject("callback forged Vec element",
  proc() = discard applyV(vFun, @[1, -1]))

# Container-of-HO leaf, mutual group, and parameterized family
# (List-of-parameter and parameter domains).
eponymBlock:
  import "fixtures/runtime_ho_tele_more.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(CTree)
  runtimeIndexedFamilyGroup(MExpr, MPat)
  runtimeIndexedFamily(PTree)
  requireCompiled()
  proc cLeafP(): CTree[zero] = cLeaf
  proc mkC(k: Option (Pi(xs: List Nat, CTree[zero]))):
      CTree[zero] = cCont(k)
  proc mkCList(k: List (Pi(xs: List Nat, CTree[zero]))):
      CTree[zero] = cList(k)
  proc cntC(t: CTree[zero]): Nat =
    cTreeElim(lam(i: Nat) => lam(v: CTree[i]) => Nat, zero,
      lam(k: Option (Pi(xs: List Nat, CTree[zero]))) =>
        lam(ih: Option[Sig(k: Pi(xs: List Nat, CTree[zero]),
            Pi(xs: List Nat, Nat))]) => suc(zero),
      lam(k: List (Pi(xs: List Nat, CTree[zero]))) =>
        lam(ih: List[Sig(k: Pi(xs: List Nat, CTree[zero]),
            Pi(xs: List Nat, Nat))]) => suc(zero),
      zero, t)
  proc mLeafP(): MExpr[zero] = mLeaf
  proc mkM(k: Pi(xs: List Nat, MPat[zero])): MExpr[zero] = mFun(k)
  proc mkPat(e: MExpr[zero]): MPat[zero] = mPat(zero, e)
  proc cntM(t: MExpr[zero]): Nat =
    mExprElim(lam(i: Nat) => lam(v: MExpr[i]) => Nat,
      lam(i: Nat) => lam(v: MPat[i]) => Nat, zero,
      lam(k: Pi(xs: List Nat, MPat[zero])) =>
        lam(ih: Pi(xs: List Nat, Nat)) => suc(ih(noNats2)),
      lam(n: Nat) => lam(e: MExpr[n]) => lam(ih: Nat) => suc(ih),
      zero, t)
  proc pLeafP(): PTree[Nat, zero] = pLeaf[Nat]
  proc mkP(k: Pi(xs: List[Nat], PTree[Nat, zero])):
      PTree[Nat, zero] = pFun[Nat](k)
  proc cntP(t: PTree[Nat, zero]): Nat =
    pTreeElim[Nat, lam(i: Nat) => lam(v: PTree[Nat, i]) => Nat](
      zero,
      lam(k: Pi(xs: List[Nat], PTree[Nat, zero])) =>
        lam(ih: Pi(xs: List[Nat], Nat)) => suc(ih(noNats2)),
      lam(k: Pi(x: Nat, PTree[Nat, zero])) =>
        lam(ih: Pi(x: Nat, Nat)) => suc(ih(zero)),
      zero, t)

let cFun = proc(xs: seq[int]): auto {.closure.} = cLeafP()
doAssert cntC(mkC(some(cFun))) == 1
doAssert cntC(mkCList(@[cFun])) == 1
let mFunH = proc(xs: seq[int]): auto {.closure.} = mkPat(mLeafP())
doAssert cntM(mkM(mFunH)) == 2
let pFunH = proc(xs: seq[int]): auto {.closure.} = pLeafP()
doAssert cntP(mkP(pFunH)) == 1

# Mapped datatype domain (declared before the family).
eponymBlock:
  import "fixtures/runtime_ho_tele_more.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(Sized)
  runtimeIndexedFamily(RTree)
  requireCompiled()
  proc rLeafP(): RTree[zero] = rLeaf
  proc mkSizedP(n: Nat, xs: List[Nat]): Sized = mkSized(n, xs)
  proc mkR(k: Pi(r: Sized, RTree[zero])): RTree[zero] = rRec(k)
  proc cntR(t: RTree[zero]): Nat =
    rTreeElim(lam(i: Nat) => lam(v: RTree[i]) => Nat, zero,
      lam(k: Pi(r: Sized, RTree[zero])) =>
        lam(ih: Pi(r: Sized, Nat)) =>
          suc(ih(mkSizedP(zero, noNats2))),
      zero, t)

let rFun = proc(r: typeof(mkSizedP(0, newSeq[int]()))): auto
    {.closure.} = rLeafP()
doAssert cntR(mkR(rFun)) == 1

# Record domain.
type SizedHost = object
  length: int
  values: seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  record(SizedRec):
    field(length, Nat)
    field(values, List Nat)
  runtimeType(SizedRec, SizedHost)
  data(RecTree, Nat -> Univ):
    proc recLeaf(): RecTree[zero]
    proc recFun(k: Pi(r: SizedRec, RecTree[zero])): RecTree[zero]
  runtimeIndexedFamily(RecTree)
  requireCompiled()
  proc recLeafP(): RecTree[zero] = recLeaf
  proc mkRec(k: Pi(r: SizedRec, RecTree[zero])): RecTree[zero] =
    recFun(k)
  proc cntRec(t: RecTree[zero]): Nat =
    recTreeElim(lam(i: Nat) => lam(v: RecTree[i]) => Nat, zero,
      lam(k: Pi(r: SizedRec, RecTree[zero])) =>
        lam(ih: Pi(r: SizedRec, Nat)) => suc(zero),
      zero, t)

let recFunH = proc(r: SizedHost): auto {.closure.} = recLeafP()
doAssert cntRec(mkRec(recFunH)) == 1
