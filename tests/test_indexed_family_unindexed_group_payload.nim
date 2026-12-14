## Indexed-family closure (#867): unindexed mutual-group members
## and parameterized unindexed families as constructor payloads.
##
## Before this slice `mutual data` required every member to be
## Nat- or Bool-indexed, so a group mixing an indexed member with
## an unindexed one could not be declared, and a concrete
## parameterized-unindexed payload (`PTree Nat` inside another
## family) leaked the layout template's parameter placeholder into
## generated code. External family payloads were also trusted at
## the boundary: a forged payload node (negative scalar, wrong
## index) inside an outer node crossed unchecked. Now the mixed
## group shares one descriptor (the unindexed member stores the
## fixed index 0; its eliminator and motive bind no index), the
## payload layout substitutes per instantiation, and both boundary
## validators plus the Value codec recurse into external payload
## nodes -- indexed, unindexed, or parameterized either way --
## evaluating the payload index from the outer constructor's
## stored scalar binders.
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

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_unindexed_group.ep"
  import "fixtures/runtime_indexed_family_payload.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(MA, MB)
  runtimeIndexedFamily(PTree)
  runtimeIndexedFamily(Outer)
  runtimeIndexedFamily(OuterU)
  runtimeIndexedFamily(Flag)
  runtimeIndexedFamily(HolderI)
  runtimeIndexedFamily(VFam)
  runtimeIndexedFamily(CFam)
  proc passMBV(v: MB): MB = v
  proc passMA1V(v: MA[1]): MA[1] = v
  proc passOuterV(v: Outer[1]): Outer[1] = v
  proc passOuterUV(v: OuterU): OuterU = v
  proc passHolderIV(v: HolderI[1]): HolderI[1] = v
  proc passCFamV(v: CFam): CFam = v
  runtimeValue(passMBV)
  runtimeValue(passMA1V)
  runtimeValue(passOuterV)
  runtimeValue(passOuterUV)
  runtimeValue(passHolderIV)
  runtimeValue(passCFamV)

eponymBlock:
  import "../lib/list.ep"
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_unindexed_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamilyGroup(MA, MB)
  requireCompiled()
  # Mixed Nat-indexed/unindexed group.
  proc mkMA0(): MA[0] = maLeaf
  proc mkMA1(x: Nat): MA[1] = maNode(0, x, mbLeaf)
  proc mkMB1(): MB = mbNode(1, maNode(0, 7, mbLeaf))
  proc passMA1(v: MA[1]): MA[1] = v
  proc passMB(v: MB): MB = v
  proc scoreA(n: Nat, v: MA[n]): Nat =
    mAElim[lam(i: Nat) => lam(v: MA[i]) => Nat,
           lam(v: MB) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: MB) => lam(ih: Nat) =>
        suc(add(x, ih)),
      zero,
      lam(n: Nat) => lam(child: MA[n]) => lam(ih: Nat) => suc(ih),
      n, v)
  proc scoreB(v: MB): Nat =
    mBElim[lam(i: Nat) => lam(v: MA[i]) => Nat,
           lam(v: MB) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: MB) => lam(ih: Nat) =>
        suc(add(x, ih)),
      zero,
      lam(n: Nat) => lam(child: MA[n]) => lam(ih: Nat) => suc(ih),
      v)
  proc passListMB(v: List[MB]): List[MB] = v
  proc passOptMB(v: Option[MB]): Option[MB] = v
  proc applyCbMB(f: MB -> Nat, v: MB): Nat = f(v)
eponymBlock:
  import "fixtures/runtime_indexed_family_unindexed_group_parameterized.ep"
  import "fixtures/runtime_indexed_family_unindexed_group_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(PA, PB)
  runtimeIndexedFamilyGroup(BA, BB)
  requireCompiled()
  # Parameterized mixed group.
  proc mkPB(): PB[Nat] = pbNode[Nat](1, paNode[Nat](0, 5, pbLeaf[Nat]))
  proc passPB(v: PB[Nat]): PB[Nat] = v
  proc scorePB(v: PB[Nat]): Nat =
    pBElim[Nat, lam(i: Nat) => lam(v: PA[Nat, i]) => Nat,
           lam(v: PB[Nat]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: PB[Nat]) => lam(ih: Nat) =>
        suc(add(x, ih)),
      zero,
      lam(n: Nat) => lam(child: PA[Nat, n]) => lam(ih: Nat) => suc(ih),
      v)
  # Bool-indexed/unindexed group.
  proc mkBB(): BB = bbNode(true, baNode(true, bbLeaf))
  proc passBB(v: BB): BB = v
  proc scoreBB(v: BB): Nat =
    bBElim[lam(i: Bool) => lam(v: BA[i]) => Nat,
           lam(v: BB) => Nat](
      suc(zero),
      lam(b: Bool) => lam(child: BB) => lam(ih: Nat) => suc(ih),
      zero,
      lam(b: Bool) => lam(child: BA[b]) => lam(ih: Nat) => suc(ih),
      v)
eponymBlock:
  import "../lib/list.ep"
  import "fixtures/runtime_indexed_family_payload.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeIndexedFamily(PTree)
  runtimeIndexedFamily(Outer)
  runtimeIndexedFamily(OuterU)
  runtimeIndexedFamily(OuterP)
  runtimeIndexedFamily(Flag)
  runtimeIndexedFamily(HolderI)
  runtimeIndexedFamily(VFam)
  runtimeIndexedFamily(CFam)
  requireCompiled()
  # Parameterized unindexed payload, concrete and uniform.
  proc mkTree(x: Nat): PTree[Nat] = pNode[Nat](x, pLeaf[Nat])
  proc mkOuter0(): Outer[0] = oLeaf
  proc mkOuter1(x: Nat): Outer[1] = oWrap(0, pNode[Nat](x, pLeaf[Nat]),
    oLeaf)
  proc passOuter1(v: Outer[1]): Outer[1] = v
  proc outerScore(n: Nat, v: Outer[n]): Nat =
    outerElim[lam(i: Nat) => lam(v: Outer[i]) => Nat](
      zero,
      lam(n: Nat) => lam(t: PTree[Nat]) => lam(child: Outer[n]) =>
        lam(ih: Nat) => suc(ih),
      n, v)
  proc mkOuterU(): OuterU = ouWrap(pNode[Bool](true, pLeaf[Bool]), ouLeaf)
  proc passOuterU(v: OuterU): OuterU = v
  proc mkOuterP(x: Nat): OuterP[Nat, 1] =
    opWrap[Nat](0, pNode[Nat](x, pLeaf[Nat]), opLeaf[Nat])
  proc passOuterP(v: OuterP[Nat, 1]): OuterP[Nat, 1] = v
  proc passListOuter(v: List[Outer[1]]): List[Outer[1]] = v
  # External indexed payload at a Bool binder index.
  proc mkFlagOff(): Flag[false] = flagOff
  proc mkHolderI0(): HolderI[0] = hiLeaf
  proc mkHolderI(x: Nat): HolderI[1] = hiWrap(0, true, flagOn(x), hiLeaf)
  proc passHolderI(v: HolderI[1]): HolderI[1] = v
  # External indexed payload inside a parameter-free unindexed
  # family (typed and codec boundaries validate the payload node;
  # the direct entry keeps the opaque transport such families have
  # always had).
  proc mkV0(): VFam[0] = vLeaf
  proc mkV1(x: Nat): VFam[1] = vNode(0, x, vLeaf)
  proc mkC0(): CFam = cLeaf
  proc mkC(x: Nat): CFam = cWrap(1, vNode(0, x, vLeaf), cLeaf)
  proc passC(v: CFam): CFam = v

# Mixed group: construction, pass, both folds, containers, callback.
doAssert runtimeIndexedFamilyIndex(passMA1(mkMA1(3))) == 1
doAssert runtimeIndexedFamilyIndex(passMB(mkMB1())) == 0
doAssert scoreA(1, mkMA1(3)) == 4
doAssert scoreB(mkMB1()) == 9
doAssert passListMB(@[mkMB1()]).len == 1
doAssert passOptMB(some(mkMB1())).isSome
doAssert applyCbMB(proc(v: auto): int = 7, mkMB1()) == 7
doAssert runtimeIndexedFamilyIndex(passMBV(mkMB1())) == 0
doAssert runtimeIndexedFamilyIndex(passMA1V(mkMA1(3))) == 1

# Forged group nodes: wrong family tag and nonzero stored index on
# the unindexed member reject at typed, direct, and codec
# boundaries.
let forgedTag = cast[typeof(mkMB1())](mkMA1(3))
expectReject("wrong tag typed", proc() = discard passMB(forgedTag))
expectReject("wrong tag direct",
  proc() = discard eponymCompiledRepr_passMB(forgedTag))
expectReject("wrong tag codec", proc() = discard passMBV(forgedTag))
var mbPayload = runtimeIndexedFamilyPayload(mkMB1())
let forgedIndex = initRuntimeIndexedFamilyGroupNode(1, 3, 5, mbPayload,
  @[1, -1], @[0], @[0], mkMA0())
expectReject("nonzero index typed", proc() = discard passMB(forgedIndex))
expectReject("nonzero index direct",
  proc() = discard eponymCompiledRepr_passMB(forgedIndex))
expectReject("nonzero index codec", proc() = discard passMBV(forgedIndex))

# Parameterized and Bool mixed groups fold through both members.
doAssert scorePB(passPB(mkPB())) == 7
doAssert scoreBB(passBB(mkBB())) == 2

# Parameterized unindexed payload: concrete, unindexed-outer, and
# uniform shapes construct, pass, fold, and round-trip the codec.
doAssert outerScore(1, mkOuter1(3)) == 1
doAssert runtimeIndexedFamilyIndex(passOuter1(mkOuter1(3))) == 1
doAssert runtimeIndexedFamilyIndex(passOuterV(mkOuter1(3))) == 1
doAssert runtimeIndexedFamilyIndex(passOuterU(mkOuterU())) == 0
doAssert runtimeIndexedFamilyIndex(passOuterUV(mkOuterU())) == 0
doAssert runtimeIndexedFamilyIndex(passOuterP(mkOuterP(3))) == 1
doAssert passListOuter(@[mkOuter1(3)]).len == 1

# A forged negative scalar inside the payload tree rejects at
# typed, direct, container, and codec boundaries.
var treePayload = runtimeIndexedFamilyPayload(mkTree(1))
treePayload.b.field0 = -5
let forgedTree = initRuntimeIndexedFamilyWithChildIndices(1, 0,
  treePayload, @[0], @[0], mkTree(0))
var outerPayload = runtimeIndexedFamilyPayload(mkOuter1(1))
outerPayload.b.field1 = forgedTree
let forgedOuter = initRuntimeIndexedFamilyWithChildIndices(1, 1,
  outerPayload, @[0, -1, -1], @[0], mkOuter0())
expectReject("forged payload typed",
  proc() = discard passOuter1(forgedOuter))
expectReject("forged payload direct",
  proc() = discard eponymCompiledRepr_passOuter1(forgedOuter))
expectReject("forged payload container",
  proc() = discard passListOuter(@[forgedOuter]))
expectReject("forged payload codec",
  proc() = discard passOuterV(forgedOuter))

# A wrong-index external payload at a Bool binder index rejects at
# typed, direct, and codec boundaries.
var holderPayload = runtimeIndexedFamilyPayload(mkHolderI(1))
holderPayload.b.field2 = mkFlagOff()
let forgedHolder = initRuntimeIndexedFamilyWithChildIndices(1, 1,
  holderPayload, @[0, 1, -1, -1], @[0], mkHolderI0())
doAssert runtimeIndexedFamilyIndex(passHolderI(mkHolderI(3))) == 1
doAssert runtimeIndexedFamilyIndex(passHolderIV(mkHolderI(3))) == 1
expectReject("wrong-index payload typed",
  proc() = discard passHolderI(forgedHolder))
expectReject("wrong-index payload direct",
  proc() = discard eponymCompiledRepr_passHolderI(forgedHolder))
expectReject("wrong-index payload codec",
  proc() = discard passHolderIV(forgedHolder))

# A forged negative scalar inside an external indexed payload of a
# parameter-free unindexed family rejects at typed and codec
# boundaries.
var vPayload = runtimeIndexedFamilyPayload(mkV1(1))
vPayload.b.field1 = -5
let forgedV = initRuntimeIndexedFamilyWithChildIndices(1, 1, vPayload,
  @[0, -1, -1], @[0], mkV0())
var cPayload = runtimeIndexedFamilyPayload(mkC(1))
cPayload.b.field0 = forgedV
let forgedC = initRuntimeIndexedFamilyWithChildIndices(1, 0, cPayload,
  @[1, -1, -1], @[0], mkC0())
doAssert runtimeIndexedFamilyIndex(passC(mkC(3))) == 0
doAssert runtimeIndexedFamilyIndex(passCFamV(mkC(3))) == 0
expectReject("forged external payload typed",
  proc() = discard passC(forgedC))
expectReject("forged external payload codec",
  proc() = discard passCFamV(forgedC))

echo "indexed-family unindexed group and payload ok"
