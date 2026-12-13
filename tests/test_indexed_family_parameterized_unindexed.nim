## Parameterized unindexed families and parameterized mutual-group
## members (#867): `PTree : Univ -> Univ` and the mutual pair
## `GA`/`GB : Univ -> Nat -> Univ` sharing one uniform parameter
## telescope admit compositionally through the shared plan. The
## declared layout is a template -- payload fields spell the
## parameter placeholder, substituted with the instantiation's host
## carrier at every use site -- so `PTree[Nat]` and `PTree[Bool]`
## are distinct node layouts, the unindexed node stores the fixed
## index 0, and payload scalar domains validate against the
## instantiation at typed, direct, container, dependent-Sigma,
## callback, and Value-codec boundaries. Construction and the
## eliminator folds (single and mutual-group) compose. Before this
## slice the declaration rejected parameterized unindexed families
## and the elaborator rejected parameterized mutual groups.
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
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_parameterized_unindexed.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(PTree)
  requireCompiled()
  proc mkLeaf(): PTree[Nat] = pLeaf[Nat]
  proc mkNode(x: Nat): PTree[Nat] = pNode[Nat](x, 0, pLeaf[Nat])
  proc mkWrap(n: Nat, xs: Vec[Nat, n]): PTree[Nat] =
    pWrap[Nat](n, xs, pLeaf[Nat])
  proc passTree(v: PTree[Nat]): PTree[Nat] = v
  proc passTreeB(v: PTree[Bool]): PTree[Bool] = v
  proc mkNodeB(b: Bool): PTree[Bool] = pNode[Bool](b, 0, pLeaf[Bool])
  proc passOpt(v: Option[PTree[Nat]]): Option[PTree[Nat]] = v
  proc passDep(v: Sig(n: Nat, PTree[Nat])): Sig(n: Nat, PTree[Nat]) = v
  proc applyCb(f: PTree[Nat] -> Nat, v: PTree[Nat]): Nat = f(v)
  proc genericPass[A: Univ](v: PTree[A]): PTree[A] = v
  proc treeScore(v: PTree[Nat]): Nat =
    pTreeElim[Nat, lam(v: PTree[Nat]) => Nat](
      zero,
      lam(x: Nat) => lam(n: Nat) => lam(child: PTree[Nat]) =>
        lam(ih: Nat) => suc(ih),
      lam(n: Nat) => lam(xs: Vec[Nat, n]) => lam(child: PTree[Nat]) =>
        lam(ih: Nat) => suc(ih),
      v)

doAssert runtimeIndexedFamilyIndex(passTree(mkNode(3))) == 0
doAssert runtimeIndexedFamilyIndex(passTree(mkWrap(2, @[1, 2]))) == 0
doAssert treeScore(mkNode(3)) == 1
doAssert treeScore(mkLeaf()) == 0
doAssert runtimeIndexedFamilyIndex(passTreeB(mkNodeB(true))) == 0
doAssert passOpt(some(mkNode(1))).isSome
doAssert passDep((1, mkNode(2)))[0] == 1
doAssert applyCb(proc(v: auto): int = 7, mkNode(1)) == 7
doAssert runtimeIndexedFamilyIndex(genericPass(mkNode(9))) == 0

# Payload scalar domain validates against the instantiation: a
# forged node carrying a negative Nat payload rejects at both
# boundaries even though its stored index is the fixed 0.
var forgedPayload = runtimeIndexedFamilyPayload(mkNode(1))
forgedPayload.b.a.field0 = -5
let forged = initRuntimeIndexedFamilyWithChildIndices(1, 0, forgedPayload,
  @[-1, 0], @[0], mkLeaf())
expectReject("negative Nat payload typed", proc() = discard passTree(forged))
expectReject("negative Nat payload direct",
  proc() = discard eponymCompiledRepr_passTree(forged))
expectReject("negative Nat payload Option",
  proc() = discard passOpt(some(forged)))
expectReject("negative Nat payload callback",
  proc() = discard applyCb(proc(v: auto): int = 7, forged))

# Parameterized mutual group: shared telescope, cross-family
# children, both family eliminators, wrong-index rejection.
eponymBlock:
  import "fixtures/runtime_indexed_family_parameterized_unindexed.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc mkGA0(): GA[Nat, 0] = gaLeaf[Nat]
  proc mkGB0(): GB[Nat, 0] = gbLeaf[Nat]
  proc mkGA1(x: Nat): GA[Nat, 1] = gaNode[Nat](0, x, gbLeaf[Nat])
  proc mkGB1(x: Nat): GB[Nat, 1] = gbNode[Nat](0, x, gaLeaf[Nat])
  proc mkGA2(x: Nat, y: Nat): GA[Nat, 2] =
    gaNode[Nat](1, x, gbNode[Nat](0, y, gaLeaf[Nat]))
  proc passGA1(v: GA[Nat, 1]): GA[Nat, 1] = v
  proc passGB1(v: GB[Nat, 1]): GB[Nat, 1] = v
  proc gaScore(n: Nat, v: GA[Nat, n]): Nat =
    gAElim[Nat, lam(i: Nat) => lam(v: GA[Nat, i]) => Nat,
      lam(i: Nat) => lam(v: GB[Nat, i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: GB[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: GA[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      n, v)
  proc gbScore(n: Nat, v: GB[Nat, n]): Nat =
    gBElim[Nat, lam(i: Nat) => lam(v: GA[Nat, i]) => Nat,
      lam(i: Nat) => lam(v: GB[Nat, i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: GB[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: GA[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      n, v)

doAssert runtimeIndexedFamilyIndex(passGA1(mkGA1(3))) == 1
doAssert runtimeIndexedFamilyIndex(passGB1(mkGB1(3))) == 1
doAssert gaScore(2, mkGA2(3, 4)) == 2
doAssert gbScore(1, mkGB1(3)) == 1
expectReject("group typed wrong index", proc() = discard passGA1(mkGA0()))
expectReject("group direct wrong index",
  proc() = discard eponymCompiledRepr_passGA1(mkGA0()))
expectReject("group typed wrong family index",
  proc() = discard passGB1(mkGB0()))

# Forged group payload: negative Nat payload at the correct index
# rejects at both boundaries.
var forgedGroupPayload = runtimeIndexedFamilyPayload(mkGA1(1))
forgedGroupPayload.b.a.field0 = -5
let forgedGroup = initRuntimeIndexedFamilyGroupNode(0, 1, 1,
  forgedGroupPayload, @[0, -1], @[1], @[0], mkGB0())
expectReject("group negative Nat payload typed",
  proc() = discard passGA1(forgedGroup))
expectReject("group negative Nat payload direct",
  proc() = discard eponymCompiledRepr_passGA1(forgedGroup))

# Value codec round-trips at concrete instantiations, both shapes.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_parameterized_unindexed.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(PTree)
  proc passTreeV(v: PTree[Nat]): PTree[Nat] = v
  runtimeValue(passTreeV)

doAssert runtimeIndexedFamilyIndex(passTreeV(mkNode(6))) == 0
expectReject("codec negative Nat payload",
  proc() = discard passTreeV(forged))

eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_parameterized_unindexed.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  proc passGA1V(v: GA[Nat, 1]): GA[Nat, 1] = v
  runtimeValue(passGA1V)

doAssert runtimeIndexedFamilyIndex(passGA1V(mkGA1(6))) == 1
expectReject("group codec wrong index", proc() = discard passGA1V(mkGA0()))
expectReject("group codec negative Nat payload",
  proc() = discard passGA1V(forgedGroup))

echo "test_indexed_family_parameterized_unindexed: boundary checks passed"
