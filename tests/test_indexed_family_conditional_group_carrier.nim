## Indexed-family closure (#867), remainder bundle:
##
## - A mutual group whose cross-family child index is conditional
##   on a Bool constructor argument (`GCount (ifThenElse b (suc n)
##   n)`) constructs, folds, crosses typed/direct boundaries and
##   the Value codec, and wrong-index values reject. The
##   descriptor admitted the shape; it was untested in a group.
## - The node carrier has a spellable name: `runtimeIndexedFamily`
##   and `runtimeIndexedFamilyGroup` emit `<Family>RuntimeNode`
##   (generic over the parameters for a parameterized family), so
##   a host record field carrying a family node no longer needs
##   `typeof` on a constructor result. Redeclaring the family in
##   a later block does not collide.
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

# Value codec for the conditional group.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_mutual_conditional_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Gate, GCount)
  proc passGateV(b: Bool, v: Gate[b]): Gate[b] = v
  runtimeValue(passGateV)

eponymBlock:
  import "fixtures/runtime_mutual_conditional_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Gate, GCount)
  requireCompiled()
  proc mkLeaf(): GCount[zero] = gLeaf
  proc mkGateT(): Gate[true] = gateCount(true, zero, gSuc(zero, gLeaf))
  proc mkGateF(): Gate[false] = gateCount(false, zero, gLeaf)
  proc mkGateOff(): Gate[false] = gateOff
  proc passGate(b: Bool, v: Gate[b]): Gate[b] = v
  proc passGateTrue(v: Gate[true]): Gate[true] = v
  proc gateScore(b: Bool, v: Gate[b]): Nat =
    gateElim (lam(i: Nat) => lam(node: GCount[i]) => Nat) (lam(i: Bool) => lam(node: Gate[i]) => Nat) zero (lam(k: Bool) => lam(n: Nat) => lam(c: GCount[(ifThenElse k (suc n) n)]) => lam(ih: Nat) => suc(ih)) zero (lam(n: Nat) => lam(c: GCount[n]) => lam(ih: Nat) => suc(ih)) b v

doAssert runtimeIndexedFamilyIndex(passGate(true, mkGateT())) == 1
doAssert runtimeIndexedFamilyIndex(passGate(false, mkGateF())) == 0
doAssert gateScore(true, mkGateT()) == 2
doAssert gateScore(false, mkGateF()) == 1
doAssert gateScore(false, mkGateOff()) == 0
expectReject("typed conditional-group wrong index",
  proc() = discard passGate(false, mkGateT()))
expectReject("direct conditional-group wrong index",
  proc() = discard eponymCompiledRepr_passGateTrue(mkGateF()))
doAssert runtimeIndexedFamilyIndex(passGateV(true, mkGateT())) == 1
expectReject("codec conditional-group wrong index",
  proc() = discard passGateV(false, mkGateT()))

# Group carrier aliases name the shared node type.
var gateNode: GateRuntimeNode = mkGateT()
var countNode: GCountRuntimeNode = mkLeaf()
doAssert runtimeIndexedFamilyIndex(gateNode) == 1
doAssert runtimeIndexedFamilyIndex(countNode) == 0

# Single-family carrier alias in a host record field, with no
# `typeof` workaround; redeclaring the family in the record block
# (and again below) must not collide with the first alias.
eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkOff(): Flag[false] = flagOff

type
  Holder = object
    flag: Option[FlagRuntimeNode]
    n: int

eponymBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Flag)
  record(HolderRec):
    field(flag, Option[Flag[true]])
    field(n, Nat)
  runtimeType(HolderRec, Holder)
  requireCompiled()
  proc passHolder(h: HolderRec): HolderRec = h

doAssert passHolder(Holder(flag: some(mkOn(1)), n: 3)).n == 3
expectReject("record field wrong index via carrier alias",
  proc() = discard passHolder(Holder(flag: some(mkOff()), n: 3)))

# Parameterized family: the alias is generic over the parameter
# carrier, so each instantiation spells its own node type.
eponymBlock:
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(PFam)
  requireCompiled()
  proc mkPNode(): PFam[Nat, 1] = pNode[Nat](0, 7, pEmpty[Nat])
  proc passP(n: Nat, v: PFam[Nat, n]): PFam[Nat, n] = v

var pNodeValue: PFamRuntimeNode[int] = mkPNode()
doAssert runtimeIndexedFamilyIndex(passP(1, pNodeValue)) == 1
expectReject("parameterized carrier wrong index",
  proc() = discard passP(0, pNodeValue))
