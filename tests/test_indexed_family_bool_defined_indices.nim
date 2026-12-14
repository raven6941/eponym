## Indexed-family closure (#867): Bool defined-function descriptor
## indices.
##
## Before this slice a constructor at `BFlag (negB b)`,
## `BFlag (isZero n)`, or `NFam (toNat b)` rejected at the
## `runtimeIndexedFamily` declaration: only Nat-argument/Nat-result
## defined functions classified (#908). The descriptor now records
## each argument's and the result's Nat/Bool kind, and every
## evaluation site -- construction, typed guard, direct validator,
## eliminator child matching, Value codec -- calls the callee's
## compiled representation proc over the canonical 0/1 carrier,
## enforcing canonicality on Bool results. Signature indices
## `BFlag[negB(b)]` / `NFam[toNat(b)]` lower through the same
## compiled proc at the typed boundary.
import std/options
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_bool_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(BFlag)
  runtimeIndexedFamily(NFam)
  proc passNegV(b: Bool, v: BFlag[negB(b)]): BFlag[negB(b)] = v
  proc passToNatV(b: Bool, v: NFam[toNat(b)]): NFam[toNat(b)] = v
  runtimeValue(passNegV)
  runtimeValue(passToNatV)

eponymBlock:
  import "fixtures/runtime_indexed_family_bool_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamily(BFlag)
  runtimeIndexedFamily(NFam)
  requireCompiled()
  proc mkLeaf(b: Bool): BFlag[negB(b)] = bfLeaf(b)
  proc mkWrap(b: Bool, c: BFlag[negB(b)]): BFlag[b] = bfWrap(b, c)
  proc mkZero(n: Nat): BFlag[isZero(n)] = bfZero(n)
  proc mkBoth(a: Bool, b: Bool): BFlag[bothB(a, b)] = bfBoth(a, b)
  proc mkNLeaf(b: Bool): NFam[toNat(b)] = nfLeaf(b)
  proc mkNVec(b: Bool, xs: Vec[Nat, toNat(b)]): NFam[toNat(b)] =
    nfVec(b, xs)
  proc passNeg(b: Bool, v: BFlag[negB(b)]): BFlag[negB(b)] = v
  proc passZero(n: Nat, v: BFlag[isZero(n)]): BFlag[isZero(n)] = v
  proc passToNat(b: Bool, v: NFam[toNat(b)]): NFam[toNat(b)] = v
  proc passOptionNeg(b: Bool, v: Option[BFlag[negB(b)]]):
      Option[BFlag[negB(b)]] = v
  proc bScore(b: Bool, v: BFlag[b]): Nat =
    bFlagElim (lam(i: Bool) => lam(node: BFlag[i]) => Nat) (lam(x: Bool) => toNat(x)) (lam(x: Bool) => lam(child: BFlag[negB(x)]) => lam(ih: Nat) => suc(ih)) (lam(k: Nat) => toNat(isZero(k))) (lam(a: Bool) => lam(c: Bool) => add(toNat(a), toNat(c))) b v

doAssert runtimeIndexedFamilyIndex(mkLeaf(true)) == 0
doAssert runtimeIndexedFamilyIndex(mkLeaf(false)) == 1
doAssert runtimeIndexedFamilyIndex(mkWrap(true, mkLeaf(true))) == 1
doAssert runtimeIndexedFamilyIndex(mkZero(0)) == 1
doAssert runtimeIndexedFamilyIndex(mkZero(3)) == 0
doAssert runtimeIndexedFamilyIndex(mkBoth(true, false)) == 0
doAssert runtimeIndexedFamilyIndex(mkBoth(true, true)) == 1
doAssert runtimeIndexedFamilyIndex(mkNLeaf(true)) == 1
doAssert runtimeIndexedFamilyIndex(mkNLeaf(false)) == 0
doAssert runtimeIndexedFamilyIndex(mkNVec(true, @[7])) == 1
doAssert runtimeIndexedFamilyIndex(passNeg(true, mkLeaf(true))) == 0
doAssert runtimeIndexedFamilyIndex(passZero(0, mkZero(0))) == 1
doAssert runtimeIndexedFamilyIndex(passToNat(false, mkNLeaf(false))) == 0
doAssert runtimeIndexedFamilyIndex(
  passOptionNeg(false, some(mkLeaf(false))).get) == 1
doAssert bScore(false, mkLeaf(true)) == 1
doAssert bScore(true, mkWrap(true, mkLeaf(true))) == 2
doAssert bScore(true, mkZero(0)) == 1
doAssert bScore(false, mkZero(3)) == 0

# Wrong index at the typed boundary rejects, for each argument /
# result kind combination.
var rejected = false
try:
  discard passNeg(false, mkLeaf(true))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passZero(3, mkZero(0))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passToNat(true, mkNLeaf(false))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passOptionNeg(true, some(mkLeaf(false)))
except ValueError:
  rejected = true
doAssert rejected
# Wrong index at the direct entry rejects: the descriptor walk
# evaluates the defined function through the compiled proc there
# too, and a noncanonical Bool binder cannot become an index.
rejected = false
try:
  discard eponymCompiledRepr_bScore(true, mkLeaf(true))
except ValueError:
  rejected = true
doAssert rejected

# Value codec: round trip preserves the computed index; a
# wrong-index value rejects through the descriptor validator.
doAssert runtimeIndexedFamilyIndex(passNegV(true, mkLeaf(true))) == 0
doAssert runtimeIndexedFamilyIndex(passToNatV(true, mkNLeaf(true))) == 1
rejected = false
try:
  discard passNegV(false, mkLeaf(true))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passToNatV(false, mkNLeaf(true))
except ValueError:
  rejected = true
doAssert rejected

# Mutual group: a cross-family child at a Bool defined-function
# index classifies in the group descriptor and validates.
eponymBlock:
  import "fixtures/runtime_indexed_family_bool_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(BFlag, GFlag)
  requireCompiled()
  proc mkGWrap(b: Bool, c: BFlag[negB(b)]): GFlag[b] = gfWrap(b, c)
  proc mkBLeafG(b: Bool): BFlag[negB(b)] = bfLeaf(b)
  proc passG(b: Bool, v: GFlag[b]): GFlag[b] = v

doAssert runtimeIndexedFamilyIndex(mkGWrap(true, mkBLeafG(true))) == 1
doAssert runtimeIndexedFamilyIndex(passG(true, mkGWrap(true, mkBLeafG(true)))) == 1
rejected = false
try:
  discard passG(false, mkGWrap(true, mkBLeafG(true)))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family Bool defined-function indices ok"
