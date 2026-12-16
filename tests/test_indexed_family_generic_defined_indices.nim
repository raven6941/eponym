## Generic defined-function descriptor indices (#581 Gate 3).
##
## Before this slice a constructor at `GFam (gDbl Nat n)` rejected
## at the `runtimeIndexedFamily` declaration: the descriptor
## classifier admitted only plain Nat/Bool callee telescopes,
## even though signature-side generic helpers already evaluated
## through their compiled representation proc. The descriptor now
## records the callee telescope -- Univ binders are
## instantiations, erased binders drop out, and a binder typed by
## a Univ parameter takes its Nat/Bool kind from the
## instantiation -- and every evaluation site calls the compiled
## proc with the value arguments only. Payload-typed index
## arguments (`length Nat xs`) admit in
## test_indexed_family_payload_indices; a compound payload
## argument still fails closed by name at the declaration
## (error-path fixture).
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness
# that still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_generic_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(GFam)
  proc passGV(n: Nat, v: GFam[gDbl[Nat](n)]): GFam[gDbl[Nat](n)] = v
  runtimeValue(passGV)

eponymBlock:
  import "fixtures/runtime_indexed_family_generic_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(GFam)
  runtimeIndexedFamily(GFlag)
  requireCompiled()
  proc mkLeaf(n: Nat): GFam[gDbl[Nat](n)] = gLeaf(n)
  proc mkId(n: Nat): GFam[idNat[Nat](n)] = gId(n)
  proc mkWrap(n: Nat, c: GFam[gDbl[Nat](n)]):
      GFam[suc(gDbl[Nat](n))] = gWrap(n, c)
  proc mkVec(n: Nat, xs: Vec[Nat, gDbl[Nat](n)]):
      GFam[idNat[Nat](gDbl[Nat](n))] = gVec(n, xs)
  proc mkQ(n: Nat): GFam[gQ0[Nat](0, n)] = gQ(n)
  proc passG(n: Nat, v: GFam[gDbl[Nat](n)]): GFam[gDbl[Nat](n)] = v
  # Signature mentions no descriptor callee: boundary validation
  # still evaluates the descriptor through the seeded generic
  # callees, which must compile before this definition.
  proc passAnyG(n: Nat, v: GFam[n]): GFam[n] = v
  proc mkFlag(n: Nat): GFlag[gIsZero[Nat](n)] = gfLeaf(n)
  proc mkFlagId(b: Bool): GFlag[idNat[Bool](b)] = gfId(b)
  proc passFlag(n: Nat, v: GFlag[gIsZero[Nat](n)]):
      GFlag[gIsZero[Nat](n)] = v
  proc passAnyFlag(b: Bool, v: GFlag[b]): GFlag[b] = v
  proc gScore(n: Nat, v: GFam[n]): Nat =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Nat) (lam(k: Nat) => add(k, k)) (lam(k: Nat) => k) (lam(k: Nat) => lam(child: GFam[gDbl[Nat](k)]) => lam(ih: Nat) => suc(ih)) (lam(k: Nat) => lam(xs: Vec Nat (gDbl Nat k)) => add(k, k)) (lam(k: Nat) => add(k, k)) n v

doAssert runtimeIndexedFamilyIndex(mkLeaf(3)) == 6
doAssert runtimeIndexedFamilyIndex(mkId(5)) == 5
doAssert runtimeIndexedFamilyIndex(mkWrap(3, mkLeaf(3))) == 7
doAssert runtimeIndexedFamilyIndex(mkVec(2, @[1, 2, 3, 4])) == 4
doAssert runtimeIndexedFamilyIndex(mkQ(3)) == 6
doAssert runtimeIndexedFamilyIndex(passG(3, mkLeaf(3))) == 6
doAssert runtimeIndexedFamilyIndex(passAnyG(6, mkLeaf(3))) == 6
doAssert runtimeIndexedFamilyIndex(mkFlag(0)) == 1
doAssert runtimeIndexedFamilyIndex(mkFlag(2)) == 0
doAssert runtimeIndexedFamilyIndex(mkFlagId(true)) == 1
doAssert runtimeIndexedFamilyIndex(passFlag(0, mkFlag(0))) == 1
doAssert runtimeIndexedFamilyIndex(passAnyFlag(true, mkFlag(0))) == 1
doAssert gScore(6, mkLeaf(3)) == 6
doAssert gScore(7, mkWrap(3, mkLeaf(3))) == 7

# Wrong index rejects at typed, direct, and codec boundaries.
var rejected = false
try:
  discard passG(4, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passAnyG(7, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard gScore(7, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passFlag(1, mkFlag(0))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passAnyFlag(false, mkFlag(0))
except ValueError:
  rejected = true
doAssert rejected
doAssert runtimeIndexedFamilyIndex(passGV(3, mkLeaf(3))) == 6
rejected = false
try:
  discard passGV(4, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family generic defined-function indices ok"
