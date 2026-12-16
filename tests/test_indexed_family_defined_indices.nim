## Indexed-family closure (#867): defined-function descriptor indices.
##
## Before this slice a constructor at `DFam (dbl n)` rejected at the
## `runtimeIndexedFamily` declaration, even though a signature index
## `Vec[Nat, dbl(n)]` already evaluated through the helper's
## compiled representation proc (#861). The descriptor now records
## the defined-function call and every evaluation site --
## construction, typed guard, direct validator, eliminator child
## matching, Value codec -- calls that same compiled proc, seeded
## into the block closure from the descriptor itself: in the
## bridge block below `dbl` is imported and no local definition
## calls it, so only the descriptor seeding compiles it there.
## Recursive and nested defined
## functions work; generic callees are covered by
## test_indexed_family_generic_defined_indices and payload-typed
## index arguments fail closed by name at the declaration
## (error-path fixture).
## Bool-argument/result callees are covered by
## test_indexed_family_bool_defined_indices.
import std/options
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers. `dbl` is mentioned only by
# the descriptor and the signature index here.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(DFam)
  proc passDblV(n: Nat, v: DFam[dbl(n)]): DFam[dbl(n)] = v
  runtimeValue(passDblV)

eponymBlock:
  import "fixtures/runtime_indexed_family_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamily(DFam)
  requireCompiled()
  proc mkLeaf(n: Nat): DFam[dbl(n)] = dLeaf(n)
  proc mkWrap(n: Nat, c: DFam[dbl(n)]): DFam[suc(dbl(n))] = dWrap(n, c)
  proc mkVec(n: Nat, xs: Vec[Nat, dbl(n)]): DFam[dbl(n)] = dVec(n, xs)
  proc mkQuad(n: Nat): DFam[quad(n)] = dQuad(n)
  proc mkRec(n: Nat): DFam[dblR(n)] = dRec(n)
  proc passDbl(n: Nat, v: DFam[dbl(n)]): DFam[dbl(n)] = v
  proc passOptionDbl(n: Nat, v: Option[DFam[dbl(n)]]):
      Option[DFam[dbl(n)]] = v
  proc dScore(n: Nat, v: DFam[n]): Nat =
    dFamElim (lam(i: Nat) => lam(node: DFam[i]) => Nat) (lam(k: Nat) => add(k, k)) (lam(k: Nat) => lam(child: DFam[dbl(k)]) => lam(ih: Nat) => suc(ih)) (lam(k: Nat) => lam(xs: Vec Nat (dbl k)) => add(k, k)) (lam(k: Nat) => quad(k)) (lam(k: Nat) => dblR(k)) n v

doAssert runtimeIndexedFamilyIndex(mkLeaf(3)) == 6
doAssert runtimeIndexedFamilyIndex(mkWrap(3, mkLeaf(3))) == 7
doAssert runtimeIndexedFamilyIndex(mkVec(2, @[1, 2, 3, 4])) == 4
doAssert runtimeIndexedFamilyIndex(mkQuad(3)) == 12
doAssert runtimeIndexedFamilyIndex(mkRec(4)) == 8
doAssert runtimeIndexedFamilyIndex(passDbl(3, mkLeaf(3))) == 6
doAssert runtimeIndexedFamilyIndex(
  passOptionDbl(3, some(mkLeaf(3))).get) == 6
doAssert dScore(6, mkLeaf(3)) == 6
doAssert dScore(7, mkWrap(3, mkLeaf(3))) == 7
doAssert dScore(12, mkQuad(3)) == 12
doAssert dScore(8, mkRec(4)) == 8

# Wrong index at the typed boundary rejects.
var rejected = false
try:
  discard passDbl(4, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passOptionDbl(4, some(mkLeaf(3)))
except ValueError:
  rejected = true
doAssert rejected
# Wrong index at the direct entry rejects: the descriptor walk
# evaluates `dbl` through the compiled proc there too.
rejected = false
try:
  discard eponymCompiledRepr_dScore(7, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected

# Value codec: round trip preserves the computed index; a
# wrong-index value rejects through the descriptor validator.
doAssert runtimeIndexedFamilyIndex(passDblV(3, mkLeaf(3))) == 6
rejected = false
try:
  discard passDblV(4, mkLeaf(3))
except ValueError:
  rejected = true
doAssert rejected

# Mutual group: a cross-family child at a defined-function index
# classifies in the group descriptor and validates per element.
eponymBlock:
  import "fixtures/runtime_indexed_family_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(DFam, GFam)
  requireCompiled()
  proc mkGLeaf(n: Nat): GFam[n] = gLeaf(n)
  proc mkGWrap(n: Nat, c: DFam[dbl(n)]): GFam[suc(n)] = gWrap(n, c)
  proc mkDLeafG(n: Nat): DFam[dbl(n)] = dLeaf(n)
  proc passG(n: Nat, v: GFam[suc(n)]): GFam[suc(n)] = v

doAssert runtimeIndexedFamilyIndex(mkGWrap(3, mkDLeafG(3))) == 4
doAssert runtimeIndexedFamilyIndex(passG(3, mkGWrap(3, mkDLeafG(3)))) == 4
rejected = false
try:
  discard passG(4, mkGWrap(3, mkDLeafG(3)))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family defined-function indices ok"
