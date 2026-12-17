## Payload-typed defined-function descriptor indices (#581 Gate 3).
##
## Before this slice a constructor at `PFam (length Nat xs)`
## rejected at the `runtimeIndexedFamily` declaration: the
## descriptor classifier admitted only Nat/Bool callee arguments,
## even though the payload field is stored in the node and every
## evaluation site can read it. The descriptor now records a
## payload leaf naming the constructor field, and construction,
## typed and direct validation, eliminator matching, and the
## Value codec evaluate the callee through its compiled
## representation proc over the stored carrier. Compound payload
## arguments are covered by
## test_indexed_family_compound_payload_indices.nim; a constructor
## application still fails closed by name at the declaration
## (error-path fixture).
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

# Value codec first: the bridge block is the non-strict harness
# that still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_payload_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeIndexedFamily(PFam)
  proc passPV(xs: List[Nat], v: PFam[length[Nat](xs)]):
      PFam[length[Nat](xs)] = v
  runtimeValue(passPV)

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeIndexedFamily(PFam)
  runtimeIndexedFamily(PFlag)
  requireCompiled()
  proc mkLeaf(xs: List[Nat]): PFam[length[Nat](xs)] = pLeaf(xs)
  proc mkWrap(xs: List[Nat], c: PFam[length[Nat](xs)]):
      PFam[suc(length[Nat](xs))] = pWrap(xs, c)
  proc passP(xs: List[Nat], v: PFam[length[Nat](xs)]):
      PFam[length[Nat](xs)] = v
  # Signature mentions no descriptor callee: boundary validation
  # still evaluates the descriptor through the seeded `length`.
  proc passAnyP(n: Nat, v: PFam[n]): PFam[n] = v
  proc passTwo(v: PFam[2]): PFam[2] = v
  proc mkFlag(xs: List[Nat]): PFlag[isEmpty[Nat](xs)] = pfLeaf(xs)
  proc passFlag(xs: List[Nat], v: PFlag[isEmpty[Nat](xs)]):
      PFlag[isEmpty[Nat](xs)] = v
  proc passAnyFlag(b: Bool, v: PFlag[b]): PFlag[b] = v
  proc pScore(n: Nat, v: PFam[n]): Nat =
    pFamElim (lam(i: Nat) => lam(node: PFam[i]) => Nat) (lam(xs: List Nat) => length Nat xs) (lam(xs: List Nat) => lam(child: PFam[length[Nat](xs)]) => lam(ih: Nat) => suc(ih)) n v

doAssert runtimeIndexedFamilyIndex(mkLeaf(@[1, 2, 3])) == 3
doAssert runtimeIndexedFamilyIndex(mkLeaf(@[])) == 0
doAssert runtimeIndexedFamilyIndex(mkWrap(@[1, 2], mkLeaf(@[1, 2]))) == 3
doAssert runtimeIndexedFamilyIndex(passP(@[1, 2], mkLeaf(@[1, 2]))) == 2
doAssert runtimeIndexedFamilyIndex(passAnyP(2, mkLeaf(@[1, 2]))) == 2
doAssert runtimeIndexedFamilyIndex(mkFlag(@[])) == 1
doAssert runtimeIndexedFamilyIndex(mkFlag(@[1])) == 0
doAssert runtimeIndexedFamilyIndex(passFlag(@[], mkFlag(@[]))) == 1
doAssert runtimeIndexedFamilyIndex(passAnyFlag(false, mkFlag(@[1]))) == 0
doAssert pScore(3, mkLeaf(@[1, 2, 3])) == 3
doAssert pScore(3, mkWrap(@[1, 2], mkLeaf(@[1, 2]))) == 3

# Wrong index rejects at typed, direct, eliminator, and codec
# boundaries: the stored payload's length is the authority.
expectReject("typed wrong length",
  proc() = discard passP(@[1, 2, 3], mkLeaf(@[1, 2])))
expectReject("typed any wrong index",
  proc() = discard passAnyP(3, mkLeaf(@[1, 2])))
expectReject("direct wrong index",
  proc() = discard eponymCompiledRepr_passTwo(mkLeaf(@[1])))
expectReject("eliminator wrong index",
  proc() = discard pScore(4, mkLeaf(@[1, 2, 3])))
expectReject("typed flag wrong emptiness",
  proc() = discard passFlag(@[1], mkFlag(@[])))
expectReject("typed any flag wrong index",
  proc() = discard passAnyFlag(true, mkFlag(@[1])))
doAssert runtimeIndexedFamilyIndex(passPV(@[1, 2], mkLeaf(@[1, 2]))) == 2
expectReject("codec wrong length",
  proc() = discard passPV(@[1, 2, 3], mkLeaf(@[1, 2])))

echo "indexed-family payload-typed defined-function indices ok"
