## Compound payload-typed defined-function descriptor indices
## (#581 Gate 3).
##
## A constructor at `CFam (length Nat (append Nat xs ys))`
## previously rejected at the `runtimeIndexedFamily` declaration:
## no stored field holds the compound argument's value. The
## descriptor now records a nested payload-result call, and
## construction, typed and direct validation, eliminator
## matching, and the Value codec evaluate it through the callee's
## compiled representation proc over the stored carriers. Nested
## compounds and a scalar argument inside the compound
## (`replicateNat n x`) classify recursively; a constructor
## application (`cons Nat 1 xs`) still fails closed by name at
## the declaration (error-path fixture).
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
  runtimeIndexedFamily(CFam)
  proc passCV(n: Nat, v: CFam[n]): CFam[n] = v
  runtimeValue(passCV)

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeIndexedFamily(CFam)
  runtimeIndexedFamily(CFlag)
  requireCompiled()
  proc mkCLeaf(xs: List[Nat], ys: List[Nat]):
      CFam[length[Nat](append[Nat](xs, ys))] = cLeaf(xs, ys)
  proc mkCWrap(xs: List[Nat],
      c: CFam[length[Nat](append[Nat](xs, xs))]):
      CFam[suc(length[Nat](append[Nat](xs, xs)))] = cWrap(xs, c)
  proc mkCNest(xs: List[Nat], ys: List[Nat]):
      CFam[length[Nat](append[Nat](append[Nat](xs, ys), xs))] =
    cNest(xs, ys)
  proc mkCRep(n: Nat, x: Nat):
      CFam[length[Nat](replicateNat(n, x))] = cRep(n, x)
  proc passC(xs: List[Nat], ys: List[Nat],
      v: CFam[length[Nat](append[Nat](xs, ys))]):
      CFam[length[Nat](append[Nat](xs, ys))] = v
  proc passAnyC(n: Nat, v: CFam[n]): CFam[n] = v
  proc passCFive(v: CFam[5]): CFam[5] = v
# Split into a second strict block: one block carrying every
# compound signature below exceeds the Nim VM iteration budget
# during macro expansion.
eponymBlock:
  import "fixtures/runtime_indexed_family_payload_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeIndexedFamily(CFam)
  runtimeIndexedFamily(CFlag)
  requireCompiled()
  proc mkCFlag(xs: List[Nat], ys: List[Nat]):
      CFlag[isEmpty[Nat](append[Nat](xs, ys))] = cfLeaf(xs, ys)
  proc passCFlag(xs: List[Nat], ys: List[Nat],
      v: CFlag[isEmpty[Nat](append[Nat](xs, ys))]):
      CFlag[isEmpty[Nat](append[Nat](xs, ys))] = v
  proc passAnyCFlag(b: Bool, v: CFlag[b]): CFlag[b] = v
  proc cScore(n: Nat, v: CFam[n]): Nat =
    cFamElim (lam(i: Nat) => lam(node: CFam[i]) => Nat) (lam(xs: List Nat) => lam(ys: List Nat) => length Nat (append Nat xs ys)) (lam(xs: List Nat) => lam(child: CFam[length[Nat](append[Nat](xs, xs))]) => lam(ih: Nat) => suc(ih)) (lam(xs: List Nat) => lam(ys: List Nat) => length Nat (append Nat (append Nat xs ys) xs)) (lam(n: Nat) => lam(x: Nat) => length Nat (replicateNat n x)) n v

doAssert runtimeIndexedFamilyIndex(mkCLeaf(@[1, 2], @[3])) == 3
doAssert runtimeIndexedFamilyIndex(mkCLeaf(@[], @[])) == 0
doAssert runtimeIndexedFamilyIndex(
  mkCWrap(@[1, 2], mkCLeaf(@[1, 2], @[1, 2]))) == 5
doAssert runtimeIndexedFamilyIndex(mkCNest(@[1, 2], @[3])) == 5
doAssert runtimeIndexedFamilyIndex(mkCRep(3, 7)) == 3
doAssert runtimeIndexedFamilyIndex(passC(@[1], @[2, 3],
  mkCLeaf(@[1], @[2, 3]))) == 3
doAssert runtimeIndexedFamilyIndex(passAnyC(3, mkCLeaf(@[1], @[2, 3]))) == 3
doAssert runtimeIndexedFamilyIndex(mkCFlag(@[], @[])) == 1
doAssert runtimeIndexedFamilyIndex(mkCFlag(@[], @[1])) == 0
doAssert runtimeIndexedFamilyIndex(passCFlag(@[], @[],
  mkCFlag(@[], @[]))) == 1
doAssert runtimeIndexedFamilyIndex(passAnyCFlag(false,
  mkCFlag(@[1], @[]))) == 0
doAssert cScore(3, mkCLeaf(@[1, 2], @[3])) == 3
doAssert cScore(5, mkCWrap(@[1, 2], mkCLeaf(@[1, 2], @[1, 2]))) == 5
doAssert cScore(3, mkCRep(3, 7)) == 3

# Wrong index rejects at typed, direct, eliminator, and codec
# boundaries: the compound over the stored payloads is the
# authority.
expectReject("typed compound wrong length",
  proc() = discard passC(@[1, 2, 3], @[], mkCLeaf(@[1], @[2])))
expectReject("typed any compound wrong index",
  proc() = discard passAnyC(4, mkCLeaf(@[1], @[2, 3])))
expectReject("direct compound wrong index",
  proc() = discard eponymCompiledRepr_passCFive(mkCLeaf(@[1], @[2])))
expectReject("eliminator compound wrong index",
  proc() = discard cScore(4, mkCLeaf(@[1, 2], @[3])))
expectReject("typed compound flag wrong emptiness",
  proc() = discard passCFlag(@[1], @[], mkCFlag(@[], @[])))
expectReject("typed any compound flag wrong index",
  proc() = discard passAnyCFlag(true, mkCFlag(@[1], @[])))
doAssert runtimeIndexedFamilyIndex(passCV(3, mkCLeaf(@[1], @[2, 3]))) == 3
expectReject("codec compound wrong length",
  proc() = discard passCV(4, mkCLeaf(@[1], @[2, 3])))

echo "indexed-family compound payload indices ok"
