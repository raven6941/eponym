## Indexed-family closure (#867): computed descriptor indices.
##
## Before this slice the descriptor index language admitted only
## literal, direct-argument, and suc/add/mul indices, so a Bool
## family constructor at `Flag (not b)` and a Nat family constructor
## at `Fam (natMin m n)` or a `boolElim` conditional index rejected
## at the `runtimeIndexedFamily` declaration -- even though Vec
## length indices already admitted the conditional form. The
## descriptor now records `not`, `natMin`, and conditional index
## expressions and evaluates them with checked host arithmetic at
## construction, boundary validation (typed and direct), eliminator
## matching, and the Value codec. Wrong indices reject at both
## boundaries; a noncanonical Bool-as-int condition cannot become a
## node index.
import std/options
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_computed.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(NFlag)
  runtimeIndexedFamily(MFam)
  proc passNotV(b: Bool, v: NFlag[(not b)]): NFlag[(not b)] = v
  proc passMinV(m: Nat, n: Nat, v: MFam[natMin(m, n)]):
      MFam[natMin(m, n)] = v
  runtimeValue(passNotV)
  runtimeValue(passMinV)

eponymBlock:
  import "fixtures/runtime_indexed_family_computed.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamily(NFlag)
  runtimeIndexedFamily(MFam)
  requireCompiled()
  proc mkOff(): NFlag[false] = nOff
  proc mkOn(x: Nat): NFlag[true] = nOn(x)
  proc mkFlip(b: Bool, c: NFlag[b]): NFlag[(not b)] = nFlip(b, c)
  proc passNot(b: Bool, v: NFlag[(not b)]): NFlag[(not b)] = v
  proc nScore(b: Bool, v: NFlag[b]): Nat =
    nFlagElim (lam(i: Bool) => lam(node: NFlag[i]) => Nat) zero (lam(x: Nat) => suc(x)) (lam(k: Bool) => lam(child: NFlag[k]) => lam(ih: Nat) => suc(ih)) b v
  proc mkLeaf(m: Nat, n: Nat): MFam[natMin(m, n)] = mLeaf(m, n)
  proc mkWrap(m: Nat, n: Nat, c: MFam[natMin(m, n)]):
      MFam[suc(natMin(m, n))] = mWrap(m, n, c)
  proc mkPick(b: Bool, m: Nat, n: Nat):
      MFam[boolElim(lam(u: Bool) => Nat, m, n, b)] = mPick(b, m, n)
  proc mkVec(m: Nat, n: Nat, xs: Vec[Nat, natMin(m, n)]):
      MFam[natMin(m, n)] = mVec(m, n, xs)
  proc passMin(m: Nat, n: Nat, v: MFam[natMin(m, n)]):
      MFam[natMin(m, n)] = v
  proc passPick(b: Bool, m: Nat, n: Nat,
      v: MFam[boolElim(lam(u: Bool) => Nat, m, n, b)]):
      MFam[boolElim(lam(u: Bool) => Nat, m, n, b)] = v
  proc passSigmaNot(p: Sig(b: Bool, NFlag[(not b)])):
      Sig(b: Bool, NFlag[(not b)]) = p
  proc passOptionMin(m: Nat, n: Nat, v: Option[MFam[natMin(m, n)]]):
      Option[MFam[natMin(m, n)]] = v
  proc passVecMin(m: Nat, n: Nat, xs: Vec[Nat, natMin(m, n)]):
      Vec[Nat, natMin(m, n)] =
    let total = add(m, n)
    xs
  proc passCondVec(p: Sig(b: Bool,
      Vec[Nat, boolElim(lam(u: Bool) => Nat, 2, 1, b)])):
      Sig(b: Bool, Vec[Nat, boolElim(lam(u: Bool) => Nat, 2, 1, b)]) = p
  proc mScore(n: Nat, v: MFam[n]): Nat =
    mFamElim (lam(i: Nat) => lam(node: MFam[i]) => Nat) (lam(m: Nat) => lam(k: Nat) => add(m, k)) (lam(m: Nat) => lam(k: Nat) => lam(child: MFam[natMin(m, k)]) => lam(ih: Nat) => suc(ih)) (lam(b: Bool) => lam(m: Nat) => lam(k: Nat) => boolElim (lam(u: Bool) => Nat) m k b) (lam(m: Nat) => lam(k: Nat) => lam(xs: Vec Nat (natMin m k)) => add(m, k)) n v

# Bool `not b`: construction flips the stored index; the eliminator
# folds over the flipped constructor.
doAssert runtimeIndexedFamilyIndex(mkFlip(true, mkOn(3))) == 0
doAssert runtimeIndexedFamilyIndex(mkFlip(false, mkOff())) == 1
doAssert runtimeIndexedFamilyIndex(passNot(true, mkOff())) == 0
doAssert nScore(false, mkFlip(true, mkOn(3))) == 5
doAssert nScore(true, mkFlip(false, mkOff())) == 1

# Nat `natMin` and conditional indices.
doAssert runtimeIndexedFamilyIndex(mkLeaf(5, 3)) == 3
doAssert runtimeIndexedFamilyIndex(mkLeaf(2, 7)) == 2
doAssert runtimeIndexedFamilyIndex(mkWrap(5, 3, mkLeaf(5, 3))) == 4
doAssert runtimeIndexedFamilyIndex(mkPick(true, 5, 3)) == 5
doAssert runtimeIndexedFamilyIndex(mkPick(false, 5, 3)) == 3
doAssert runtimeIndexedFamilyIndex(mkVec(5, 3, @[1, 2, 3])) == 3
doAssert runtimeIndexedFamilyIndex(passMin(5, 3, mkLeaf(5, 3))) == 3
doAssert runtimeIndexedFamilyIndex(passPick(false, 5, 3,
  mkPick(false, 5, 3))) == 3
doAssert mScore(3, mkLeaf(5, 3)) == 8
doAssert mScore(4, mkWrap(5, 3, mkLeaf(5, 3))) == 9
doAssert mScore(5, mkPick(true, 5, 3)) == 5

# Composition: dependent Sigma over a Bool first component, Option
# element, and a Vec length at a natMin index (signature-only
# mention, evaluated by the checked helper, never called).
doAssert runtimeIndexedFamilyIndex(
  passSigmaNot((true, mkOff()))[1]) == 0
doAssert runtimeIndexedFamilyIndex(
  passOptionMin(5, 3, some(mkLeaf(5, 3))).get) == 3
doAssert passVecMin(5, 3, @[1, 2, 3]) == @[1, 2, 3]
# Bool-first conditional Sigma length: evaluated as host arithmetic
# over the first component, no checked code runs at the boundary.
doAssert passCondVec((true, @[1, 2]))[1] == @[1, 2]
doAssert passCondVec((false, @[7]))[1] == @[7]

# Wrong index at the typed boundary rejects, computed forms alike.
var rejected = false
try:
  discard passNot(true, mkOn(1))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passMin(5, 4, mkLeaf(5, 3))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passSigmaNot((true, mkOn(1)))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passCondVec((false, @[1, 2]))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passVecMin(5, 4, @[1, 2, 3])
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passPick(true, 5, 3, mkPick(false, 5, 3))
except ValueError:
  rejected = true
doAssert rejected

# Value codec: round trip preserves computed indices; wrong-index
# values reject through the same descriptor validator.
doAssert runtimeIndexedFamilyIndex(passNotV(true, mkOff())) == 0
doAssert runtimeIndexedFamilyIndex(passMinV(5, 3, mkLeaf(5, 3))) == 3
rejected = false
try:
  discard passNotV(false, mkOff())
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passMinV(5, 4, mkLeaf(5, 3))
except ValueError:
  rejected = true
doAssert rejected

# Bool-as-int mapping: the direct entry takes the canonical int
# carrier; a noncanonical condition/index rejects there.
eponymBlock:
  import "fixtures/runtime_indexed_family_computed.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(NFlag)
  runtimeIndexedFamily(MFam)
  requireCompiled()
  proc mkOnI(x: Nat): NFlag[true] = nOn(x)
  proc mkFlipI(b: Bool, c: NFlag[b]): NFlag[(not b)] = nFlip(b, c)
  proc mkPickI(b: Bool, m: Nat, n: Nat):
      MFam[boolElim(lam(u: Bool) => Nat, m, n, b)] = mPick(b, m, n)
  proc passMinI(m: Nat, n: Nat, v: MFam[natMin(m, n)]):
      MFam[natMin(m, n)] = v
  proc mkLeafI(m: Nat, n: Nat): MFam[natMin(m, n)] = mLeaf(m, n)
  proc mScoreI(n: Nat, v: MFam[n]): Nat =
    mFamElim (lam(i: Nat) => lam(node: MFam[i]) => Nat) (lam(m: Nat) => lam(k: Nat) => add(m, k)) (lam(m: Nat) => lam(k: Nat) => lam(child: MFam[natMin(m, k)]) => lam(ih: Nat) => suc(ih)) (lam(b: Bool) => lam(m: Nat) => lam(k: Nat) => boolElim (lam(u: Bool) => Nat) m k b) (lam(m: Nat) => lam(k: Nat) => lam(xs: Vec Nat (natMin m k)) => add(m, k)) n v

doAssert runtimeIndexedFamilyIndex(mkFlipI(true, mkOnI(1))) == 0
rejected = false
try:
  discard eponymCompiledRepr_mkFlipI(2, mkOnI(1))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard eponymCompiledRepr_mkPickI(2, 5, 3)
except ValueError:
  rejected = true
doAssert rejected
# Wrong computed index at the direct entry rejects.
rejected = false
try:
  discard eponymCompiledRepr_mScoreI(4, mkLeafI(5, 3))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family computed indices ok"
