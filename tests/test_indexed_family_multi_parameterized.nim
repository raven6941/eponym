## Multiple uniform Univ parameters before the index (#867):
## `MFam : Univ -> Univ -> Nat -> Univ` admits compositionally
## through the shared plan. The declared layout is a template with
## one placeholder per parameter, substituted with each
## instantiation argument's host carrier at every use site -- so
## `MFam[Nat, Bool, n]` and `MFam[Bool, Nat, n]` are distinct node
## layouts, each payload's scalar domain validates against its own
## parameter's instantiation, and wrong-index values reject at
## typed, direct, container, dependent-Sigma, callback, and
## Value-codec boundaries. Construction and the eliminator fold
## compose; a Vec-of-second-parameter payload and a Bool-indexed
## two-parameter family admit the same way. A constructor that
## changes a parameter mid-tree (non-uniform) still fails closed
## by name at the declaration. Before this slice the declaration
## rejected a second Univ parameter outright.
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
  import "fixtures/runtime_indexed_family_multi_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(MFam)
  requireCompiled()
  proc mk0(): MFam[Nat, Bool, 0] = mEmpty[Nat, Bool]
  proc mk1(x: Nat, y: Bool): MFam[Nat, Bool, 1] =
    mNode[Nat, Bool](0, x, y, mEmpty[Nat, Bool])
  proc mk2(x: Nat, y: Bool): MFam[Nat, Bool, 2] =
    mNode[Nat, Bool](1, x, y, mk1(x, y))
  proc pass1(v: MFam[Nat, Bool, 1]): MFam[Nat, Bool, 1] = v
  proc passSwap(v: MFam[Bool, Nat, 1]): MFam[Bool, Nat, 1] = v
  proc passNN(v: MFam[Nat, Nat, 1]): MFam[Nat, Nat, 1] = v
  proc mkNN(x: Nat, y: Nat): MFam[Nat, Nat, 1] =
    mNode[Nat, Nat](0, x, y, mEmpty[Nat, Nat])
  proc mkNN0(): MFam[Nat, Nat, 0] = mEmpty[Nat, Nat]
  proc mkSwap0(): MFam[Bool, Nat, 0] = mEmpty[Bool, Nat]
  proc mkSwap(y: Bool, x: Nat): MFam[Bool, Nat, 1] =
    mNode[Bool, Nat](0, y, x, mEmpty[Bool, Nat])
  proc passOpt(v: Option[MFam[Nat, Bool, 1]]):
      Option[MFam[Nat, Bool, 1]] = v
  proc passDep(v: Sig(n: Nat, MFam[Nat, Bool, n])):
      Sig(n: Nat, MFam[Nat, Bool, n]) = v
  proc applyCb(f: MFam[Nat, Bool, 1] -> Nat, v: MFam[Nat, Bool, 1]):
      Nat = f(v)
  proc genericPass[A: Univ, B: Univ](v: MFam[A, B, 1]): MFam[A, B, 1] = v
  proc wrapVec(n: Nat, ys: Vec[Bool, n], v: MFam[Nat, Bool, n]):
      MFam[Nat, Bool, n] = mWrap[Nat, Bool](n, ys, v)
  proc score(v: MFam[Nat, Bool, 2]): Nat =
    mFamElim[Nat, Bool, lam(i: Nat) => lam(v: MFam[Nat, Bool, i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(y: Bool) =>
        lam(child: MFam[Nat, Bool, n]) => lam(ih: Nat) => suc(ih),
      lam(n: Nat) => lam(ys: Vec[Bool, n]) =>
        lam(child: MFam[Nat, Bool, n]) => lam(ih: Nat) => ih,
      2, v)

doAssert runtimeIndexedFamilyIndex(pass1(mk1(3, true))) == 1
doAssert runtimeIndexedFamilyIndex(passSwap(mkSwap(false, 4))) == 1
doAssert score(mk2(5, false)) == 2
doAssert passOpt(some(mk1(1, true))).isSome
doAssert passDep((1, mk1(2, false)))[0] == 1
doAssert applyCb(proc(v: auto): int = 7, mk1(1, true)) == 7
doAssert runtimeIndexedFamilyIndex(genericPass(mk1(9, true))) == 1
doAssert runtimeIndexedFamilyIndex(wrapVec(1, @[true], mk1(1, false))) == 1

expectReject("typed wrong index", proc() = discard pass1(mk0()))
expectReject("direct wrong index",
  proc() = discard eponymCompiledRepr_pass1(mk0()))
expectReject("Option wrong index", proc() = discard passOpt(some(mk0())))
expectReject("dependent Sigma wrong index",
  proc() = discard passDep((2, mk1(2, true))))
expectReject("callback argument wrong index",
  proc() = discard applyCb(proc(v: auto): int = 7, mk0()))

# Each payload's scalar domain validates against its own
# parameter's instantiation: a forged node with a negative Nat in
# the first parameter's field, or in the second parameter's field
# at a Nat/Nat instantiation, rejects at both boundaries even though its index
# is correct. The swapped instantiation checks the opposite
# fields, so a placeholder mix-up cannot pass silently.
var forgedFirst = runtimeIndexedFamilyPayload(mk1(1, true))
forgedFirst.b.a.field1 = -5
let forgedNat = initRuntimeIndexedFamilyWithChildIndices(1, 1, forgedFirst,
  @[0], @[0], mk0())
expectReject("negative Nat first payload typed",
  proc() = discard pass1(forgedNat))
expectReject("negative Nat first payload direct",
  proc() = discard eponymCompiledRepr_pass1(forgedNat))

var forgedSecond = runtimeIndexedFamilyPayload(mkNN(1, 1))
forgedSecond.b.a.field2 = -5
let forgedSecondNode = initRuntimeIndexedFamilyWithChildIndices(1, 1,
  forgedSecond, @[0], @[0], mkNN0())
expectReject("negative Nat second payload typed",
  proc() = discard passNN(forgedSecondNode))
expectReject("negative Nat second payload direct",
  proc() = discard eponymCompiledRepr_passNN(forgedSecondNode))

var forgedSwap = runtimeIndexedFamilyPayload(mkSwap(true, 1))
forgedSwap.b.a.field2 = -7
let forgedSwapNode = initRuntimeIndexedFamilyWithChildIndices(1, 1,
  forgedSwap, @[0], @[0], mkSwap0())
expectReject("negative Nat second payload swapped typed",
  proc() = discard passSwap(forgedSwapNode))

# Bool-indexed two-parameter family.
eponymBlock:
  import "fixtures/runtime_indexed_family_multi_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(MFlag)
  requireCompiled()
  proc passMFlag(v: MFlag[Nat, Bool, true]): MFlag[Nat, Bool, true] = v
  proc mkMFlag(x: Nat, y: Bool): MFlag[Nat, Bool, true] =
    mfOn[Nat, Bool](x, y)
  proc mkMFlagOff(): MFlag[Nat, Bool, false] = mfOff[Nat, Bool]

doAssert runtimeIndexedFamilyIndex(passMFlag(mkMFlag(4, true))) == 1
expectReject("Bool-indexed multi-parameter wrong index",
  proc() = discard passMFlag(mkMFlagOff()))
expectReject("direct Bool-indexed multi-parameter wrong index",
  proc() = discard eponymCompiledRepr_passMFlag(mkMFlagOff()))

# Value codec round-trip at a concrete instantiation.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_multi_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(MFam)
  proc pass1V(v: MFam[Nat, Bool, 1]): MFam[Nat, Bool, 1] = v
  runtimeValue(pass1V)

doAssert runtimeIndexedFamilyIndex(pass1V(mk1(6, false))) == 1
expectReject("codec wrong index", proc() = discard pass1V(mk0()))

echo "test_indexed_family_multi_parameterized: multi-parameter boundary checks passed"
