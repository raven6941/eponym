## Descriptor constructor eliminator indices (#581 Gate 3).
##
## A constructor index computed by an eliminator fold over a
## constructor argument -- `EFam (natElim ... n)`,
## `EFam (listElim ... xs)`, `optionElim`/`vecElim` over a stored
## payload, `eqElim` base -- previously rejected at the
## `runtimeIndexedFamily` declaration: the descriptor expression
## had no elim kind. The descriptor now records the fold with
## uniquely named step placeholders, and construction, typed and
## direct validation, eliminator matching, and the Value codec
## lower it through the shared index plan, so a wrong index
## rejects at every boundary. Nested folds referencing an outer
## induction hypothesis and defined calls inside a step compose.
import eponym_mac
import eponym_embed
import std/options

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
  import "fixtures/runtime_indexed_family_elim_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(EFam)
  proc passEV(xs: List[Nat],
      v: EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))]):
      EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))] = v
  runtimeValue(passEV)

eponymBlock:
  import "fixtures/runtime_indexed_family_elim_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(EFam)
  requireCompiled()
  proc mkNat(n: Nat):
      EFam[(natElim[lam(u: Nat) => Nat](zero,
        lam(k: Nat) => lam(ih: Nat) => suc(suc(ih)), n))] = eNat(n)
  proc passNat(n: Nat,
      v: EFam[(natElim[lam(u: Nat) => Nat](zero,
        lam(k: Nat) => lam(ih: Nat) => suc(suc(ih)), n))]):
      EFam[(natElim[lam(u: Nat) => Nat](zero,
        lam(k: Nat) => lam(ih: Nat) => suc(suc(ih)), n))] = v
  proc passAny(n: Nat, v: EFam[n]): EFam[n] = v
  proc passSix(v: EFam[6]): EFam[6] = v
  proc mkList(xs: List[Nat]):
      EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))] = eList(xs)
  proc passList(xs: List[Nat],
      v: EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))]):
      EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))] = v
  proc mkWrap(xs: List[Nat],
      c: EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))]):
      EFam[suc(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), xs))] = eWrap(xs, c)
  proc eScore(n: Nat, v: EFam[n]): Nat =
    eFamElim (lam(i: Nat) => lam(node: EFam[i]) => Nat) (lam(n: Nat) => add n n) (lam(xs: List Nat) => length Nat xs) (lam(xs: List Nat) => lam(child: EFam[(listElim[Nat, lam(u: List Nat) => Nat](zero, lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add(x, ih), xs))]) => lam(ih: Nat) => suc ih) (lam(o: Option Nat) => optionElim Nat (lam(u: Option Nat) => Nat) zero (lam(x: Nat) => suc x) o) (lam(n: Nat) => suc n) n v

eponymBlock:
  import "fixtures/runtime_indexed_family_elim_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(EFam)
  requireCompiled()
  proc mkOpt(o: Option[Nat]):
      EFam[(optionElim[Nat, lam(u: Option Nat) => Nat](zero,
        lam(x: Nat) => suc(x), o))] = eOpt(o)
  proc passOpt(o: Option[Nat],
      v: EFam[(optionElim[Nat, lam(u: Option Nat) => Nat](zero,
        lam(x: Nat) => suc(x), o))]):
      EFam[(optionElim[Nat, lam(u: Option Nat) => Nat](zero,
        lam(x: Nat) => suc(x), o))] = v
  proc mkEq(n: Nat):
      EFam[eqElim[Nat, n](lam(z: Nat) =>
        lam(q: Eq[Nat, n, z]) => Nat, suc(n), n,
        refl[Nat, n]())] = eEq(n)
  proc passEq(n: Nat,
      v: EFam[eqElim[Nat, n](lam(z: Nat) =>
        lam(q: Eq[Nat, n, z]) => Nat, suc(n), n,
        refl[Nat, n]())]):
      EFam[eqElim[Nat, n](lam(z: Nat) =>
        lam(q: Eq[Nat, n, z]) => Nat, suc(n), n,
        refl[Nat, n]())] = v

eponymBlock:
  import "fixtures/runtime_indexed_family_elim_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(ENFam)
  runtimeIndexedFamily(ECFam)
  runtimeIndexedFamily(EBFam)
  requireCompiled()
  proc mkNest(n: Nat):
      ENFam[(natElim[lam(u: Nat) => Nat](zero,
        lam(k: Nat) => lam(ih: Nat) =>
          add(ih, natElim[lam(u: Nat) => Nat](zero,
            lam(j: Nat) => lam(ih2: Nat) => suc(ih), k)), n))] =
    eNest(n)
  proc mkCall(n: Nat):
      ECFam[(natElim[lam(u: Nat) => Nat](suc(zero),
        lam(k: Nat) => lam(ih: Nat) => dblStep(ih), n))] = eCall(n)
  proc mkBoolList(xs: List[Bool]):
      EBFam[(listElim[Bool, lam(u: List Bool) => Nat](zero,
        lam(x: Bool) => lam(tl: List Bool) => lam(ih: Nat) =>
          add(boolElim[lam(b: Bool) => Nat](suc(zero), zero, x),
            ih), xs))] = eBoolList(xs)

eponymBlock:
  import "fixtures/runtime_indexed_family_elim_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(EFlag)
  requireCompiled()
  proc mkFlagOpt(o: Option[Nat]):
      EFlag[(optionElim[Nat, lam(u: Option Nat) => Bool](false,
        lam(x: Nat) => true, o))] = efOpt(o)
  proc passFlagOpt(o: Option[Nat],
      v: EFlag[(optionElim[Nat, lam(u: Option Nat) => Bool](false,
        lam(x: Nat) => true, o))]):
      EFlag[(optionElim[Nat, lam(u: Option Nat) => Bool](false,
        lam(x: Nat) => true, o))] = v
  proc mkFlagOptBool(o: Option[Bool]):
      EFlag[(optionElim[Bool, lam(u: Option Bool) => Bool](false,
        lam(x: Bool) => x, o))] = efOptBool(o)
  proc mkFlagNat(n: Nat):
      EFlag[(natElim[lam(u: Nat) => Bool](true,
        lam(k: Nat) => lam(ih: Bool) => false, n))] = efNat(n)
  proc passAnyFlag(b: Bool, v: EFlag[b]): EFlag[b] = v


doAssert runtimeIndexedFamilyIndex(mkNat(3)) == 6
doAssert runtimeIndexedFamilyIndex(mkNat(0)) == 0
doAssert runtimeIndexedFamilyIndex(passNat(3, mkNat(3))) == 6
doAssert runtimeIndexedFamilyIndex(passAny(6, mkNat(3))) == 6
doAssert runtimeIndexedFamilyIndex(mkList(@[1, 2, 3])) == 6
doAssert runtimeIndexedFamilyIndex(passList(@[1, 2],
  mkList(@[1, 2]))) == 3
doAssert runtimeIndexedFamilyIndex(mkWrap(@[1, 2],
  mkList(@[1, 2]))) == 4
doAssert runtimeIndexedFamilyIndex(mkOpt(some(4))) == 5
doAssert runtimeIndexedFamilyIndex(mkOpt(none(int))) == 0
doAssert runtimeIndexedFamilyIndex(passOpt(some(4),
  mkOpt(some(4)))) == 5
doAssert runtimeIndexedFamilyIndex(mkNest(3)) == 3
doAssert runtimeIndexedFamilyIndex(mkNest(2)) == 1
doAssert runtimeIndexedFamilyIndex(mkCall(3)) == 8
doAssert runtimeIndexedFamilyIndex(
  mkBoolList(@[true, false, true])) == 2
doAssert runtimeIndexedFamilyIndex(mkEq(4)) == 5
doAssert runtimeIndexedFamilyIndex(passEq(4, mkEq(4))) == 5
doAssert eScore(6, mkNat(3)) == 6
doAssert eScore(4, mkWrap(@[1, 2], mkList(@[1, 2]))) == 3
doAssert runtimeIndexedFamilyIndex(mkFlagOpt(some(1))) == 1
doAssert runtimeIndexedFamilyIndex(mkFlagOpt(none(int))) == 0
doAssert runtimeIndexedFamilyIndex(passFlagOpt(some(1),
  mkFlagOpt(some(1)))) == 1
doAssert runtimeIndexedFamilyIndex(mkFlagOptBool(some(true))) == 1
doAssert runtimeIndexedFamilyIndex(mkFlagOptBool(some(false))) == 0
doAssert runtimeIndexedFamilyIndex(mkFlagNat(0)) == 1
doAssert runtimeIndexedFamilyIndex(mkFlagNat(2)) == 0
doAssert runtimeIndexedFamilyIndex(
  passAnyFlag(false, mkFlagNat(2))) == 0

# Wrong index rejects at typed, direct, eliminator, and codec
# boundaries: the fold over the stored argument is the authority.
expectReject("typed nat wrong fold",
  proc() = discard passNat(4, mkNat(3)))
expectReject("typed any wrong index",
  proc() = discard passAny(7, mkNat(3)))
expectReject("direct wrong index",
  proc() = discard eponymCompiledRepr_passSix(mkNat(2)))
expectReject("eliminator wrong index",
  proc() = discard eScore(7, mkNat(3)))
expectReject("typed list wrong sum",
  proc() = discard passList(@[1, 2, 3], mkList(@[1, 2])))
expectReject("typed opt wrong value",
  proc() = discard passOpt(some(5), mkOpt(some(4))))
expectReject("typed eq wrong base",
  proc() = discard passEq(5, mkEq(4)))
expectReject("typed flag wrong presence",
  proc() = discard passFlagOpt(some(1), mkFlagOpt(none(int))))
expectReject("typed any flag wrong index",
  proc() = discard passAnyFlag(true, mkFlagNat(2)))
doAssert runtimeIndexedFamilyIndex(passEV(@[1, 2],
  mkList(@[1, 2]))) == 3
expectReject("codec wrong sum",
  proc() = discard passEV(@[1, 2, 3], mkList(@[1, 2])))

# vecElim over a stored Vec payload (separate fixture: list/vec
# both declare nil/cons).
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_elim_index_vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(EVFam)
  proc passVecV(k: Nat, xs: Vec[Nat, k],
      v: EVFam[(vecElim[Nat, lam(i: Nat) =>
        lam(ys: Vec[Nat, i]) => Nat](zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), k, xs))]):
      EVFam[(vecElim[Nat, lam(i: Nat) =>
        lam(ys: Vec[Nat, i]) => Nat](zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), k, xs))] = v
  runtimeValue(passVecV)

eponymBlock:
  import "fixtures/runtime_indexed_family_elim_index_vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(EVFam)
  requireCompiled()
  proc mkVec(k: Nat, xs: Vec[Nat, k]):
      EVFam[(vecElim[Nat, lam(i: Nat) =>
        lam(ys: Vec[Nat, i]) => Nat](zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), k, xs))] = eVec(k, xs)
  proc passVec(k: Nat, xs: Vec[Nat, k],
      v: EVFam[(vecElim[Nat, lam(i: Nat) =>
        lam(ys: Vec[Nat, i]) => Nat](zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), k, xs))]):
      EVFam[(vecElim[Nat, lam(i: Nat) =>
        lam(ys: Vec[Nat, i]) => Nat](zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), k, xs))] = v
  proc passAnyVec(n: Nat, v: EVFam[n]): EVFam[n] = v
  proc vecScore(n: Nat, v: EVFam[n]): Nat =
    eVFamElim (lam(i: Nat) => lam(node: EVFam[i]) => Nat) (lam(k: Nat) => lam(xs: Vec Nat k) => k) n v

doAssert runtimeIndexedFamilyIndex(mkVec(3, @[1, 2, 3])) == 6
doAssert runtimeIndexedFamilyIndex(passVec(2, @[4, 5],
  mkVec(2, @[4, 5]))) == 9
doAssert runtimeIndexedFamilyIndex(passAnyVec(6,
  mkVec(3, @[1, 2, 3]))) == 6
doAssert vecScore(6, mkVec(3, @[1, 2, 3])) == 3
expectReject("typed vec wrong sum",
  proc() = discard passVec(2, @[4, 6], mkVec(2, @[4, 5])))
expectReject("direct vec wrong index",
  proc() = discard eponymCompiledRepr_vecScore(7,
    mkVec(3, @[1, 2, 3])))
expectReject("eliminator vec wrong index",
  proc() = discard vecScore(7, mkVec(3, @[1, 2, 3])))
doAssert runtimeIndexedFamilyIndex(passVecV(2, @[4, 5],
  mkVec(2, @[4, 5]))) == 9
expectReject("codec vec wrong sum",
  proc() = discard passVecV(2, @[4, 6], mkVec(2, @[4, 5])))

echo "indexed-family descriptor eliminator indices ok"
