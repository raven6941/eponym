## Payload-index named rejections (#581 Gate 3).
##
## A seq eliminator step mentioning the tail value
## (`add (length Nat tl) ih`), a compound container scrutinee
## (`listElim ... (cons Nat 1 xs)`, `... (append Nat xs ys)`), a
## constructor application as the payload argument
## (`length Nat (cons Nat 1 xs)`), and a non-Nat/Bool element
## mentioned as a payload (`length Nat x` for `x : List Nat`)
## previously failed closed by name at the `runtimeIndexedFamily`
## declaration. Descriptor evaluation now materializes the
## tail/element carrier in the fold lowering and builds
## constructor carriers over the stored fields, so construction,
## typed and direct validation, eliminator matching, and the
## Value codec evaluate the same index; a wrong index rejects at
## every boundary.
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
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(TFam)
  runtimeIndexedFamily(KFam)
  proc passTV(xs: List[Nat],
      v: TFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs))]):
      TFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs))] = v
  proc passKV(xs: List[Nat],
      v: KFam[length[Nat](cons[Nat](suc(zero), xs))]):
      KFam[length[Nat](cons[Nat](suc(zero), xs))] = v
  runtimeValue(passTV)
  runtimeValue(passKV)

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(TFam)
  requireCompiled()
  proc mkT(xs: List[Nat]):
      TFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs))] = tLeaf(xs)
  proc mkTWrap(xs: List[Nat],
      c: TFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs))]):
      TFam[suc(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs))] = tWrap(xs, c)
  proc passAnyT(n: Nat, v: TFam[n]): TFam[n] = v
  proc passTThree(v: TFam[3]): TFam[3] = v

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(SFam)
  requireCompiled()
  proc mkSCons(xs: List[Nat]):
      SFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), cons[Nat](suc(zero), xs)))] = sCons(xs)
  proc mkSAppend(xs: List[Nat], ys: List[Nat]):
      SFam[(listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(x, ih), append[Nat](xs, ys)))] = sAppend(xs, ys)
  proc mkSSome(n: Nat):
      SFam[(optionElim[Nat, lam(u: Option Nat) => Nat](zero,
        lam(x: Nat) => suc(x), some[Nat](n)))] = sSome(n)
  proc passAnyS(n: Nat, v: SFam[n]): SFam[n] = v

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(KFam)
  requireCompiled()
  proc mkK(xs: List[Nat]):
      KFam[length[Nat](cons[Nat](suc(zero), xs))] = kLeaf(xs)
  proc mkKNil(): KFam[0] = kNil()
  proc mkKBool(xs: List[Bool]):
      KFam[length[Bool](cons[Bool](true, xs))] = kBool(xs)
  proc mkKNest(ys: List[Nat], xss: List[List[Nat]]):
      KFam[length[List[Nat]](cons[List[Nat]](ys, xss))] =
    kNest(ys, xss)
  proc mkKWrap(xs: List[Nat],
      c: KFam[length[Nat](cons[Nat](suc(zero), xs))]):
      KFam[suc(length[Nat](cons[Nat](suc(zero), xs)))] = kWrap(xs, c)
  proc passAnyK(n: Nat, v: KFam[n]): KFam[n] = v
  proc passKFour(v: KFam[4]): KFam[4] = v

eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(XFam)
  requireCompiled()
  proc mkX(xss: List[List[Nat]]):
      XFam[(listElim[List[Nat], lam(u: List (List Nat)) => Nat](
        zero,
        lam(x: List Nat) => lam(tl: List (List Nat)) =>
          lam(ih: Nat) => add(length[Nat](x), ih), xss))] =
    xLeaf(xss)
  proc passAnyX(n: Nat, v: XFam[n]): XFam[n] = v
  proc tScore(n: Nat, v: TFam[n]): Nat =
    tFamElim (lam(i: Nat) => lam(node: TFam[i]) => Nat) (lam(xs: List Nat) => listElim Nat (lam(u: List Nat) => Nat) zero (lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add (length Nat tl) ih) xs) (lam(xs: List Nat) => lam(child: TFam[(listElim Nat (lam(u: List Nat) => Nat) zero (lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add (length Nat tl) ih) xs)]) => lam(ih: Nat) => suc(ih)) n v

# Tail-length fold: n = 3 gives 2 + 1 + 0.
doAssert runtimeIndexedFamilyIndex(mkT(@[1, 2, 3])) == 3
doAssert runtimeIndexedFamilyIndex(mkT(@[])) == 0
doAssert runtimeIndexedFamilyIndex(mkTWrap(@[1, 2],
  mkT(@[1, 2]))) == 2
doAssert runtimeIndexedFamilyIndex(passAnyT(3, mkT(@[1, 2, 3]))) == 3
doAssert tScore(3, mkT(@[1, 2, 3])) == 3
# Compound scrutinees.
doAssert runtimeIndexedFamilyIndex(mkSCons(@[1, 2, 3])) == 7
doAssert runtimeIndexedFamilyIndex(mkSAppend(@[1, 2], @[3])) == 6
doAssert runtimeIndexedFamilyIndex(mkSSome(4)) == 5
doAssert runtimeIndexedFamilyIndex(passAnyS(7, mkSCons(@[1, 2, 3]))) == 7
# Constructor payload arguments.
doAssert runtimeIndexedFamilyIndex(mkK(@[1, 2, 3])) == 4
doAssert runtimeIndexedFamilyIndex(mkKNil()) == 0
doAssert runtimeIndexedFamilyIndex(mkKBool(@[true, false])) == 3
doAssert runtimeIndexedFamilyIndex(mkKNest(@[1], @[@[2], @[]])) == 3
doAssert runtimeIndexedFamilyIndex(mkKWrap(@[1, 2],
  mkK(@[1, 2]))) == 4
doAssert runtimeIndexedFamilyIndex(passAnyK(4, mkK(@[1, 2, 3]))) == 4
# Non-scalar element payload.
doAssert runtimeIndexedFamilyIndex(mkX(@[@[1, 2], @[3]])) == 3
doAssert runtimeIndexedFamilyIndex(passAnyX(3, mkX(@[@[1, 2], @[3]]))) == 3

# Wrong index rejects at typed, direct, eliminator, and codec
# boundaries.
expectReject("typed tail wrong index",
  proc() = discard passAnyT(4, mkT(@[1, 2, 3])))
expectReject("direct tail wrong index",
  proc() = discard eponymCompiledRepr_passTThree(mkT(@[1, 2])))
expectReject("eliminator tail wrong index",
  proc() = discard tScore(4, mkT(@[1, 2, 3])))
expectReject("typed compound scrutinee wrong index",
  proc() = discard passAnyS(6, mkSCons(@[1, 2, 3])))
expectReject("typed append scrutinee wrong index",
  proc() = discard passAnyS(5, mkSAppend(@[1, 2], @[3])))
expectReject("typed some scrutinee wrong index",
  proc() = discard passAnyS(4, mkSSome(4)))
expectReject("typed constructor payload wrong index",
  proc() = discard passAnyK(3, mkK(@[1, 2, 3])))
expectReject("direct constructor payload wrong index",
  proc() = discard eponymCompiledRepr_passKFour(mkK(@[1, 2])))
expectReject("typed bool constructor payload wrong index",
  proc() = discard passAnyK(2, mkKBool(@[true, false])))
expectReject("typed nested constructor payload wrong index",
  proc() = discard passAnyK(2, mkKNest(@[1], @[@[2], @[]])))
expectReject("typed element payload wrong index",
  proc() = discard passAnyX(2, mkX(@[@[1, 2], @[3]])))
expectReject("codec tail wrong index",
  proc() = discard passTV(@[1, 2], mkT(@[1, 2, 3])))
expectReject("codec constructor payload wrong index",
  proc() = discard passKV(@[1, 2], mkK(@[1, 2, 3])))

# Vec forms: vecElim tail mention, compound vecElim scrutinee,
# Vec constructor payload argument.
eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index_vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(VTFam)
  requireCompiled()
  proc mkVT(k: Nat, xs: Vec[Nat, k]):
      VTFam[(vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
        zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(vlen(i, t), ih), k, xs))] =
    vtLeaf(k, xs)
  proc mkVTCons(k: Nat, xs: Vec[Nat, k]):
      VTFam[(vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
        zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => add(y, ih), suc(k),
        cons[Nat, k](suc(zero), xs)))] = vtCons(k, xs)
  proc mkVTCtor(k: Nat, xs: Vec[Nat, k]):
      VTFam[vlen(suc(k), cons[Nat, k](suc(zero), xs))] =
    vtCtor(k, xs)
  proc passAnyVT(n: Nat, v: VTFam[n]): VTFam[n] = v

doAssert runtimeIndexedFamilyIndex(mkVT(3, @[1, 2, 3])) == 3
doAssert runtimeIndexedFamilyIndex(mkVTCons(3, @[1, 2, 3])) == 7
doAssert runtimeIndexedFamilyIndex(mkVTCtor(3, @[1, 2, 3])) == 4
expectReject("typed vec tail wrong index",
  proc() = discard passAnyVT(4, mkVT(3, @[1, 2, 3])))
expectReject("typed vec compound scrutinee wrong index",
  proc() = discard passAnyVT(6, mkVTCons(3, @[1, 2, 3])))
expectReject("typed vec constructor payload wrong index",
  proc() = discard passAnyVT(3, mkVTCtor(3, @[1, 2, 3])))

# Dependent Sigma second-component family index folds over the
# first component with a tail-mentioning step.
eponymBlock:
  import "fixtures/runtime_indexed_family_payload_ctor_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(TFam)
  requireCompiled()
  proc sigTailDepth(s: Sig(xs: List Nat, TFam (
      listElim[Nat, lam(u: List Nat) => Nat](zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) =>
          add(length[Nat](tl), ih), xs)))): Nat =
    tFamElim (lam(i: Nat) => lam(node: TFam[i]) => Nat) (lam(xs: List Nat) => listElim Nat (lam(u: List Nat) => Nat) zero (lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add (length Nat tl) ih) xs) (lam(xs: List Nat) => lam(child: TFam[(listElim Nat (lam(u: List Nat) => Nat) zero (lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add (length Nat tl) ih) xs)]) => lam(ih: Nat) => suc(ih)) (listElim[Nat, lam(u: List Nat) => Nat](zero, lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => add(length[Nat](tl), ih), fst s)) (snd s)

doAssert sigTailDepth((@[1, 2, 3], mkT(@[1, 2, 3]))) == 3
expectReject("dependent sigma tail wrong index",
  proc() = discard sigTailDepth((@[1, 2], mkT(@[1, 2, 3]))))

echo "indexed-family payload constructor/tail/compound indices ok"
