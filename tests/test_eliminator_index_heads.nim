## Eliminator-computed dependent indices, other heads and
## dependent motives (#581 Gate 3 missing plumbing).
##
## `optionElim`/`listElim`/`vecElim` over a denoted container
## value and `eqElim` (value is its base branch) now admit in the
## dependent index positions constant-motive `natElim` admitted
## in #964, as does a `natElim` whose motive is dependent or a
## defined function: the motive is never evaluated, the branches
## classify in the shared index language, and both boundaries
## evaluate the same obligation from values already present.
## Wrong-length/wrong-index values reject typed and direct. A
## stored callback computing the index stays fail-closed;
## tail-value steps and compound scrutinees are covered by
## test_indexed_family_payload_ctor_indices.nim.
import eponym_mac
import eponym_embed
import std/options

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

# optionElim / vecElim / eqElim / defined-motive natElim lengths.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/eq.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc optSum(s: Sig(o: Option Nat, Vec[Nat,
      optionElim[Nat, lam(u: Option Nat) => Nat](
        zero, lam(x: Nat) => suc x, o)])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      optionElim[Nat, lam(u: Option Nat) => Nat](
        zero, lam(x: Nat) => suc x, fst s),
      snd s)

  proc vecLenSum(s: Sig(n: Nat, Sig(xs: Vec[Nat, n], Vec[Nat,
      vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
        zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => suc ih,
        n, xs)]))): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
        zero,
        lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
          lam(ih: Nat) => suc ih,
        fst s, fst (snd s)),
      snd (snd s))

  # Bool elements: the step condition reads the element through
  # the canonical carrier at both boundaries.
  proc vecBoolCount(s: Sig(n: Nat, Sig(xs: Vec[Bool, n], Vec[Nat,
      vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
        zero,
        lam(i: Nat) => lam(y: Bool) => lam(t: Vec[Bool, i]) =>
          lam(ih: Nat) =>
            add (boolElim[lam(b: Bool) => Nat](suc zero, zero, y)) ih,
        n, xs)]))): Nat =
    fst s

  # eqElim with a dependent motive: the index is the base branch.
  proc eqSum(s: Sig(n: Nat, Vec[Nat,
      eqElim[Nat, n](lam(z: Nat) => lam(q: Eq[Nat, n, z]) => Nat,
        suc(n), n, refl[Nat, n]())])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      eqElim[Nat, fst s](
        lam(z: Nat) => lam(q: Eq[Nat, fst s, z]) => Nat,
        suc(fst s), fst s, refl[Nat, fst s]()),
      snd s)

  # Defined motive: not a syntactic constant lambda.
  proc natMotive(k: Nat): Univ = Nat
  proc depMotiveSum(s: Sig(n: Nat, Vec[Nat,
      natElim[natMotive](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      natElim[natMotive](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), fst s),
      snd s)
  requireCompiled()

doAssert optSum((some(2), @[10, 20, 30])) == 60
doAssert eponymCompiledRepr_optSum((some(2), @[10, 20, 30])) == 60
doAssert optSum((none(int), newSeq[int]())) == 0
doAssert rejects(proc() = discard optSum((some(2), @[10, 20])))
doAssert rejects(
  proc() = discard eponymCompiledRepr_optSum((some(2), @[10, 20])))

doAssert vecLenSum((2, (@[1, 2], @[10, 20]))) == 30
doAssert eponymCompiledRepr_vecLenSum((2, (@[1, 2], @[10, 20]))) == 30
doAssert rejects(proc() = discard vecLenSum((2, (@[1, 2], @[10]))))
doAssert rejects(
  proc() = discard eponymCompiledRepr_vecLenSum((2, (@[1, 2], @[10]))))

doAssert vecBoolCount((3, (@[true, false, true], @[10, 20]))) == 3
doAssert eponymCompiledRepr_vecBoolCount(
  (3, (@[true, false, true], @[10, 20]))) == 3
doAssert rejects(
  proc() = discard vecBoolCount((3, (@[true, false, true], @[10]))))
doAssert rejects(proc() = discard eponymCompiledRepr_vecBoolCount(
  (3, (@[true, false, true], @[10]))))

doAssert eqSum((2, @[10, 20, 30])) == 60
doAssert eponymCompiledRepr_eqSum((2, @[10, 20, 30])) == 60
doAssert rejects(proc() = discard eqSum((2, @[10, 20])))
doAssert rejects(proc() = discard eponymCompiledRepr_eqSum((2, @[10, 20])))

doAssert depMotiveSum((2, @[1, 2, 3, 4])) == 10
doAssert eponymCompiledRepr_depMotiveSum((2, @[1, 2, 3, 4])) == 10
doAssert rejects(proc() = discard depMotiveSum((2, @[1, 2, 3])))
doAssert rejects(
  proc() = discard eponymCompiledRepr_depMotiveSum((2, @[1, 2, 3])))

# listElim family index and dependent callable, Bool optionElim
# family index, literal child-index IH folds.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_literal_child.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeList(List)
  runtimeOption(Option)
  runtimeIndexedFamily(LFam)
  runtimeIndexedFamily(BFam)
  runtimeIndexedFamily(ZFam)

  proc mkEmpty(): LFam[zero] = lEmpty
  proc mkNode(n: Nat, c: LFam[n]): LFam[suc(n)] = lNode(n, c)

  proc listFamDepth(s: Sig(xs: List Nat, LFam (
      listElim[Nat, lam(u: List Nat) => Nat](
        zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => suc ih,
        xs)))): Nat =
    lFamElim (lam(i: Nat) => lam(node: LFam[i]) => Nat) zero (lam(k: Nat) => lam(child: LFam[k]) => lam(ih: Nat) => suc ih) (listElim[Nat, lam(u: List Nat) => Nat]( zero, lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => suc ih, fst s)) (snd s)

  proc applyListFam(f: Pi(xs: List Nat, LFam (
      listElim[Nat, lam(u: List Nat) => Nat](
        zero,
        lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => suc ih,
        xs))), xs: List Nat): Nat =
    lFamElim (lam(i: Nat) => lam(node: LFam[i]) => Nat) zero (lam(k: Nat) => lam(child: LFam[k]) => lam(ih: Nat) => suc ih) (listElim[Nat, lam(u: List Nat) => Nat]( zero, lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => suc ih, xs)) (f (xs))

  proc optFlagDepth(s: Sig(o: Option Nat, BFam (
      optionElim[Nat, lam(u: Option Nat) => Bool](
        false, lam(x: Nat) => true, o)))): Nat =
    bFamElim (lam(i: Bool) => lam(node: BFam[i]) => Nat) (lam(x: Nat) => suc zero) (lam(child: BFam[true]) => lam(ih: Nat) => suc ih) (optionElim[Nat, lam(u: Option Nat) => Bool]( false, lam(x: Nat) => true, fst s)) (snd s)

  proc mkOn(x: Nat): BFam[true] = bOn(x)
  proc mkBWrap(c: BFam[true]): BFam[false] = bWrap(c)
  proc bDepth(c: BFam[false]): Nat =
    bFamElim (lam(i: Bool) => lam(node: BFam[i]) => Nat) (lam(x: Nat) => suc zero) (lam(child: BFam[true]) => lam(ih: Nat) => suc ih) false c
  proc mkZEmpty(): ZFam[zero] = zEmpty
  proc mkZWrap(c: ZFam[zero]): ZFam[1] = zWrap(c)
  proc zDepth(c: ZFam[1]): Nat =
    zFamElim (lam(i: Nat) => lam(node: ZFam[i]) => Nat) zero (lam(child: ZFam[zero]) => lam(ih: Nat) => suc ih) 1 c
  requireCompiled()

let node2 = mkNode(1, mkNode(0, mkEmpty()))
doAssert listFamDepth((@[1, 2], node2)) == 2
doAssert eponymCompiledRepr_listFamDepth((@[1, 2], node2)) == 2
doAssert rejects(proc() = discard listFamDepth((@[1], node2)))
doAssert rejects(
  proc() = discard eponymCompiledRepr_listFamDepth((@[1], node2)))

let makeNode = proc(xs: seq[int]): auto = node2
doAssert applyListFam(makeNode, @[1, 2]) == 2
doAssert eponymCompiledRepr_applyListFam(makeNode, @[1, 2]) == 2
let makeWrong = proc(xs: seq[int]): auto = mkNode(0, mkEmpty())
doAssert rejects(proc() = discard applyListFam(makeWrong, @[1, 2]))
doAssert rejects(proc() = discard eponymCompiledRepr_applyListFam(makeWrong, @[1, 2]))

doAssert optFlagDepth((some(3), mkOn(5))) == 1
doAssert eponymCompiledRepr_optFlagDepth((some(3), mkOn(5))) == 1
doAssert optFlagDepth((none(int), mkBWrap(mkOn(5)))) == 2
doAssert rejects(proc() = discard optFlagDepth((none(int), mkOn(5))))
doAssert rejects(
  proc() = discard eponymCompiledRepr_optFlagDepth((none(int), mkOn(5))))

doAssert bDepth(mkBWrap(mkOn(5))) == 2
doAssert eponymCompiledRepr_bDepth(mkBWrap(mkOn(5))) == 2
doAssert rejects(proc() = discard bDepth(mkOn(5)))
doAssert rejects(proc() = discard eponymCompiledRepr_bDepth(mkOn(5)))

doAssert zDepth(mkZWrap(mkZEmpty())) == 1
doAssert eponymCompiledRepr_zDepth(mkZWrap(mkZEmpty())) == 1
doAssert rejects(proc() = discard zDepth(mkZEmpty()))
doAssert rejects(proc() = discard eponymCompiledRepr_zDepth(mkZEmpty()))

echo "eliminator index heads ok"
