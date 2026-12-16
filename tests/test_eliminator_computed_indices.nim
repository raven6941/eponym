## Eliminator-computed dependent indices (#581 Gate 3 classification:
## invariant carrier with an evaluable obligation).
##
## A Vec length / indexed-family index computed by `natElim` over
## the bound value -- constant Nat/Bool motive, branches and
## scrutinee in the shared index language -- now admits in the
## dependent positions that previously rejected it by name:
## dependent callable codomains, dependent Sigma/record fields,
## and family signature indices. The fold evaluates through the
## shared `NatIndexPlan` (`nipNatElim`) at both boundaries, like a
## defined-function index; wrong lengths/indices reject typed and
## direct. Plain (non-dependent) Vec length positions already
## admitted the shape through compiled index evaluation.
import eponym_mac
import eponym_embed

type MakeBoolFn = proc(n: int): seq[bool] {.closure.}

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  proc sumVec(n: Nat, xs: Vec[Nat, n]): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      n, xs)

  # Dependent callable result: length is the natElim double of n,
  # with converting Bool elements so the typed adapter resolves
  # the recorded elim template.
  proc applyElimMake(
      f: Pi(n: Nat, Vec[Bool, natElim[lam(k: Nat) => Nat](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)])): Nat =
    boolElim[lam(b: Bool) => Nat](
      suc zero, zero,
      vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Bool](
        false,
        lam(i: Nat) => lam(y: Bool) => lam(t: Vec[Bool, i]) =>
          lam(ih: Bool) => y,
        natElim[lam(k: Nat) => Nat](
          zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), 2),
        f 2))

  # Dependent later argument whose length is eliminator-computed.
  proc applyElimArg(
      f: Pi(n: Nat, Pi(xs: Vec[Nat, natElim[lam(k: Nat) => Nat](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)],
        Nat)),
      n: Nat,
      xs: Vec[Nat, natElim[lam(k: Nat) => Nat](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)]): Nat =
    f n xs

  # Dependent Sigma: second component length folds over the first.
  proc sigmaElimSum(
      s: Sig(n: Nat, Vec[Nat, natElim[lam(k: Nat) => Nat](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), n)])): Nat =
    sumVec (natElim[lam(k: Nat) => Nat](
      zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), fst s)) (snd s)

  requireCompiled()


eponymBlock:
  import "fixtures/runtime_indexed_family_arithmetic.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  proc mkEmpty(): Fam[zero] = famEmpty
  proc mkNode(n: Nat, x: Nat, c: Fam[n]): Fam[suc(n)] =
    famNode(n, x, c)
  proc passElimFam(n: Nat, c: Fam (natElim[lam(k: Nat) => Nat](suc zero, lam(k: Nat) => lam(ih: Nat) => suc ih, n))):
      Fam (natElim[lam(k: Nat) => Nat](suc zero, lam(k: Nat) => lam(ih: Nat) => suc ih, n)) = c
  proc checkElimFam(n: Nat, c: Fam (natElim[lam(k: Nat) => Nat](
      suc zero, lam(k: Nat) => lam(ih: Nat) => suc ih, n))): Nat =
    suc (famElim (lam(i: Nat) => lam(node: Fam[i]) => Nat) zero (lam(k: Nat) => lam(x: Nat) => lam(child: Fam[k]) => lam(ih: Nat) => suc(ih)) (lam(k: Nat) => lam(m: Nat) => lam(child: Fam[k]) => lam(ih: Nat) => ih) (lam(k: Nat) => lam(m: Nat) => lam(cells: Vec Nat (mul k m)) => mul(k, m)) (natElim[lam(k: Nat) => Nat](suc zero, lam(k: Nat) => lam(ih: Nat) => suc ih, n)) c)
  requireCompiled()

eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc passElimFlag(n: Nat, c: Flag (natElim[lam(k: Nat) => Bool](true, lam(k: Nat) => lam(ih: Bool) => false, n))):
      Flag (natElim[lam(k: Nat) => Bool](true, lam(k: Nat) => lam(ih: Bool) => false, n)) = c
  proc checkElimFlag(n: Nat, c: Flag (natElim[lam(k: Nat) => Bool](
      true, lam(k: Nat) => lam(ih: Bool) => false, n))): Nat =
    suc (flagElim (lam(i: Bool) => lam(node: Flag[i]) => Nat) zero (lam(x: Nat) => suc(x)) (lam(k: Bool) => lam(child: Flag[k]) => lam(ih: Nat) => suc(ih)) (natElim[lam(k: Nat) => Bool](true, lam(k: Nat) => lam(ih: Bool) => false, n)) c)
  requireCompiled()

# Dependent record field whose length folds over an earlier field.
type SizedElim = object
  length: int
  values: seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  record(SizedElimRec):
    field(length, Nat)
    field(values, Vec[Nat, natElim[lam(k: Nat) => Nat](
      zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), length)])
  runtimeType(SizedElimRec, SizedElim)
  proc recElimSum(r: SizedElimRec): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      natElim[lam(k: Nat) => Nat](
        zero, lam(k: Nat) => lam(ih: Nat) => suc (suc ih), r.length),
      r.values)
  requireCompiled()

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

let makeBools: MakeBoolFn = proc(n: int): seq[bool] =
  result = @[]
  for i in 0 ..< 2 * n: result.add(i == 0)
doAssert applyElimMake(makeBools) == 1
doAssert eponymCompiledRepr_applyElimMake(makeBools) == 1
let makeWrong: MakeBoolFn = proc(n: int): seq[bool] = @[true]
doAssert rejects(proc() = discard applyElimMake(makeWrong))
doAssert rejects(
  proc() = discard eponymCompiledRepr_applyElimMake(makeWrong))

let sumHost = proc(n: int, xs: seq[int]): int =
  for x in xs: result += x
doAssert applyElimArg(sumHost, 2, @[10, 20, 30, 40]) == 100
doAssert eponymCompiledRepr_applyElimArg(
  sumHost, 2, @[10, 20, 30, 40]) == 100
doAssert rejects(proc() = discard applyElimArg(sumHost, 2, @[10, 20]))
doAssert rejects(proc() = discard eponymCompiledRepr_applyElimArg(
  sumHost, 2, @[10, 20]))

doAssert sigmaElimSum((2, @[1, 2, 3, 4])) == 10
doAssert eponymCompiledRepr_sigmaElimSum((2, @[1, 2, 3, 4])) == 10
doAssert rejects(proc() = discard sigmaElimSum((2, @[1, 2, 3])))
doAssert rejects(
  proc() = discard eponymCompiledRepr_sigmaElimSum((2, @[1, 2, 3])))

let node = mkNode(0, 5, mkEmpty())
doAssert runtimeIndexedFamilyIndex(passElimFam(0, node)) == 1
doAssert checkElimFam(0, node) == 2
doAssert eponymCompiledRepr_checkElimFam(0, node) == 2
doAssert rejects(proc() = discard passElimFam(1, node))
doAssert rejects(proc() = discard checkElimFam(1, node))
doAssert rejects(
  proc() = discard eponymCompiledRepr_checkElimFam(1, node))

let on = mkOn(7)
doAssert runtimeIndexedFamilyIndex(passElimFlag(0, on)) == 1
doAssert checkElimFlag(0, on) == 9
doAssert eponymCompiledRepr_checkElimFlag(0, on) == 9
doAssert rejects(proc() = discard passElimFlag(1, on))
doAssert rejects(proc() = discard checkElimFlag(1, on))
doAssert rejects(
  proc() = discard eponymCompiledRepr_checkElimFlag(1, on))

doAssert recElimSum(SizedElim(length: 2, values: @[1, 2, 3, 4])) == 10
doAssert eponymCompiledRepr_recElimSum(
  SizedElim(length: 2, values: @[1, 2, 3, 4])) == 10
doAssert rejects(proc() = discard recElimSum(
  SizedElim(length: 2, values: @[1, 2, 3])))
doAssert rejects(proc() = discard eponymCompiledRepr_recElimSum(
  SizedElim(length: 2, values: @[1, 2, 3])))

echo "eliminator-computed indices ok"
