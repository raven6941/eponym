## Dependent callable signatures and Pi payloads, general form (#868).
##
## Probe matrix (typed and direct, this suite pins the admitted rows):
## - dependent later argument, scalar result:
##   `Pi(n: Nat, Pi(xs: Vec[Nat, n], Nat))` -- admitted (was rejected;
##   only the exact `Vec[A,k] -> Vec[B,k]` telescope admitted before)
## - dependent result: `Pi(n: Nat, Vec[Nat, n])` -- admitted
## - dependent Sigma result: `Pi(n: Nat, Sig(Vec[Nat, n], Bool))`
## - Pi payload in Vec / Option / Sigma, plain and dependent
## - Pi payload in List (plain; List+Vec in one block is blocked by
##   qualified imports, #898 -- the `nil`/`cons` collision)
## - dependent Sigma carrying a callable: `Sig(n, Pi(xs: Vec[Nat,n], Nat))`
## - dependent record field callable: field `f: Pi(xs: Vec[Nat, length], Nat)`
## - definition returning a dependent Pi, lambda and bare eta forms
##   (`= f`, `= replicateZeros`): binders the body does not consume
##   with a spelled lambda cross at runtime so the invocation
##   adapter validates per call, as in the lambda form
## The invocation adapter validates every dependent index per call
## against the actual argument; a host callback returning a
## wrong-length Vec rejects on invocation at both boundaries.
import std/options
import eponym_mac

type DepFn = proc(n: int, xs: seq[int]): int {.closure.}
type MakeFn = proc(n: int): seq[int] {.closure.}

proc sumHost(n: int, xs: seq[int]): int =
  for x in xs: result += x
proc makeHost(n: int): seq[int] =
  for i in 0 ..< n: result.add(i + 1)
proc makeWrong(n: int): seq[int] = @[1]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  import "../lib/bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc sumVec(n: Nat, xs: Vec[Nat, n]): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      n, xs)

  # Dependent later argument, scalar result.
  proc applyDep(f: Pi(n: Nat, Pi(xs: Vec[Nat, n], Nat))): Nat =
    f 2 (cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())))
  # Dependent result.
  proc applyMake(f: Pi(n: Nat, Vec[Nat, n])): Nat = sumVec 3 (f 3)
  # Dependent Sigma result.
  proc applyMakePair(f: Pi(n: Nat, Sig(Vec[Nat, n], Bool))): Nat =
    sumVec 2 (fst (f 2))
  # Pi payloads: Vec and Option of dependent callable, Sigma of Pi.
  proc applyFirstDep(fs: Vec[Pi(n: Nat, Vec[Nat, n]), 1]): Nat =
    vecElim[Pi(n: Nat, Vec[Nat, n]),
      lam(i: Nat) => lam(ys: Vec[Pi(n: Nat, Vec[Nat, n]), i]) => Nat](
      zero,
      lam(i: Nat) => lam(g: Pi(n: Nat, Vec[Nat, n])) =>
        lam(t: Vec[Pi(n: Nat, Vec[Nat, n]), i]) => lam(ih: Nat) =>
          sumVec 2 (g 2),
      1, fs)
  proc applyOptDep(f: Option[Pi(n: Nat, Vec[Nat, n])]): Nat =
    optionElim[Pi(n: Nat, Vec[Nat, n]),
      lam(x: Option (Pi(n: Nat, Vec[Nat, n]))) => Nat](
      zero, lam(g: Pi(n: Nat, Vec[Nat, n])) => sumVec 2 (g 2), f)
  proc applySigmaPi(s: Sig(Pi(n: Nat, Vec[Nat, n]), Bool)): Nat =
    sumVec 2 (fst s 2)
  # Dependent Sigma carrying a callable over its first component.
  proc applySigmaDep(s: Sig(n: Nat, Pi(xs: Vec[Nat, n], Nat)),
                     xs: Vec[Nat, fst s]): Nat =
    snd s xs
  # Computed dependent result index.
  proc applySuc(f: Pi(n: Nat, Pi(xs: Vec[Nat, n], Vec[Nat, suc(n)]))): Nat =
    sumVec 3 (f 2 (cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]()))))
  # Definition returning a dependent Pi.
  proc returnDep(f: Pi(n: Nat, Vec[Nat, n])): Pi(n: Nat, Vec[Nat, n]) =
    lam(n: Nat) => f n
  # Bare eta form: the returned function value itself, no lambda.
  proc returnDepBare(f: Pi(n: Nat, Vec[Nat, n])): Pi(n: Nat, Vec[Nat, n]) = f
  proc replicateZeros(n: Nat): Vec[Nat, n] =
    natElim[lam(k: Nat) => Vec[Nat, k]](
      vecnil[Nat](),
      lam(k: Nat) => lam(ih: Vec[Nat, k]) => cons[Nat, k](zero, ih),
      n)
  # Bare eta returning a definition itself.
  proc returnMake(): Pi(n: Nat, Vec[Nat, n]) = replicateZeros
  # Bare eta with a dependent later domain and a dependent Sigma result.
  proc returnDepLaterBare(f: Pi(n: Nat, Pi(xs: Vec[Nat, n], Nat))):
      Pi(n: Nat, Pi(xs: Vec[Nat, n], Nat)) = f
  proc returnDepPairBare(f: Pi(n: Nat, Sig(Vec[Nat, n], Bool))):
      Pi(n: Nat, Sig(Vec[Nat, n], Bool)) = f
  requireCompiled()

# Dependent record field callable, separate block (record mapping).
type SizedFn = object
  length: int
  f: proc(xs: seq[int]): int {.closure.}

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  record(SizedFnRec):
    field(length, Nat)
    field(f, Pi(xs: Vec[Nat, length], Nat))
  runtimeType(SizedFnRec, SizedFn)
  proc applyRec(r: SizedFnRec, xs: Vec[Nat, r.length]): Nat = r.f xs
  requireCompiled()

let dep: DepFn = sumHost
doAssert applyDep(dep) == 30
doAssert eponymCompiledRepr_applyDep(dep) == 30

let make: MakeFn = makeHost
doAssert applyMake(make) == 6
doAssert eponymCompiledRepr_applyMake(make) == 6
doAssert applyFirstDep([make]) == 3
doAssert eponymCompiledRepr_applyFirstDep([make]) == 3
doAssert applyOptDep(some(make)) == 3
doAssert applyOptDep(none(MakeFn)) == 0
doAssert applySigmaPi((make, true)) == 3
doAssert returnDep(make)(2) == @[1, 2]
doAssert eponymCompiledRepr_returnDep(make, 2) == @[1, 2]  # flattened ABI
# Bare eta forms cross the same boundary with the same validation.
doAssert returnDepBare(make)(2) == @[1, 2]
doAssert eponymCompiledRepr_returnDepBare(make, 2) == @[1, 2]
doAssert returnMake()(3) == @[0, 0, 0]
doAssert eponymCompiledRepr_returnMake(3) == @[0, 0, 0]
doAssert returnDepLaterBare(dep)(2, @[10, 20]) == 30
doAssert eponymCompiledRepr_returnDepLaterBare(dep, 2, @[10, 20]) == 30
let pairFn = proc(n: int): (seq[int], bool) {.closure.} = (makeHost(n), true)
doAssert returnDepPairBare(pairFn)(2) == (@[1, 2], true)
doAssert eponymCompiledRepr_returnDepPairBare(pairFn, 2) == (@[1, 2], true)

# Wrong-length dependent result rejects per invocation, both boundaries.
let wrong: MakeFn = makeWrong
for invoke in [
    proc() = discard applyMake(wrong),
    proc() = discard eponymCompiledRepr_applyMake(wrong),
    proc() = discard applyOptDep(some(wrong)),
    proc() = discard returnDep(wrong)(3),
    proc() = discard returnDepBare(wrong)(3),
    proc() = discard eponymCompiledRepr_returnDepBare(wrong, 3),
    proc() = discard returnDepLaterBare(dep)(3, @[10, 20]),
    proc() = discard eponymCompiledRepr_returnDepLaterBare(dep, 3, @[10, 20]),
    proc() = discard returnDepPairBare(
      proc(n: int): (seq[int], bool) {.closure.} = (@[1], true))(3),
    proc() = discard returnMake()(-1),
    proc() = discard eponymCompiledRepr_returnMake(-1)]:
  var rejected = false
  try:
    invoke()
  except ValueError:
    rejected = true
  doAssert rejected

let depSigma: tuple[n: int, f: proc(xs: seq[int]): int {.closure.}] =
  (2, proc(xs: seq[int]): int {.closure.} = xs[0] + xs[1])
doAssert applySigmaDep(depSigma, @[10, 20]) == 30
doAssert eponymCompiledRepr_applySigmaDep(depSigma, @[10, 20]) == 30
doAssert applySuc(proc(n: int, xs: seq[int]): seq[int] {.closure.} =
  xs & @[30]) == 60
doAssert applyMakePair(proc(n: int): (seq[int], bool) {.closure.} =
  (makeHost(n), true)) == 3

let rec = SizedFn(length: 2,
  f: proc(xs: seq[int]): int {.closure.} = xs[0] + xs[1])
doAssert applyRec(rec, @[10, 20]) == 30
doAssert eponymCompiledRepr_applyRec(rec, @[10, 20]) == 30

echo "test_dependent_callable_signatures: dependent callable checks passed"
