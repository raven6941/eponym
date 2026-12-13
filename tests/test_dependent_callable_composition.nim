## A supported dependent Vec callback also composes as an Option payload.
import std/options
import eponym_mac

type DepVecFn = proc(n: int, xs: seq[int]): seq[int] {.closure.}

proc identityVec(n: int, xs: seq[int]): seq[int] = xs
proc wrongLengthVec(n: int, xs: seq[int]): seq[int] = @[]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc sumVec(n: Nat, xs: Vec[Nat, n]): Nat =
    vecElim[Nat, lam(i: Nat) => lam(rest: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add x ih,
      n, xs)

  proc applyOptional(n: Nat, xs: Vec[Nat, n],
      f: Option[Pi(k: Nat, Pi(ys: Vec[Nat, k], Vec[Nat, k]))]): Nat =
    optionElim[Pi(k: Nat, Pi(ys: Vec[Nat, k], Vec[Nat, k])),
      lam(opt: Option (Pi(k: Nat, Pi(ys: Vec[Nat, k], Vec[Nat, k])))) => Nat](
      zero,
      lam(callback: Pi(k: Nat, Pi(ys: Vec[Nat, k], Vec[Nat, k]))) =>
        sumVec n (callback n xs),
      f)
  requireCompiled()

let identity: DepVecFn = identityVec
doAssert applyOptional(2, @[10, 20], none(DepVecFn)) == 0
doAssert eponymCompiledRepr_applyOptional(2, @[10, 20], none(DepVecFn)) == 0
doAssert applyOptional(2, @[10, 20], some(identity)) == 30
doAssert eponymCompiledRepr_applyOptional(2, @[10, 20], some(identity)) == 30

let wrong: DepVecFn = wrongLengthVec
for invoke in [
    proc() = discard applyOptional(2, @[10, 20], some(wrong)),
    proc() = discard eponymCompiledRepr_applyOptional(2, @[10, 20], some(wrong))]:
  var rejected = false
  try:
    invoke()
  except ValueError:
    rejected = true
  doAssert rejected

echo "test_dependent_callable_composition: dependent callback Option passed"
