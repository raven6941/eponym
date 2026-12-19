## A runtime callable may determine a Vec length. When Bool conversion
## rebuilds the vector, the typed boundary must resolve the same recorded
## index plan as the direct boundary.
import eponym_mac
import eponym_embed

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc countBools(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero, lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => boolElim(lam(u: Bool) => Nat) (suc ih) ih x,
      n, xs)

  proc countAtCallbackLength(n: Nat, f: Pi(k: Nat, Nat),
      xs: Vec[Bool, (f n)]): Nat = countBools (f n) xs
  proc countAtSuccessorCallbackLength(n: Nat, f: Pi(k: Nat, Nat),
      xs: Vec[Bool, (f (suc n))]): Nat = countBools (f (suc n)) xs
  requireCompiled()

let sizeOf: proc(k: int): int {.closure.} = proc(k: int): int = k + 1

doAssert countAtCallbackLength(2, sizeOf, @[true, false, true]) == 2
doAssert eponymCompiledRepr_countAtCallbackLength(2, sizeOf,
  @[1, 0, 1]) == 2
doAssert countAtSuccessorCallbackLength(2, sizeOf,
  @[true, false, true, false]) == 2
doAssert eponymCompiledRepr_countAtSuccessorCallbackLength(2, sizeOf,
  @[1, 0, 1, 0]) == 2

for call in [
  proc() = discard countAtCallbackLength(2, sizeOf, @[true, false]),
  proc() = discard eponymCompiledRepr_countAtCallbackLength(2, sizeOf,
    @[1, 0])]:
  var rejected = false
  try:
    call()
  except ValueError:
    rejected = true
  doAssert rejected

let invalidNatResult: proc(k: int): int {.closure.} =
  proc(k: int): int = -1
for call in [
  proc() = discard countAtCallbackLength(2, invalidNatResult, @[]),
  proc() = discard eponymCompiledRepr_countAtCallbackLength(2,
    invalidNatResult, @[])]:
  var rejected = false
  try:
    call()
  except ValueError:
    rejected = true
  doAssert rejected

echo "test_vec_callback_index_plan: passed"
