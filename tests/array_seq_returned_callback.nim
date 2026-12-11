## Negative fixture (#805): a returned callback whose literal Vec
## domain would need the array formal cannot be adapted to the
## seq-based closure shape without a conversion. Driven by
## tests/test_array_seq_callback_mismatch.sh.
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc retLit(f: Pi(xs: Vec[Nat, 2], Nat)): Pi(xs: Vec[Nat, 2], Nat) =
    lam(ys: Vec[Nat, 2]) => add (f ys) 1
  requireCompiled()

let g = retLit(proc(xs: seq[int]): int {.closure.} = xs[0] + xs[1])
echo g(@[3, 4])
