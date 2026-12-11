## Negative fixture (#805): a literal-length first-order Vec crosses as
## a Nim array and cannot flow into a seq-based callback position; the
## adapter must not copy it (no O(n) array/sequence conversion at any
## boundary). Driven by tests/test_array_seq_callback_mismatch.sh.
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc applyArr(f: Pi(xs: Vec[Nat, 2], Nat), xs: Vec[Nat, 2]): Nat =
    f xs
  requireCompiled()

echo applyArr(proc(xs: seq[int]): int {.closure.} = xs[0] + xs[1], [3, 4])
