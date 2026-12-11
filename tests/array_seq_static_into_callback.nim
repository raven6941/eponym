## Negative fixture (#805): a pure (static) length binder gives the
## first-order Vec the array[n, T] representation, which likewise
## cannot flow into the seq-based callback. Driven by
## tests/test_array_seq_callback_mismatch.sh.
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc applyStatic(n: Nat, f: Pi(xs: Vec[Nat, n], Nat),
                   xs: Vec[Nat, n]): Nat =
    f xs
  requireCompiled()

echo applyStatic(2, proc(xs: seq[int]): int {.closure.} = xs[0] + xs[1],
  [3, 4])
