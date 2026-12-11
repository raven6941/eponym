## Negative fixture (#805): a seq-based callback result cannot flow
## into a literal-length Vec result position (array) without a
## conversion. Driven by tests/test_array_seq_callback_mismatch.sh.
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc makeArr(f: Pi(x: Nat, Vec[Nat, 2]), x: Nat): Vec[Nat, 2] =
    f x
  requireCompiled()

echo makeArr(proc(x: int): seq[int] {.closure.} = @[x, x + 1], 3)
