import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)

  # The exact same-index Nat/Vec callback has a flattened closure ABI and a
  # per-invocation adapter in the generated Phase 2 procedure.
  proc applyIndexedCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Int, n], Vec[Int, n])),
      n: Nat, xs: Vec[Int, n]): Vec[Int, n] = callback n xs

  requireCompiled()
