import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)

  # This dependent callback crosses the eponymBlock boundary as a Nim value.
  # The direct representation backend has no callback adapter that carries
  # and validates both Vec indices, so strict codegen must reject this wrapper.
  proc applyIndexedCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Int, n], Vec[Int, n])),
      n: Nat, xs: Vec[Int, n]): Vec[Int, n] = callback n xs

  requireCompiled()
