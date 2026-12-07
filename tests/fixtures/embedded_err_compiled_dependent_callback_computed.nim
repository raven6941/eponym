import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)
  proc applyIndexedCallback(
      callback: Pi(n: Nat, Pi(xs: Vec[Int, n], Vec[Int, suc(n)])),
      n: Nat, xs: Vec[Int, n]): Vec[Int, suc(n)] = callback n xs
  requireCompiled()
