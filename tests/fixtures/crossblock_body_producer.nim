import eponym_mac
eponymBlock:
  requireCompiled()
  import "crossblock_body_fixture.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  proc useA(n: Nat, xs: Vec[Bool, n]): Nat = countTrue(n, xs)
