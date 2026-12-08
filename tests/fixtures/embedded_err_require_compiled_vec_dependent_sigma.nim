import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Int, int)
  runtimeVector(Vec)

  proc sumIndices(m: Nat,
                  values: Vec[Sig(index: Nat, Vec[Int, index]), m]): Nat =
    vecElim[Sig(index: Nat, Vec[Int, index])](
      lam(i: Nat) => lam(xs: Vec[Sig(index: Nat, Vec[Int, index]), i]) => Nat,
      zero,
      lam(i: Nat) => lam(value: Sig(index: Nat, Vec[Int, index])) =>
        lam(tail: Vec[Sig(index: Nat, Vec[Int, index]), i]) =>
          lam(ih: Nat) => add(fst value, ih),
      m, values)
  requireCompiled()
