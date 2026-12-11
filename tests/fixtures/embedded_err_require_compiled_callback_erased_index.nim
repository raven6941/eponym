import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  # The length binder is used only in types, so quantity inference
  # erases it and the callback adapter has no host value to validate
  # the Vec length against.
  proc applyErasedVecCallback(n: Nat, f: Pi(xs: Vec[Nat, n], Nat),
                              xs: Vec[Nat, n]): Nat =
    f xs
  requireCompiled()
