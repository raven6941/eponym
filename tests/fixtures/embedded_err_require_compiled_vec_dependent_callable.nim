import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  proc keepDependentCallbacks(n: Nat,
      values: Vec[Pi(i: Nat, Vec[Nat, i]), n]):
      Vec[Pi(i: Nat, Vec[Nat, i]), n] = values
  requireCompiled()
