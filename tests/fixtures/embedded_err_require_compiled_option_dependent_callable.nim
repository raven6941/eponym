import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  import "../../lib/option.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  proc keepDependentOptionalCallbacks(f:
      Option[Pi(i: Nat, Vec[Nat, i])]):
      Option[Pi(i: Nat, Vec[Nat, i])] = f
  requireCompiled()
