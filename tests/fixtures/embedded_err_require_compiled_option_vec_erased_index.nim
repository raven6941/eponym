import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/option.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)

  # The binder is erased by the checked definition, but an Option payload
  # still needs its value to validate the nested Vec length.
  proc keepOptionalVector(n: Nat, value: Option[Vec[Nat, n]]):
      Option[Vec[Nat, n]] = value
  requireCompiled()
