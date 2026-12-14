import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)

  proc classifyFlag(b: Bool): Nat =
    boolElim(lam(x: Bool) => Nat, zero, suc zero, b)
  requireCompiled()
