import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  # The first component is not a runtime Nat, so the Vec length index
  # `fst p` has no boundary denotation: dependent Sigma admission (#805)
  # covers only Nat first components with Vec-length dependence.
  proc packLen(p: Sig(q: Sig(Nat, Bool), Vec[Nat, fst q])): Nat =
    fst (fst p)
  requireCompiled()
