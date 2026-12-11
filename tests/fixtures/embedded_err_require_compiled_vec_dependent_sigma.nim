import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  # A Bool first component with a conditional Vec length: the boundary
  # plan would have to run the eliminator over the bound value to learn
  # the expected length. Dependent Sigma admission (#805) covers Vec
  # length indices computed by Nat arithmetic over a runtime Nat first
  # component, or over Nat leaves projected (fst/snd) from a Sigma
  # first component — not eliminator applications over the bound value.
  proc packLen(p: Sig(b: Bool,
      Vec[Nat, boolElim(lam(u: Bool) => Nat, 1, 0, b)])): Nat =
    boolElim(lam(u: Bool) => Nat, 1, 0, fst p)
  requireCompiled()
