import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  # A Nat first component with an eliminator-computed Vec length:
  # the boundary plan would have to run the eliminator over the
  # bound value to learn the expected length. Dependent Sigma
  # admission (#805/#867) covers Vec length and indexed-family
  # indices computed by Nat arithmetic (suc/add/mul/natMin), `not`,
  # or a boolElim conditional over a runtime Nat/Bool first
  # component, or over leaves projected (fst/snd) from a Sigma
  # first component — not other eliminator applications over the
  # bound value.
  proc packLen(p: Sig(n: Nat,
      Vec[Nat, natElim(lam(u: Nat) => Nat, 1,
        lam(i: Nat) => lam(ih: Nat) => suc(ih), n)])): Nat =
    fst p
  requireCompiled()
