import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  # A stored-callback-computed Vec length: the boundary plan would
  # have to run host code over the bound value to learn the expected
  # length. Dependent Sigma admission (#805/#867) covers Vec length
  # and indexed-family indices computed by Nat arithmetic
  # (suc/add/mul/natMin), `not`, a boolElim conditional, or a
  # constant-motive natElim fold over a runtime Nat/Bool first
  # component, or over leaves projected (fst/snd) from a Sigma
  # first component -- not stored-callback applications over the
  # bound value.
  proc packLen(p: Sig(f: Pi(x: Nat, Nat), Vec[Nat, f(3)])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>
        lam(ih: Nat) => suc ih,
      (fst p)(3), snd p)
  requireCompiled()
