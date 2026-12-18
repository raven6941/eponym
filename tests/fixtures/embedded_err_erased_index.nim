import eponym_mac

eponymBlock:
  import "runtime_erased_index.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(FamI)
  requireCompiled()
  proc passFam(n: Nat, t: FamI[n]): FamI[n] = t

discard passFam
