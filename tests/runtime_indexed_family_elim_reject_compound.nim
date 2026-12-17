import eponym_mac
import std/options
eponymBlock:
  import "fixtures/runtime_indexed_family_elim_compound.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(BadCompoundFam)
  requireCompiled()
  proc mkBad(n: Nat): Nat = n
