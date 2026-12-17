import eponym_mac
import std/options
eponymBlock:
  import "fixtures/runtime_indexed_family_elim_elem.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(BadElemFam)
  requireCompiled()
  proc mkBad(n: Nat): Nat = n
