import eponym_mac
import std/options
eponymBlock:
  import "fixtures/runtime_indexed_family_elim_tail.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(BadTailFam)
  requireCompiled()
  proc mkBad(n: Nat): Nat = n
