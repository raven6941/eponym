import eponym_mac
import std/options
eponymBlock:
  import "fixtures/runtime_indexed_family_elim_scrutinee_lambda.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(BadScrutFam)
  requireCompiled()
  proc mkBad(n: Nat): Nat = n
