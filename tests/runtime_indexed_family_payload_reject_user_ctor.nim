import eponym_mac
import std/options
eponymBlock:
  import "fixtures/runtime_indexed_family_payload_user_ctor.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(BadCtorFam)
  requireCompiled()
  proc mkBad(n: Nat): Nat = n
