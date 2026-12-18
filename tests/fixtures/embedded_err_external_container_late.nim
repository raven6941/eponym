import eponym_mac

eponymBlock:
  import "runtime_plain_external_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Plain)
  runtimeIndexedFamily(Fam)
  requireCompiled()
  proc passPlain(n: Nat, p: Plain[n]): Plain[n] = p

discard passPlain
