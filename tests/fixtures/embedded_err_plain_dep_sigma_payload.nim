import eponym_mac

eponymBlock:
  import "runtime_plain_dep_sigma_payload.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(BoxP)
  requireCompiled()
  proc passBox(b: BoxP): BoxP = b

discard passBox
