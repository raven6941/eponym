import eponym_mac

eponymBlock:
  import "runtime_external_container_parameterized.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamily(PFam)
  runtimeIndexedFamily(PlainP)
  requireCompiled()
  proc passPlain(p: PlainP[zero]): PlainP[zero] = p

discard passPlain
