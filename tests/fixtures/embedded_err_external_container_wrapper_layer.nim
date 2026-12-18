import eponym_mac

eponymBlock:
  import "runtime_external_container_wrapper_layer.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(WrapL)
  runtimeIndexedFamily(PlainL)
  requireCompiled()
  proc passPlain(p: PlainL[zero]): PlainL[zero] = p

discard passPlain
