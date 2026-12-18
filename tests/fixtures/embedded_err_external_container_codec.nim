import eponym_mac

# The Value codec fails closed for a container-of-other-family
# payload field (#581), as for a higher-order field: no
# runtimeValue wrapper is generated, so calling it does not
# compile.
eponymRuntimeBridgeTestBlock:
  import "runtime_plain_external_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Plain)
  proc mkLeaf(): Plain[zero] = pLeaf
  proc passPlain(n: Nat, p: Plain[n]): Plain[n] = p
  runtimeValue(passPlain)

discard passPlainV(0, mkLeaf())
