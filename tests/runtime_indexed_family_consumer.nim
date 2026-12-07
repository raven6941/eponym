import eponym_mac
import eponym_embed
import fixtures/runtime_indexed_family_host

eponymBlock:
  import "fixtures/runtime_indexed_family_generic.ep"
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeVector(Vec)
  runtimeType(HostTokenType, HostToken)
  runtimeIndexedFamily(GenericIndexed)
  requireCompiled()

  proc passThrough(n: Nat, value: GenericIndexed[n]): GenericIndexed[n] =
    value

export passThrough
