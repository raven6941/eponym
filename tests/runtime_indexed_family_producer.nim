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

  proc makeEmpty(): GenericIndexed[zero] = genericEmpty
  proc makeScalar(n: Nat, value: Float): GenericIndexed[n] =
    genericScalar(n, value)
  proc makeVector(n: Nat, values: Vec Float n): GenericIndexed[n] =
    genericVector(n, values)
  proc makeOpaque(n: Nat, token: HostTokenType): GenericIndexed[n] =
    genericOpaque(n, token)
  proc makePair(n: Nat, left, right: GenericIndexed[n]): GenericIndexed[n] =
    genericPair(n, left, right)

export makeEmpty, makeScalar, makeVector, makeOpaque, makePair
