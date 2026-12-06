import eponym_mac

type FVec = seq[float32]

eponymBlock:
  import "runtime_indexed_vector_data.ep"
  runtimeType(Nat, int)
  runtimeType(VectorData, FVec)
  runtimeIndexedNat(IndexVectorDataCell)
