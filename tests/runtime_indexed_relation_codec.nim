when defined(eponymRuntimeBridgeTests):
  import eponym_mac
  import eponym_embed

  type RelationMatrix = seq[seq[int]]

  eponymRuntimeBridgeTestBlock:
    import "fixtures/runtime_indexed_relation.ep"
    runtimeType(Nat, int)
    runtimeVector(Vec)
    runtimeType(Mat, RelationMatrix)
    runtimeIndexedFamily(IndexedRelation)

    proc relationCodecRoundTrip(n: Nat,
        value: IndexedRelation[n]): IndexedRelation[n] = value
    runtimeValue(relationCodecRoundTrip)

  export relationCodecRoundTrip
