import eponym_mac
import eponym_embed

type RelationMatrix = seq[seq[int]]

eponymBlock:
  import "fixtures/runtime_indexed_relation.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeType(Mat, RelationMatrix)
  runtimeIndexedFamily(IndexedRelation)
  requireCompiled()

  proc validateRelation(n: Nat, value: IndexedRelation[n]):
      IndexedRelation[n] = value

export validateRelation
