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

  proc makeRelationEmpty(): IndexedRelation[zero] = relationEmpty
  proc makeRelationNode(childIndex, resultIndex: Nat,
      child: IndexedRelation[childIndex], payload: Vec Nat childIndex):
      IndexedRelation[resultIndex] =
    relationNode(childIndex, resultIndex, child, payload)
  proc makeRelationMatVec(inputIndex, resultIndex: Nat,
      matrix: Mat[resultIndex, inputIndex],
      child: IndexedRelation[inputIndex]): IndexedRelation[resultIndex] =
    relationMatVec(inputIndex, resultIndex, matrix, child)

export makeRelationEmpty, makeRelationNode, makeRelationMatVec
