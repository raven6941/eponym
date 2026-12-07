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

  proc relationSize(n: Nat, value: IndexedRelation[n]): Nat =
    indexedRelationElim (lam(i: Nat) => lam(node: IndexedRelation[i]) => Nat) zero (lam(childIndex: Nat) => lam(resultIndex: Nat) => lam(child: IndexedRelation[childIndex]) => lam(childSize: Nat) => lam(payload: Vec Nat childIndex) => suc childSize) (lam(inputIndex: Nat) => lam(resultIndex: Nat) => lam(matrix: Mat[resultIndex, inputIndex]) => lam(child: IndexedRelation[inputIndex]) => lam(childSize: Nat) => suc childSize) n value

export makeRelationEmpty, makeRelationNode, makeRelationMatVec, relationSize
