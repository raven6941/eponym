## Deliberate implementation mistake for the indexed-tree demo
## (issue #925): a flatten that drops the right subtree. The result
## type `Vec[B, add(m, k)]` cannot be produced from the left
## flattening alone (`Vec[B, m]`), so checking rejects the
## definition -- the length invariant is enforced where the
## mistake is made, not at a downstream consumer.
import eponym_mac
import eponym_embed

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  import "../../examples/indexed_tree/tree.ep"
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(flattenDrop, Pi({A: Univ}, Pi({B: Univ},
      Pi({n: Nat}, Tree[A, n] -> (A -> B) -> Vec[B, n])))):
    clause([leaf(x), f], cons[B, 0](f(x), vecnil[B]()))
    clause([branch(m, k, l, r), f], flattenDrop(l, f))
