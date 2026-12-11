## Negative fixture (#805): an existing array-representation Vec value
## returned from an eliminator branch where the dependent Sigma
## component expects a seq must fail closed with a named diagnostic;
## no array/seq coercion is inserted. Driven by
## tests/test_elim_branch_array_seq_mismatch.sh.
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc makeBad(xs: Vec[Nat, 2], b: Bool): Sig(k: Nat, Vec[Nat, k]) =
    (2, boolElim(lam(x: Bool) => Vec[Nat, 2], xs, xs, b))
  requireCompiled()

echo makeBad([1, 2], true)
