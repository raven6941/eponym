import eponym_mac
import eponym_embed

eponymBlock:
  import "runtime_indexed_fold_bad_motive.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(Tagged)
  runtimeIndexedFamily(TaggedFamily)
  requireCompiled()

  proc badMotive(n: Nat, value: TaggedFamily[n]): Tagged[n] =
    taggedFamilyElim (lam(i: Nat) => lam(node: TaggedFamily[i]) => Tagged[i]) (lam(i: Nat) => lam(value: Tagged[i]) => value) n value

discard badMotive
