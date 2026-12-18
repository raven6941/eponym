import eponym_mac

eponymBlock:
  import "runtime_external_container_ho_leaf.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(WrapH)
  runtimeIndexedFamily(TreeH)
  requireCompiled()
  proc passTree(n: Nat, t: TreeH[n]): TreeH[n] = t

discard passTree
