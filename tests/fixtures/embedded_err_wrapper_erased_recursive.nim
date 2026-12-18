import eponym_mac

eponymBlock:
  import "runtime_wrapper_erased_recursive.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(WrapR)
  runtimeIndexedFamily(TreeR)
  requireCompiled()
  proc passTree(n: Nat, t: TreeR[n]): TreeR[n] = t

discard passTree
