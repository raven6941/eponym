import eponym_mac

eponymBlock:
  import "runtime_wrapper_erased_member.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(WrapM)
  runtimeIndexedFamily(TreeM)
  requireCompiled()
  proc passTree(n: Nat, t: TreeM[n]): TreeM[n] = t

discard passTree
