import eponym_mac

eponymBlock:
  import "runtime_wrapper_plain_dep_sigma_payload.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapP)
  runtimeIndexedFamily(TreeP)
  requireCompiled()
  proc passTree(n: Nat, t: TreeP[n]): TreeP[n] = t

discard passTree
