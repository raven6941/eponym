import eponym_mac

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/list.ep"
  import "list_dependent_callable.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  proc keepDependentCallbacks(values: List[Pi(n: Nat, Indexed[Nat, n])]):
      List[Pi(n: Nat, Indexed[Nat, n])] = values
  requireCompiled()
