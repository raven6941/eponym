import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_nested_list_scalar.ep"
  runtimeType(Nat, int)
  runtimeList(List)
  runtimeIndexedFamily(ScalarListBox)
  proc scalarListBox(n: Nat, values: List Nat): ScalarListBox[n] =
    listBox n values
  proc scalarListBoxIdentity(n: Nat,
      value: ScalarListBox[n]): ScalarListBox[n] = value
  requireCompiled()

export scalarListBox, scalarListBoxIdentity
