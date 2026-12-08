import eponym_mac
import eponym_embed
import runtime_nested_record_scalar_host

eponymBlock:
  import "fixtures/runtime_nested_record_scalar.ep"
  record(ScalarCell):
    field(value, Nat)
    field(enabled, Bool)
    field(nestedValues, List Nat)
    field(pair, Sig(Nat, Bool))
  data(ScalarRecordBox, Nat -> Univ):
    proc scalarRecordBox(n: Nat, cell: ScalarCell): ScalarRecordBox[n]
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)
  runtimeType(ScalarCell, HostScalarCell)
  runtimeIndexedFamily(ScalarRecordBox)
  proc makeScalarRecordBox(n: Nat,
      cell: ScalarCell): ScalarRecordBox[n] = scalarRecordBox n cell
  proc copyScalarRecordBox(n: Nat,
      value: ScalarRecordBox[n]): ScalarRecordBox[n] = value
  requireCompiled()

export makeScalarRecordBox, copyScalarRecordBox
