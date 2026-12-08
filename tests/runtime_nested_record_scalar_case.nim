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
  record(ScalarBatch):
    field(cells, List ScalarCell)
  data(ScalarRecordBox, Nat -> Univ):
    proc scalarRecordBox(n: Nat, cell: ScalarCell): ScalarRecordBox[n]
  data(ScalarBatchBox, Nat -> Univ):
    proc scalarBatchBox(n: Nat, batch: ScalarBatch): ScalarBatchBox[n]
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)
  runtimeType(ScalarCell, HostScalarCell)
  runtimeType(ScalarBatch, HostScalarBatch)
  runtimeIndexedFamily(ScalarRecordBox)
  runtimeIndexedFamily(ScalarBatchBox)
  proc makeScalarRecordBox(n: Nat,
      cell: ScalarCell): ScalarRecordBox[n] = scalarRecordBox n cell
  proc copyScalarRecordBox(n: Nat,
      value: ScalarRecordBox[n]): ScalarRecordBox[n] = value
  proc makeScalarBatchBox(n: Nat,
      batch: ScalarBatch): ScalarBatchBox[n] = scalarBatchBox n batch
  proc copyScalarBatchBox(n: Nat,
      value: ScalarBatchBox[n]): ScalarBatchBox[n] = value
  requireCompiled()

export makeScalarRecordBox, copyScalarRecordBox
export makeScalarBatchBox, copyScalarBatchBox
