## Issue #581: mapped opaque VectorData payloads retain the outer Nat index.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

type FVec = seq[float]

proc hostWrongVectorData(values: FVec): FVec = @[]

eponymBlock:
  import "fixtures/runtime_indexed_vector_data.ep"
  runtimeType(Nat, int)
  runtimeType(Float, float)
  runtimeType(VectorData, FVec)
  runtimeIndexedNat(IndexVectorDataCell)
  proc makeVectorDataCell(n: Nat, values: VectorData[n]):
      IndexVectorDataCell[n] = vectorDataAt(n, values)
  proc makeVectorDataBase(): IndexVectorDataCell[zero] = vectorDataBase
  proc readVectorDataCell(n: Nat, value: IndexVectorDataCell[n]): Nat =
    indexVectorDataCellElim (lam(i: Nat) => lam(v: IndexVectorDataCell[i]) => Nat) (lam(k: Nat) => lam(xs: VectorData[k]) => suc k) (suc(suc zero)) n value
  proc vectorDataIdentityDirect(n: Nat, values: VectorData[n]):
      VectorData[n] = values
  postulate(wrongVectorData, Pi(n: Nat, VectorData[n] -> VectorData[n]))
  bindPostulate(wrongVectorData, hostWrongVectorData, VectorData, VectorData)
  proc wrongVectorDataResult(n: Nat, values: VectorData[n]):
      VectorData[n] = wrongVectorData[n](values)

when defined(eponymRuntimeBridgeTests):
  eponymRuntimeBridgeTestBlock:
    import "fixtures/runtime_indexed_vector_data.ep"
    runtimeType(Nat, int)
    runtimeType(Float, float)
    runtimeType(VectorData, FVec)
    runtimeIndexedNat(IndexVectorDataCell)
    proc vectorDataIdentity(n: Nat, values: VectorData[n]): VectorData[n] = values
    runtimeValue(vectorDataIdentity)

static:
  doAssert declared(eponymCompiledRepr_makeVectorDataCell)
  doAssert declared(eponymCompiledRepr_readVectorDataCell)
  doAssert declared(eponymCompiledRepr_vectorDataIdentityDirect)
  doAssert declared(eponymCompiledRepr_wrongVectorDataResult)

let values: FVec = @[1.25, -2.5, 4.0]
let cell = makeVectorDataCell(values.len, values)
doAssert runtimeIndexedNatConstructor(cell) == 0
doAssert runtimeIndexedNatIndex(cell) == values.len
doAssert runtimeIndexedNatVecPayload(cell) == values
doAssert readVectorDataCell(values.len, cell) == values.len + 1
doAssert vectorDataIdentityDirect(values.len, values) == values

var rejected = false
try:
  discard makeVectorDataCell(2, values)
except ValueError:
  rejected = true
doAssert rejected

rejected = false
try:
  discard vectorDataIdentityDirect(values.len - 1, values)
except ValueError:
  rejected = true
doAssert rejected # repr wrapper entry checks standalone VectorData[n]

rejected = false
try:
  discard wrongVectorDataResult(values.len, values)
except ValueError:
  rejected = true
doAssert rejected # a host postulate result cannot bypass the wrapper guard

when defined(eponymRuntimeBridgeTests):
  let valueFallback = vectorDataIdentityRuntimeValue(values.len, values)
  doAssert valueToHost[FVec](valueFallback.value) == values
  rejected = false
  try:
    discard vectorDataIdentityRuntimeValue(values.len - 1, values)
  except ValueError:
    rejected = true
  doAssert rejected # the generated standalone VectorData[n] encoder checks length

rejected = false
try:
  discard readVectorDataCell(2, cell)
except ValueError:
  rejected = true
doAssert rejected

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_vector_data.ep\"")
let encoded = runtimeIndexedNatVecToValue(cell, globals,
  "IndexVectorDataCell", "vectorDataAt", "vectorDataBase", values.len)
let decoded = valueToRuntimeIndexedNatVec(encoded, cell, globals,
  "IndexVectorDataCell", "vectorDataAt", "vectorDataBase", values.len)
doAssert runtimeIndexedNatVecPayload(decoded) == values
doAssert readVectorDataCell(values.len, decoded) == values.len + 1


let indexedPayloadType = callRuntimeValue(eval(globals["VectorData"].tm, @[]),
  @[natToValue(values.len, globals)])
let malformedPayload = toHostValueWithType(newSeq[float64](0),
  indexedPayloadType)
let malformedCell = callRuntimeValue(eval(globals["vectorDataAt"].tm, @[]), @[
  natToValue(values.len, globals), malformedPayload])
rejected = false
try:
  discard valueToRuntimeIndexedNatVec(malformedCell, cell, globals,
    "IndexVectorDataCell", "vectorDataAt", "vectorDataBase", values.len)
except ValueError:
  rejected = true
doAssert rejected

let base = makeVectorDataBase()
let encodedBase = runtimeIndexedNatVecToValue(base, globals,
  "IndexVectorDataCell", "vectorDataAt", "vectorDataBase", 0)
let decodedBase = valueToRuntimeIndexedNatVec(encodedBase, base, globals,
  "IndexVectorDataCell", "vectorDataAt", "vectorDataBase", 0)
doAssert runtimeIndexedNatConstructor(decodedBase) == 1
doAssert readVectorDataCell(0, decodedBase) == 2

echo "test_runtime_indexed_vector_data: indexed FVec payload passed"
