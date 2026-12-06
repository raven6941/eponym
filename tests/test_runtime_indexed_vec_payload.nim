## Issue #581: one checked typed Vec payload on an indexed constructor.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

eponymBlock:
  import "fixtures/runtime_indexed_vec_payload.ep"
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeVector(Vec)
  runtimeIndexedNat(IndexVecCell)
  runtimeIndexedNat(IndexVecCellBaseFirst)
  proc makeVecCell(n: Nat, xs: Vec Float n): IndexVecCell[n] = vecAt(n, xs)
  proc makeVecBase(): IndexVecCell[zero] = vecBase
  proc makeVecBaseFirst(): IndexVecCellBaseFirst[zero] = vecBaseFirst
  proc makeVecAtFirst(n: Nat, xs: Vec Float n): IndexVecCellBaseFirst[n] =
    vecAtFirst(n, xs)
  proc readVecCell(n: Nat, value: IndexVecCell[n]): Nat =
    indexVecCellElim (lam(i: Nat) => lam(v: IndexVecCell[i]) => Nat) (lam(k: Nat) => lam(xs: Vec Float k) => suc k) (suc(suc zero)) n value
  proc readVecBaseFirst(n: Nat, value: IndexVecCellBaseFirst[n]): Nat =
    indexVecCellBaseFirstElim (lam(i: Nat) => lam(v: IndexVecCellBaseFirst[i]) => Nat) (suc(suc zero)) (lam(k: Nat) => lam(xs: Vec Float k) => suc k) n value

let values = @[1.25, -2.5, 4.0]
var rejected = false
let cell = makeVecCell(values.len, values)
doAssert runtimeIndexedNatConstructor(cell) == 0
doAssert runtimeIndexedNatIndex(cell) == values.len
doAssert runtimeIndexedNatVecPayload(cell) == values
doAssert readVecCell(values.len, cell) == values.len + 1
rejected = false
try:
  discard readVecCell(2, cell) # well-shaped index 3, wrong expected index
except ValueError:
  rejected = true
doAssert rejected
let base = makeVecBase()
doAssert runtimeIndexedNatConstructor(base) == 1
doAssert readVecCell(0, base) == 2

let atFirst = makeVecAtFirst(values.len, values)
let baseFirst = makeVecBaseFirst()
doAssert runtimeIndexedNatConstructor(atFirst) == 0
doAssert runtimeIndexedNatConstructor(baseFirst) == 1
doAssert readVecBaseFirst(values.len, atFirst) == values.len + 1
doAssert readVecBaseFirst(0, baseFirst) == 2

let globals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_vec_payload.ep\"")
let encoded = runtimeIndexedNatVecToValue(cell, globals,
  "IndexVecCell", "vecAt", "vecBase", values.len)
let decoded = valueToRuntimeIndexedNatVec(encoded, cell, globals,
  "IndexVecCell", "vecAt", "vecBase", values.len)
doAssert runtimeIndexedNatVecPayload(decoded) == values
doAssert runtimeIndexedNatConstructor(decoded) == 0
let encodedBase = runtimeIndexedNatVecToValue(base, globals,
  "IndexVecCell", "vecAt", "vecBase", 0)
let decodedBase = valueToRuntimeIndexedNatVec(encodedBase, base, globals,
  "IndexVecCell", "vecAt", "vecBase", 0)
doAssert runtimeIndexedNatConstructor(decodedBase) == 1

try:
  discard makeVecCell(2, values)
except ValueError:
  rejected = true
doAssert rejected # direct wrapper checks Vec length before constructor codegen

rejected = false
try:
  discard runtimeIndexedNatVecToValue(cell, globals,
    "IndexVecCell", "vecAt", "vecBase", 2)
except ValueError:
  rejected = true
doAssert rejected

rejected = false
try:
  discard valueToRuntimeIndexedNatVec(encoded, cell, globals,
    "IndexVecCell", "vecAt", "vecBase", 2)
except ValueError:
  rejected = true
doAssert rejected

# The vector codec validates every tail index, including raw Values that have
# the right length but a forged tail index.
let malformedVec = callRuntimeValue(eval(globals["cons"].tm, @[]), @[
  eval(globals["Float"].tm, @[]), natToValue(0, globals),
  toHostValueWithType(99.0, eval(globals["Float"].tm, @[])),
  callRuntimeValue(eval(globals["cons"].tm, @[]), @[
    eval(globals["Float"].tm, @[]), natToValue(0, globals),
    toHostValueWithType(100.0, eval(globals["Float"].tm, @[])),
    eval(globals["nil"].tm, @[eval(globals["Float"].tm, @[])])])])
let malformedCell = callRuntimeValue(eval(globals["vecAt"].tm, @[]), @[
  natToValue(2, globals), malformedVec])
rejected = false
try:
  discard valueToRuntimeIndexedNatVec(malformedCell, cell, globals,
    "IndexVecCell", "vecAt", "vecBase", 2)
except ValueError:
  rejected = true
doAssert rejected

let invalidGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_vec_payload_invalid.ep\"")
for family in ["IndexVecTwoPayload", "IndexVecRecursivePayload",
    "IndexVecComputedIndex", "IndexVecOpaquePayload",
    "IndexVecExtraConstructor"]:
  rejected = false
  try:
    discard runtimeIndexedNatShape(invalidGlobals, family)
  except ValueError:
    rejected = true
  doAssert rejected

echo "test_runtime_indexed_vec_payload: typed Vec payload passed"
