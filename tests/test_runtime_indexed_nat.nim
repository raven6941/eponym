## Issue #581: two transparent Nat-indexed constructors through typed wrappers.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

eponymBlock:
  import "fixtures/runtime_indexed_nat.ep"
  runtimeType(Nat, int)
  runtimeIndexedNat(IndexCell)
  runtimeIndexedNat(IndexCellBaseFirst)
  proc makeCell(n: Nat): IndexCell[n] = cellAt(n)
  proc makeBase(): IndexCell[zero] = cellBase
  proc makeBaseFirst(): IndexCellBaseFirst[zero] = cellBaseFirst
  proc makeAtFirst(n: Nat): IndexCellBaseFirst[n] = cellAtFirst(n)
  proc readCell(n: Nat, cell: IndexCell[n]): Nat =
    indexCellElim (lam(i: Nat) => lam(v: IndexCell[i]) => Nat) (lam(k: Nat) => suc k) (suc(suc zero)) n cell
  proc readBaseFirst(n: Nat, cell: IndexCellBaseFirst[n]): Nat =
    indexCellBaseFirstElim (lam(i: Nat) => lam(v: IndexCellBaseFirst[i]) => Nat) (suc(suc zero)) (lam(k: Nat) => suc k) n cell

static:
  doAssert declared(eponymCompiledRepr_makeCell)
  doAssert declared(eponymCompiledRepr_makeBase)
  doAssert declared(eponymCompiledRepr_makeBaseFirst)
  doAssert declared(eponymCompiledRepr_makeAtFirst)
  doAssert declared(eponymCompiledRepr_readCell)
  doAssert declared(eponymCompiledRepr_readBaseFirst)

let cell = makeCell(7)
doAssert runtimeIndexedNatIndex(cell) == 7
doAssert runtimeIndexedNatConstructor(cell) == 0
doAssert readCell(7, cell) == 8
let dynamicAtZero = makeCell(0)
let base = makeBase()
doAssert runtimeIndexedNatIndex(base) == 0
doAssert runtimeIndexedNatConstructor(base) == 1
doAssert readCell(0, dynamicAtZero) == 1
doAssert readCell(0, base) == 2
let baseFirst = makeBaseFirst()
let atFirst = makeAtFirst(0)
doAssert runtimeIndexedNatConstructor(atFirst) == 0
doAssert runtimeIndexedNatConstructor(baseFirst) == 1
doAssert readBaseFirst(0, baseFirst) == 2
doAssert readBaseFirst(0, atFirst) == 1
let indexedGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat.ep\"")
let encoded = runtimeIndexedNatToValue(cell, indexedGlobals,
  "IndexCell", "cellAt", "cellBase", 7)
let decoded = valueToRuntimeIndexedNat(encoded, cell, indexedGlobals,
  "IndexCell", "cellAt", "cellBase", 7)
doAssert runtimeIndexedNatIndex(decoded) == 7
doAssert runtimeIndexedNatConstructor(decoded) == 0
let encodedBase = runtimeIndexedNatToValue(base, indexedGlobals,
  "IndexCell", "cellAt", "cellBase", 0)
let decodedBase = valueToRuntimeIndexedNat(encodedBase, base, indexedGlobals,
  "IndexCell", "cellAt", "cellBase", 0)
doAssert runtimeIndexedNatIndex(decodedBase) == 0
doAssert runtimeIndexedNatConstructor(decodedBase) == 1
let baseFirstGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat.ep\"")
let encodedBaseFirst = runtimeIndexedNatToValue(baseFirst, baseFirstGlobals,
  "IndexCellBaseFirst", "cellAtFirst", "cellBaseFirst", 0)
let decodedBaseFirst = valueToRuntimeIndexedNat(encodedBaseFirst, baseFirst,
  baseFirstGlobals, "IndexCellBaseFirst", "cellAtFirst", "cellBaseFirst", 0)
doAssert runtimeIndexedNatConstructor(decodedBaseFirst) == 1
var rejected = false
let forged = initRuntimeIndexedNatVariant(cell, 0, 8)
try:
  validateRuntimeIndexedNatValue(forged, 7)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard readCell(8, cell)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard runtimeIndexedNatToValue(cell, indexedGlobals,
    "IndexCell", "cellAt", "cellBase", 8)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard valueToRuntimeIndexedNat(encoded, cell, indexedGlobals,
    "IndexCell", "cellAt", "cellBase", 8)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard runtimeIndexedNatToValue(base, indexedGlobals,
    "IndexCell", "cellAt", "cellBase", 1)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard valueToRuntimeIndexedNat(encodedBase, base, indexedGlobals,
    "IndexCell", "cellAt", "cellBase", 1)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  validateRuntimeIndexedNatValue(initRuntimeIndexedNatVariant(cell, 1, 7), 7)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  validateRuntimeIndexedNatValue(initRuntimeIndexedNatVariant(cell, 2, 7), 7)
except ValueError:
  rejected = true
doAssert rejected
let extraCtorGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat_extra_ctor.ep\"")
rejected = false
try:
  validateRuntimeIndexedNatShape(extraCtorGlobals,
    "IndexCellExtra", "cellAtExtra", "cellBaseExtra")
except ValueError:
  rejected = true
doAssert rejected
for (family, dynamicCtor, fixedCtor) in [
    ("IndexCellSecondDynamic", "cellAtSecond", "cellBaseSecond"),
    ("IndexCellNonzeroFixed", "cellAtNonzero", "cellBaseNonzero"),
    ("IndexCellPayloadFixed", "cellAtPayload", "cellBasePayload")]:
  rejected = false
  try:
    discard runtimeIndexedNatShape(extraCtorGlobals, family)
  except ValueError:
    rejected = true
  doAssert rejected
let combinedGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat.ep\"\n" &
  "import \"fixtures/runtime_indexed_nat_extra_ctor.ep\"")
let wrongFamilyValue = callRuntimeValue(
  eval(combinedGlobals["cellAtExtra"].tm, @[]),
  @[natToValue(7, combinedGlobals)])
rejected = false
try:
  discard valueToRuntimeIndexedNat(wrongFamilyValue, cell, combinedGlobals,
    "IndexCell", "cellAt", "cellBase", 0)
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_indexed_nat: two-constructor indexed path passed"
