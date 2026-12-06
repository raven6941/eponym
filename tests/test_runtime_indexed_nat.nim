## Issue #581: one transparent Nat-indexed constructor through typed wrappers.
import std/[os, tables]
import eponym_mac
import eponym_embed
import eponym_init
import elab

eponymBlock:
  import "fixtures/runtime_indexed_nat.ep"
  runtimeType(Nat, int)
  runtimeIndexedNat(IndexCell)
  proc makeCell(n: Nat): IndexCell[n] = cellAt(n)
  proc readCell(n: Nat, cell: IndexCell[n]): Nat =
    indexCellElim (lam(i: Nat) => lam(v: IndexCell[i]) => Nat) (lam(k: Nat) => k) n cell

static:
  doAssert declared(eponymCompiledRepr_makeCell)
  doAssert declared(eponymCompiledRepr_readCell)

let cell = makeCell(7)
doAssert runtimeIndexedNatIndex(cell) == 7
doAssert readCell(7, cell) == 7
let indexedGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat.ep\"")
let encoded = runtimeIndexedNatToValue(cell, indexedGlobals,
  "IndexCell", "cellAt", 7)
let decoded = valueToRuntimeIndexedNat(encoded, cell, indexedGlobals,
  "IndexCell", "cellAt", 7)
doAssert runtimeIndexedNatIndex(decoded) == 7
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
    "IndexCell", "cellAt", 8)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard valueToRuntimeIndexedNat(encoded, cell, indexedGlobals,
    "IndexCell", "cellAt", 8)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  validateRuntimeIndexedNatValue(initRuntimeIndexedNatVariant(cell, 1, 7), 7)
except ValueError:
  rejected = true
doAssert rejected
let extraCtorGlobals = getGlobalsDir(parentDir(currentSourcePath()),
  "import \"fixtures/runtime_indexed_nat_extra_ctor.ep\"")
rejected = false
try:
  validateRuntimeIndexedNatShape(extraCtorGlobals,
    "IndexCellExtra", "cellAtExtra")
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
    "IndexCell", "cellAt", 7)
except ValueError:
  rejected = true
doAssert rejected

echo "test_runtime_indexed_nat: one-constructor indexed path passed"
