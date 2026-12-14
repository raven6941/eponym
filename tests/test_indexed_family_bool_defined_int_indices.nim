## Indexed-family closure (#867): Bool defined-function indices
## under the Bool-as-int mapping. The repr carrier is the
## canonical int, so the direct entry takes it directly and a
## noncanonical binder cannot become an index through the defined
## function. Separate file from the native-bool suite: cross-block
## repr-proc reuse is keyed by name, so one file cannot compile
## the same Bool definition under both carriers.
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_indexed_family_bool_defined.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(BFlag)
  runtimeIndexedFamily(NFam)
  requireCompiled()
  proc mkLeafI(b: Bool): BFlag[negB(b)] = bfLeaf(b)
  proc passNegI(b: Bool, v: BFlag[negB(b)]): BFlag[negB(b)] = v
  proc passToNatI(b: Bool, v: NFam[toNat(b)]): NFam[toNat(b)] = v
  proc mkNLeafI(b: Bool): NFam[toNat(b)] = nfLeaf(b)
  proc scoreI(b: Bool, v: BFlag[b]): Nat = toNat(b)

doAssert runtimeIndexedFamilyIndex(mkLeafI(true)) == 0
doAssert runtimeIndexedFamilyIndex(passNegI(false, mkLeafI(false))) == 1
doAssert runtimeIndexedFamilyIndex(passToNatI(true, mkNLeafI(true))) == 1
var rejected = false
try:
  discard passNegI(true, mkLeafI(false))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard eponymCompiledRepr_scoreI(2)
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family Bool defined-function int indices ok"
