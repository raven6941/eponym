## Binder classification is recorded once per block (#805).
##
## Every wrapper/boundary site for a definition — typed wrapper, dynamic
## generic wrapper, runtimeValue wrapper, direct boundary plan — reads
## the recorded `BinderClassification` for that definition under its flag
## variant instead of recomputing `genericRuntimeInfo` with site-local
## flags. The flags are fields of the record. This fixture pins the
## observable consequence: one block's generic definitions (Nat, Bool,
## Int, Univ, and structural value binders) classify consistently across
## all surfaces, with validation preserved on each.
import eponym_mac
import eponym_embed

eponymRuntimeBridgeTestBlock:
  import "../lib/bool.ep"
  import "../lib/list.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc natProjection[n: Nat](): Nat = n
  runtimeValue(natProjection)
  proc boolProjection[b: Bool](ignored: Int): Bool = b
  runtimeValue(boolProjection)
  proc intProjection[index: Int](ignored: Int): Int = index
  runtimeValue(intProjection)
  proc listIdentity[A: Univ](values: List[A]): List[A] = values
  runtimeValue(listIdentity)
  proc listValueBinder[values: List[Int]](ignored: Int): List[Int] = values
  runtimeValue(listValueBinder)

# Typed (static) surface.
doAssert natProjection[3]() == 3
doAssert boolProjection[true](0) == true
doAssert intProjection[-2](0) == -2
doAssert listIdentity(@[1, 2]) == @[1, 2]

# Dynamic surface: same binders as ordinary runtime parameters.
doAssert natProjectionDynamic(4) == 4
doAssert boolProjectionDynamic(false, 0) == false
doAssert intProjectionDynamic(5, 0) == 5
doAssert listValueBinderDynamic(@[7], 0) == @[7]

# runtimeValue surface: classification agrees on generic arity/kinds.
let natRuntime = natProjectionRuntimeValueDynamic(6)
doAssert valueToNat(natRuntime.value, natRuntime.globals) == 6
let listRuntime = listValueBinderRuntimeValueDynamic(@[8], 0)
doAssert not listRuntime.value.isNil

# Validation preserved on the dynamic surface: negative Nat binder value
# is rejected, not silently reinterpreted.
var rejected = false
try:
  discard natProjectionDynamic(-1)
except ValueError:
  rejected = true
doAssert rejected

echo "test_binder_classification_recorded: passed"
