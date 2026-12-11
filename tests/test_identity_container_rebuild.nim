## Data-position container rebuild has one identity decision (#805).
##
## The typed wrapper's adapter plan rebuilds a container elementwise
## only when some contained plan converts (Bool-as-int); identity-
## layout subtrees pass through unchanged and the direct entry
## validates them. The array was the one container kind the plan did
## not recurse into: a converting element inside a literal/static-
## length Vec (array[3, bool] vs array[3, int]) rejected the whole
## definition, while the same element inside a seq, Option, or Sigma
## adapted compositionally. bakArray closes that: elementwise rebuild
## into an array of the same static length, no seq coercion, no
## length obligation.
##
## This suite pins both halves in generated code -- identity
## containers emit no rebuild loop in the typed wrapper, converting
## containers do -- and rejection at both boundaries.
import std/options
import eponym_mac
import std/[macros, strutils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc idVecNat3(xs: Vec[Nat, 3]): Vec[Nat, 3] = xs
  proc idVecBool3(xs: Vec[Bool, 3]): Vec[Bool, 3] = xs
  proc genericVecBoolId[n: Nat](xs: Vec[Bool, n]): Vec[Bool, n] = xs
  proc idNestedVecBool(xs: Vec[Vec[Bool, 3], 2]): Vec[Vec[Bool, 3], 2] = xs
  proc idSigBoolVecNat(p: Sig(Bool, Vec[Nat, 3])):
      Sig(Bool, Vec[Nat, 3]) = p
  proc idOptionVecBool(x: Option[Vec[Bool, 3]]): Option[Vec[Bool, 3]] = x
  requireCompiled()

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc idListNat(xs: List[Nat]): List[Nat] = xs
  proc idListBool(xs: List[Bool]): List[Bool] = xs
  proc idSigBoolListNat(p: Sig(Bool, List[Nat])):
      Sig(Bool, List[Nat]) = p
  requireCompiled()

macro rebuildLoops(x: typed): untyped =
  ## Count elementwise rebuild loops in a generated proc's body. The
  ## typed wrapper calls the direct proc without inlining it, so a
  ## loop counted here is one the wrapper itself emits. The array
  ## rebuild loops over a gensym named boundaryArrayElement; the seq
  ## rebuild allocates with newSeq.
  let s = getImpl(x).repr
  newLit(s.count("boundaryArrayElement") + s.count("newSeq"))

static:
  # Identity-layout containers: no rebuild in the typed wrapper.
  doAssert rebuildLoops(idVecNat3) == 0,
    "identity array must pass through without a rebuild loop"
  doAssert rebuildLoops(idListNat) == 0,
    "identity seq must pass through without a rebuild loop"
  doAssert rebuildLoops(idSigBoolListNat) == 0,
    "identity seq inside a converting Sigma must pass through"
  doAssert rebuildLoops(idSigBoolVecNat) == 0,
    "identity array inside a converting Sigma must pass through"
  # Converting containers: elementwise rebuild, array and seq alike.
  doAssert rebuildLoops(idVecBool3) > 0,
    "Bool-as-int array elements must rebuild elementwise"
  doAssert rebuildLoops(idNestedVecBool) > 0
  doAssert rebuildLoops(idOptionVecBool) > 0
  doAssert rebuildLoops(idListBool) > 0,
    "Bool-as-int seq elements must rebuild elementwise"

when isMainModule:
  doAssert idVecNat3([1, 2, 3]) == [1, 2, 3]
  doAssert idVecBool3([true, false, true]) == [true, false, true]
  doAssert genericVecBoolId[3]([true, false, true]) ==
    [true, false, true]
  # Nested Vec surface: outer array, inner seq (nested Vecs are
  # seq-based); the plan composes bakArray over bakVector.
  doAssert idNestedVecBool([@[true, false, true], @[false, false, true]]) ==
    [@[true, false, true], @[false, false, true]]
  doAssert idSigBoolVecNat((true, [1, 2, 3])) == (true, [1, 2, 3])
  # Option-nested Vec is seq-based on the surface; bakOption composes
  # over bakVector there.
  doAssert idOptionVecBool(some(@[true, false, true])) ==
    some(@[true, false, true])
  doAssert idOptionVecBool(none(seq[bool])) == none(seq[bool])
  doAssert idListNat(@[1, 2, 3]) == @[1, 2, 3]
  doAssert idListBool(@[true, false]) == @[true, false]
  doAssert idSigBoolListNat((true, @[1, 2])) == (true, @[1, 2])

  # Rejection preserved at both boundaries: the direct entry rejects
  # noncanonical Bool-as-int elements inside an array, and the typed
  # wrapper rejects a negative Nat inside an identity array (raised
  # by the direct entry it delegates validation to).
  var rejected = false
  try:
    discard eponymCompiledRepr_idVecBool3([0, 2, 1])
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected, "direct entry must reject noncanonical array element"

  rejected = false
  try:
    discard idVecNat3([1, -2, 3])
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "typed wrapper must reject negative Nat in array"

  rejected = false
  try:
    discard eponymCompiledRepr_idNestedVecBool([@[0, 1, 0], @[1, 2, 0]])
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected, "direct entry must reject nested noncanonical element"

  echo "test_identity_container_rebuild: identity/container rebuild passed"
