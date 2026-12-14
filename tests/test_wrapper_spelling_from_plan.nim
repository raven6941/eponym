## Dynamic and runtimeValue wrapper spellings derive from the plan
## (#805 roadmap (4): type-mapping unification).
##
## The typed wrapper's formals/result spell from the representation
## plan (`nimSurfaceType`); the dynamic generic wrapper
## (`<name>Dynamic`, `<name>RuntimeValueDynamic`) and the typed
## runtimeValue wrapper (`<name>RuntimeValue`) used to re-decide the
## same layout choices by walking the surface AST (`runtimeNimType`).
## Their aligned argument/result positions now spell and admit from
## the plan nodes too, in the seq discipline both wrappers have always
## used (the Value-facing carrier, never the first-order array). The
## surface walk remains for Value-only and q0 positions, and generic-
## binder formals keep the recorded binder classification's spellings --
## the plan has no position for a generic binder.
##
## This suite pins the generated dynamic signatures (unchanged from
## the surface-walk spellings, the anonymous-Pi binder name aside:
## `Pi(_: A, B)` is indistinguishable from `A -> B` in the checked
## term, so it spells `runtimeCallbackArg0` where the walk kept
## `_`), round-trips through every wrapper kind, and pins rejection
## on the dynamic surface.
import std/options
import eponym_mac
import std/[macros, strutils]

macro signatureContains(x: typed, needle: static string): untyped =
  ## The generated wrapper's formal/result spelling, from its impl.
  ## Only the signature (up to the body) is searched, so adapter
  ## temporaries in the body cannot satisfy the pin.
  let impl = getImpl(x).repr
  let sig = impl[0 ..< impl.find(" =\n")].splitWhitespace().join("")
  newLit(needle in sig)

eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc idBoolVec[n: Nat](xs: Vec[Bool, n], b: Bool): Vec[Bool, n] = xs
  runtimeValue(idBoolVec)
  proc applyCb[n: Nat](f: Pi(_: Nat, Bool), x: Nat): Bool = f(x)
  runtimeValue(applyCb)
  proc depSigId[n: Nat](p: Sig(k: Nat, Vec[Bool, k])):
      Sig(k: Nat, Vec[Bool, k]) = p
  runtimeValue(depSigId)
  proc optVecId[n: Nat](x: Option[Vec[Bool, 3]]): Option[Vec[Bool, 3]] = x
  runtimeValue(optVecId)

# Dynamic signatures: generic binder as a runtime `int`, Vec in the
# seq discipline, Bool as `bool`, dependent Sigma as a host tuple,
# Option-of-Vec nested seq -- all spelled from the plan, unchanged.
doAssert signatureContains(idBoolVecDynamic, ":int;")
doAssert signatureContains(idBoolVecDynamic, "seq[bool]")
doAssert signatureContains(idBoolVecDynamic, ":bool):seq[bool]")
doAssert signatureContains(idBoolVecRuntimeValueDynamic,
  "seq[bool]")
doAssert signatureContains(idBoolVecRuntimeValueDynamic,
  "RuntimeValueResult")
doAssert signatureContains(applyCbDynamic,
  "proc(runtimeCallbackArg0:int):bool{.closure.}")
doAssert signatureContains(depSigIdDynamic, "(int,seq[bool])")
doAssert signatureContains(optVecIdDynamic, "Option[seq[bool]]")

# Round-trips through every wrapper kind.
doAssert idBoolVecDynamic(2, @[true, false], true) == @[true, false]
doAssert applyCbDynamic(0, proc(x: int): bool = x == 3, 3)
doAssert depSigIdDynamic(0, (2, @[true, false])) == (2, @[true, false])
doAssert optVecIdDynamic(0, some(@[true, false, true])) ==
  some(@[true, false, true])
let rvDyn = idBoolVecRuntimeValueDynamic(1, @[true], false)
doAssert not rvDyn.value.isNil
let rv = idBoolVecRuntimeValue[2](@[false, true], true)
doAssert not rv.value.isNil
let rvCb = applyCbRuntimeValue[0](proc(x: int): bool = true, 7)
doAssert not rvCb.value.isNil

# The Bool spelling is `bool`, not the direct carrier `int`: an
# int-element Vec does not typecheck against the dynamic wrapper.
doAssert not compiles(idBoolVecDynamic(2, @[1, 0], true))

# Validation preserved on the dynamic surface: a Vec whose length
# disagrees with the generic binder value is rejected.
var rejected = false
try:
  discard idBoolVecDynamic(2, @[true], true)
except ValueError:
  rejected = true
doAssert rejected

echo "test_wrapper_spelling_from_plan: passed"
