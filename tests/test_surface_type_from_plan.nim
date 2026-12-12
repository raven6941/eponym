## Typed-wrapper surface spellings derive from the representation plan
## (#805 roadmap (4): type-mapping unification, first piece).
##
## Admission is decided by the direct plan (`reprTypeOf` over the
## checked type), but the typed wrapper used to re-decide every layout
## choice -- Bool `bool` vs direct `int`, literal-length `Vec` as
## `array[n, T]` vs `seq[T]`, Sigma as a host tuple, container
## carriers -- by walking the surface AST (`runtimeNimType`), a second
## type mapping that could drift from the plan. When the plan aligns
## with the source telescope, the wrapper formals/result are now
## spelled from the plan nodes (`nimSurfaceType` in codegen.nim); the
## surface walk remains only for positions the plan does not
## determine (callbacks, symbolic-length arrays), Value-only
## wrappers, and q0 binders; it also remains the admission gate for
## shapes the plan admits as opaque transport but the typed boundary
## must not cross unvalidated (dependent record fields, #865), which
## the plan does not yet record.
##
## This suite pins the generated wrapper signatures across the data
## shapes (unchanged from the surface-walk spellings), round-trips
## values through them, and pins rejection at the typed boundary.
import std/options
import eponym_mac
import std/[macros, strutils]

macro signatureContains(x: typed, needle: static string): untyped =
  ## The generated wrapper's formal/result spelling, from its impl.
  ## Only the first line (the signature) is searched, so adapter
  ## temporaries in the body cannot satisfy the pin.
  let sig = getImpl(x).repr.splitLines()[0]
  newLit(needle in sig)

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc idNat(n: Nat): Nat = n
  proc idBool(b: Bool): Bool = b
  proc idUnit(u: unitTy): unitTy = u
  proc idVecBool3(xs: Vec[Bool, 3]): Vec[Bool, 3] = xs
  proc genericVecBoolId[n: Nat](xs: Vec[Bool, n]): Vec[Bool, n] = xs
  proc idOptionBool(x: Option[Bool]): Option[Bool] = x
  proc idOptionVecBool(x: Option[Vec[Bool, 3]]): Option[Vec[Bool, 3]] = x
  proc idSigBoolVecNat(p: Sig(Bool, Vec[Nat, 3])):
      Sig(Bool, Vec[Nat, 3]) = p
  proc idDepSig(p: Sig(n: Nat, Vec[Bool, n])):
      Sig(n: Nat, Vec[Bool, n]) = p
  proc idNestedVecBool(xs: Vec[Vec[Bool, 3], 2]): Vec[Vec[Bool, 3], 2] = xs
  proc applyBoolCb(f: Bool -> Bool, b: Bool): Bool = f(b)
  requireCompiled()

# Signatures: scalar, unit, array/seq Vec, Option, Sigma, dependent
# Sigma, and nested Vec spellings all come from the plan now and are
# unchanged from the surface-walk spellings.
doAssert signatureContains(idNat, ": int): int")
doAssert signatureContains(idBool, ": bool): bool")
doAssert signatureContains(idUnit, ": tuple[]): tuple[]")
doAssert signatureContains(idVecBool3, "array[3, bool]")
doAssert signatureContains(genericVecBoolId, "array[n, bool]")
doAssert signatureContains(idOptionBool, "Option[bool]")
doAssert signatureContains(idOptionVecBool, "Option[seq[bool]]")
doAssert signatureContains(idSigBoolVecNat, "(bool, array[3, int])")
doAssert signatureContains(idDepSig, "(int, seq[bool])")
doAssert signatureContains(idNestedVecBool, "array[2, seq[bool]]")

doAssert idNat(7) == 7
doAssert idBool(true)
doAssert idUnit(()) == ()
doAssert idVecBool3([true, false, true]) == [true, false, true]
doAssert genericVecBoolId([false, true]) == [false, true]
doAssert idOptionBool(some(true)) == some(true)
doAssert idOptionVecBool(some(@[true, false, true])) ==
  some(@[true, false, true])
doAssert idSigBoolVecNat((true, [1, 2, 3])) == (true, [1, 2, 3])
doAssert idDepSig((2, @[true, false])) == (2, @[true, false])
doAssert idNestedVecBool([@[true, false, true], @[false, false, true]]) ==
  [@[true, false, true], @[false, false, true]]
# Callback positions keep the surface-walk spelling (the plan does
# not record binder names/pragmas); behavior is unchanged.
doAssert applyBoolCb(proc(b: bool): bool {.closure.} = not b, true) == false

# Rejection preserved at the typed boundary: negative Nat and a
# dependent-Sigma length mismatch reject through the direct entry.
var rejected = false
try:
  discard idNat(-1)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard idDepSig((3, @[true, false]))
except ValueError:
  rejected = true
doAssert rejected

# List and codec carriers (separate blocks: List and Vec both declare
# nil/cons; the codec block mirrors test_codec_plan_position).
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)
  proc idListBool(xs: List[Bool]): List[Bool] = xs
  proc idSigBoolListNat(p: Sig(Bool, List[Nat])):
      Sig(Bool, List[Nat]) = p
  requireCompiled()

doAssert signatureContains(idListBool, "seq[bool]")
doAssert signatureContains(idSigBoolListNat, "(bool, seq[int])")
doAssert idListBool(@[true, false]) == @[true, false]
doAssert idSigBoolListNat((false, @[1, 2])) == (false, @[1, 2])
