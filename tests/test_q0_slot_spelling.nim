## Q0 witness-formal spelling derives from the recorded slot
## classification (#805 Gate 1 row 3).
##
## A quantity-0 binder has no runtime plan position, but the typed,
## dynamic, and runtimeValue wrappers may still declare a witness
## formal for it. That decision -- formal spelled from the erased
## domain's representation plan, or no formal when the domain is
## outside the fragment (a proof) -- used to be re-decided at every
## wrapper site by walking the surface AST (`runtimeNimType`). The
## classification is now recorded once from the checked telescope
## (`Q0SlotPlan`, aligned with the Pi slots) and threaded through
## the boundary plan; the walk remains only where no classification
## was recorded (Value-only wrappers) or the position is written as
## a Nim proc type.
##
## This suite pins the generated signatures (unchanged from the
## surface-walk spellings), round-trips through every wrapper kind,
## A q0 domain outside the fragment (a proof, a defined type alias
## with no mapping) records absence and declares no formal, as the
## walk's nil spelling did.
import std/[macros, options, strutils]
import eponym_mac

macro signatureContains(x: typed, needle: static string): untyped =
  ## The generated wrapper's formal/result spelling, from its impl.
  let impl = getImpl(x).repr
  let sig = impl[0 ..< impl.find(" =\n")].splitWhitespace().join("")
  newLit(needle in sig)

type Sized = object
  length: int
  values: seq[int]

eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  import "../lib/eq.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  record(SizedRec):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(SizedRec, Sized)
  proc MyNat(): Univ = Nat
  proc ignoreNat(n {.erased.}: Nat, x: Nat): Nat = x
  proc ignoreAlias(n {.erased.}: MyNat, x: Nat): Nat = x
  proc ignoreVec(n: Nat, xs {.erased.}: Vec[Nat, n], x: Nat): Nat = x
  proc ignoreProof(n: Nat, p {.erased.}: Eq[Nat, n, n], x: Nat): Nat = x
  proc ignoreBool(b {.erased.}: Bool, x: Nat): Nat = x
  proc ignoreFn(f {.erased.}: Nat -> Nat, x: Nat): Nat = x
  proc ignoreUnit(u {.erased.}: unitTy, x: Nat): Nat = x
  proc ignoreRec(r {.erased.}: SizedRec, x: Nat): Nat = x
  proc ignoreSig(p {.erased.}: Sig(k: Nat, Vec[Bool, k]), x: Nat): Nat = x
  proc ignoreOpt(o {.erased.}: Option[Vec[Bool, 3]], x: Nat): Nat = x
  proc ignoreLit(xs {.erased.}: Vec[Bool, 3], x: Nat): Nat = x
  proc ignoreGen[A: Univ](a {.erased.}: A, x: Nat): Nat = x
  proc ignoreStatic[n: Nat](xs {.erased.}: Vec[Bool, n], x: Nat): Nat = x
  proc dynIgnore[n: Nat](xs {.erased.}: Vec[Bool, n], x: Nat): Nat = x
  proc dynProof[n: Nat](p {.erased.}: Eq[Nat, n, n], x: Nat): Nat = x
  runtimeValue(ignoreRec)
  runtimeValue(ignoreSig)
  runtimeValue(ignoreProof)

# Typed signatures: witness formals spelled from the record,
# unchanged from the walk; the proof binder declares no formal.
doAssert signatureContains(ignoreNat, ":int;x")
doAssert not signatureContains(ignoreAlias, "MyNat")
doAssert signatureContains(ignoreVec, "seq[int]")
doAssert signatureContains(ignoreProof, "(n")
doAssert not signatureContains(ignoreProof, "Eq")
doAssert signatureContains(ignoreBool, ":bool;")
doAssert signatureContains(ignoreFn, "proc(runtimeCallbackArg0:int):int{.closure.}")
doAssert signatureContains(ignoreUnit, "tuple[]")
doAssert signatureContains(ignoreRec, ":Sized;")
doAssert signatureContains(ignoreSig, "(int,seq[bool])")
doAssert signatureContains(ignoreOpt, "Option[seq[bool]]")
doAssert signatureContains(ignoreLit, "array[3,bool]")

# Dynamic signature: generic binder as a runtime `int`, q0 Vec
# witness in the seq discipline.
doAssert signatureContains(dynIgnoreDynamic, ":int;")
doAssert signatureContains(dynIgnoreDynamic, "seq[bool]")
# A q0 proof has no recorded formal, so no dynamic wrapper is
# emitted for it, exactly as the walk's nil spelling produced none.
doAssert not compiles(dynProofDynamic(1, 7))

# Round-trips through every wrapper kind.
doAssert ignoreNat(5, 7) == 7
doAssert ignoreAlias(7) == 7
doAssert ignoreVec(2, @[1, 2], 7) == 7
doAssert ignoreProof(3, 7) == 7
doAssert ignoreBool(true, 7) == 7
doAssert ignoreFn(proc(x: int): int = x, 7) == 7
doAssert ignoreUnit((), 7) == 7
doAssert ignoreRec(Sized(length: 1, values: @[2]), 7) == 7
doAssert ignoreSig((2, @[true, false]), 7) == 7
doAssert ignoreOpt(some(@[true, false, true]), 7) == 7
doAssert ignoreLit([true, false, true], 7) == 7
doAssert ignoreGen[int](5, 7) == 7
doAssert ignoreStatic[2]([true, false], 7) == 7
doAssert dynIgnoreDynamic(2, @[true, false], 7) == 7
let rvRec = ignoreRecRuntimeValue(Sized(length: 1, values: @[2]), 7)
doAssert not rvRec.value.isNil
let rvSig = ignoreSigRuntimeValue((2, @[true, false]), 7)
doAssert not rvSig.value.isNil
let rvProof = ignoreProofRuntimeValue(3, 7)
doAssert not rvProof.value.isNil

echo "q0 slot spelling ok"
