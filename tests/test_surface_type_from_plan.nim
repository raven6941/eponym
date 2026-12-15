## Typed-wrapper surface spellings derive from the representation plan
## (#805 roadmap (4): type-mapping unification, first piece).
##
## For aligned signatures, the direct plan (`reprTypeOf` over the
## checked type) decides both admission and spelling. Previously the
## typed wrapper re-decided layout choices -- Bool `bool` vs direct
## `int`, literal-length `Vec` as `array[n, T]` vs `seq[T]`, Sigma as
## a host tuple, and container carriers -- by walking the surface AST
## (`runtimeNimType`), a second type mapping that could drift from the
## plan. When the plan aligns with the source telescope, the wrapper
## formals/result are spelled from the plan nodes (`nimSurfaceType` in
## codegen.nim); the
## symbolic-length arrays are rendered from the plan's telescope slot
## and the wrapper's source binder names. The surface walk remains for
## Nim proc types, Value-only wrappers, and q0 binders. Other runtime-type
## consumers still have bounded surface-walk compatibility paths.
##
## Callback positions spell from the plan too: the plan records Pi
## binder names (`funcBinderName`), anonymous (arrow) binders spell
## `runtimeCallbackArg<i>` at their flattened telescope position,
## and domains/results take the seq discipline. The one name change
## is `Pi(_: A, B)`, indistinguishable from `A -> B` in the checked
## term: it spells `runtimeCallbackArg0` where the walk kept `_`.
## A position written as a Nim proc type keeps the surface walk --
## its pragmas (`{.cdecl.}`, `{.rawValue.}`) and parameter grouping
## are surface facts the plan does not record.
##
## This suite pins the generated wrapper signatures across the data
## and callback shapes (unchanged from the surface-walk spellings,
## the anonymous-Pi name aside), round-trips values through them,
## and pins rejection at the typed boundary.
import std/options
import eponym_mac
import eponym/codegen
import std/[macros, strutils]

macro signatureContains(x: typed, needle: static string): untyped =
  ## The generated wrapper's formal/result spelling, from its impl.
  ## Only the signature (up to the body) is searched, so adapter
  ## temporaries in the body cannot satisfy the pin.
  let impl = getImpl(x).repr
  let sig = impl[0 ..< impl.find(" =\n")].splitWhitespace().join(" ")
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
  proc genericSigVecBoolId[n: Nat](p: Sig(Bool, Vec[Bool, n])):
      Sig(Bool, Vec[Bool, n]) = p
  proc genericTwoVecBool[n: Nat, m: Nat](xs: Vec[Bool, n],
      ys: Vec[Bool, m]): Vec[Bool, m] = ys
  proc idOptionBool(x: Option[Bool]): Option[Bool] = x
  proc idOptionVecBool(x: Option[Vec[Bool, 3]]): Option[Vec[Bool, 3]] = x
  proc idSigBoolVecNat(p: Sig(Bool, Vec[Nat, 3])):
      Sig(Bool, Vec[Nat, 3]) = p
  proc idDepSig(p: Sig(n: Nat, Vec[Bool, n])):
      Sig(n: Nat, Vec[Bool, n]) = p
  proc idNestedVecBool(xs: Vec[Vec[Bool, 3], 2]): Vec[Vec[Bool, 3], 2] = xs
  proc applyBoolCb(f: Bool -> Bool, b: Bool): Bool = f(b)
  proc curriedCb(f: Nat -> Nat -> Nat, x: Nat): Nat = f(x, x)
  proc higherCb(g: (Nat -> Nat) -> Nat, x: Nat): Nat = g(lam(y: Nat) => y)
  proc piCb(f: Pi(k: Nat, xs: Vec[Bool, k], Vec[Bool, k]), n: Nat,
      ys: Vec[Bool, n]): Vec[Bool, n] = f(n, ys)
  proc depArrowCb(f: Pi(k: Nat, Vec[Bool, k] -> Vec[Bool, k]), n: Nat,
      ys: Vec[Bool, n]): Vec[Bool, n] = f(n, ys)
  proc piUnderscoreCb(f: Pi(_: Nat, Nat), x: Nat): Nat = f(x)
  proc vecDomCb(f: Vec[Bool, 3] -> Nat): Nat =
    f(cons[Bool, 2](true, cons[Bool, 1](false,
      cons[Bool, 0](true, vecnil[Bool]()))))
  proc resultCb(x: Nat): Bool -> Bool = lam(b: Bool) => b
  proc containerCb(v: Option[Pi(x: Nat, Bool)]): Nat =
    optionElim[Pi(x: Nat, Bool), lam(o: Option[Pi(x: Nat, Bool)]) => Nat](
      0,
      lam(g: Pi(x: Nat, Bool)) =>
        boolElim(lam(u: Bool) => Nat) 1 0 (g(0)),
      v)
  proc sigmaCb(p: Sig(Bool -> Bool, Nat), b: Bool): Bool = fst(p)(b)
  proc procTyCb(f: proc(value: Nat): Nat {.closure.}, x: Nat): Nat = f(x)
  requireCompiled()

static:
  var symbolicArrayPlan = ReprType(kind: repArray, arrayLen: -1,
    arrayLenName: "eponymN0", arrayLenSurfaceName: "n")
  new(symbolicArrayPlan.elem)
  symbolicArrayPlan.elem[] = ReprType(kind: repBool)
  doAssert nimReprType(symbolicArrayPlan).repr == "array[eponymN0, bool]"
  doAssert nimSurfaceType(symbolicArrayPlan,
    staticArrayNames = @["n"]).repr == "array[n, bool]"
  doAssert nimSurfaceType(symbolicArrayPlan).isNil,
    "a plan binder name alone does not prove the wrapper declares it static"
  doAssert nimSurfaceType(symbolicArrayPlan, allowArray = false,
    staticArrayNames = @["n"]).repr ==
    "seq[bool]"
  var nestedSymbolicArray = ReprType(kind: repSigma,
    sourcePath: "arg0")
  var nestedArray = ReprType(kind: repArray, arrayLen: -1,
    arrayLenName: "eponymN0", arrayLenSurfaceName: "n",
    sourcePath: "arg0.sigma1")
  new(nestedArray.elem)
  nestedArray.elem[] = ReprType(kind: repBool)
  nestedSymbolicArray.sigmaFields = @[
    ReprType(kind: repBool, sourcePath: "arg0.sigma0"), nestedArray]
  doAssert nimSurfaceTypeFailurePath(nestedSymbolicArray) ==
    "arg0.sigma1"
  doAssert nimSurfaceTypeFailurePath(nestedSymbolicArray,
    staticArrayNames = @["n"]) == ""

# Signatures: scalar, unit, array/seq Vec, Option, Sigma, dependent
# Sigma, and nested Vec spellings all come from the plan now and are
# unchanged from the surface-walk spellings.
doAssert signatureContains(idNat, ": int): int")
doAssert signatureContains(idBool, ": bool): bool")
doAssert signatureContains(idUnit, ": tuple[]): tuple[]")
doAssert signatureContains(idVecBool3, "array[3, bool]")
doAssert signatureContains(genericVecBoolId, "array[n, bool]")
# Symbolic lengths spell from the plan's recorded binder name in
# Sigma components and per-binder when two lengths are in scope; the
# adapter rebuild's output array length is that same recorded name.
doAssert signatureContains(genericSigVecBoolId, "(bool, array[n, bool])")
doAssert signatureContains(genericTwoVecBool, "array[n, bool]")
doAssert signatureContains(genericTwoVecBool, "array[m, bool]")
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
doAssert genericSigVecBoolId((true, [false, true, false])) ==
  (true, [false, true, false])
doAssert genericTwoVecBool([true], [false, true]) == [false, true]
doAssert idOptionBool(some(true)) == some(true)
doAssert idOptionVecBool(some(@[true, false, true])) ==
  some(@[true, false, true])
doAssert idSigBoolVecNat((true, [1, 2, 3])) == (true, [1, 2, 3])
doAssert idDepSig((2, @[true, false])) == (2, @[true, false])
doAssert idNestedVecBool([@[true, false, true], @[false, false, true]]) ==
  [@[true, false, true], @[false, false, true]]
# Callback spellings come from the plan and are unchanged from the
# surface walk: plain, curried, higher-order, dependent telescope
# (Pi-written and arrow-written second binder), Vec domain (seq
# discipline), result, container, and Sigma positions. The
# anonymous-Pi binder is the one name change (`_` in the walk).
doAssert signatureContains(applyBoolCb,
  "proc (runtimeCallbackArg0: bool): bool {.closure.}")
doAssert signatureContains(curriedCb, "runtimeCallbackArg1: int")
doAssert signatureContains(higherCb,
  "proc (runtimeCallbackArg0: proc ( runtimeCallbackArg0: int): int")
doAssert signatureContains(piCb,
  "proc (k: int; xs: seq[bool]): seq[bool] {.closure.}")
doAssert signatureContains(depArrowCb,
  "proc (k: int; runtimeCallbackArg1: seq[bool]):")
doAssert signatureContains(piUnderscoreCb,
  "proc (runtimeCallbackArg0: int): int {.closure.}")
doAssert signatureContains(vecDomCb,
  "proc (runtimeCallbackArg0: seq[bool]): int {.closure.}")
doAssert signatureContains(resultCb,
  "): proc (runtimeCallbackArg0: bool): bool")
doAssert signatureContains(containerCb,
  "Option[proc (x: int): bool {.closure.}]")
doAssert signatureContains(sigmaCb,
  "(proc (runtimeCallbackArg0: bool): bool {.closure.}, int)")
# A Nim proc-type position keeps the surface walk (name and pragmas
# are surface facts), so its spelling is the written one.
doAssert signatureContains(procTyCb,
  "proc (value: int): int {.closure.}")

doAssert applyBoolCb(proc(b: bool): bool {.closure.} = not b, true) == false
doAssert curriedCb(proc(a, b: int): int {.closure.} = a + b, 3) == 6
doAssert higherCb(
  proc(g: proc(x: int): int {.closure.}): int {.closure.} = g(41), 0) == 41
doAssert piCb(proc(k: int, xs: seq[bool]): seq[bool] {.closure.} = xs,
  2, @[true, false]) == @[true, false]
doAssert depArrowCb(proc(k: int, xs: seq[bool]): seq[bool] {.closure.} = xs,
  2, @[false, true]) == @[false, true]
doAssert piUnderscoreCb(proc(x: int): int {.closure.} = x + 1, 4) == 5
doAssert vecDomCb(proc(xs: seq[bool]): int {.closure.} = xs.len) == 3
doAssert resultCb(0)(true)
doAssert containerCb(some(proc(x: int): bool {.closure.} = x == 0)) == 1
doAssert sigmaCb((proc(b: bool): bool {.closure.} = not b, 7), true) == false
doAssert procTyCb(proc(value: int): int {.closure.} = value * 2, 21) == 42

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
# Callback obligations still validate per invocation through the
# plan-spelled positions: a dependent callback returning the wrong
# length and a plain callback returning a negative Nat reject.
rejected = false
try:
  discard piCb(proc(k: int, xs: seq[bool]): seq[bool] {.closure.} =
    @[true], 2, @[true, false])
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard piUnderscoreCb(proc(x: int): int {.closure.} = -1, 4)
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
