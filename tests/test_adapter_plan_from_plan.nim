## Adapter decisions derive from the representation plan (#805).
##
## The typed wrapper's adapter plan used to re-walk two surface shapes
## in parallel with the plan node it was adapting: the checked type's
## surface AST (`Sig`/`List`/`Option`/`Vec`/`Pi` heads and component
## extraction) and the generated Nim spelling (tuple/`seq`/`Option`/
## `array`/proc-type decomposition), re-deciding identity, Bool
## conversion, container rebuild, and callback wrapping from those
## walks. The plan already records every one of those decisions --
## kind, nominal identity, children, binder names, trust/conversion/
## capability fields -- so the adapter recursion now reads the plan.
## The surface spelling is consulted only for genuinely surface
## facts: carrier-shape validation where the walk spelled the
## position (a Nim proc type, a symbolic-length array), the symbolic
## array length expression, and the output element spelling. The
## Vec length denotation is the plan's recorded `indexPlan`,
## classified from the checked index term against the recorded
## binder environment (the check itself is the direct entry's,
## #879), conditional and defined-function indices included: the
## template records the Bool condition and the callee definition,
## and the adapter resolves both from the plan.
##
## This suite pins the adapter behavior the plan derivation must
## preserve: identity collapse (no rebuild loop, no identity closure
## in generated wrapper code), Bool-as-int conversion in data and
## callback positions, container rebuild, callback wrapping where a
## validation obligation exists, dependent Sigma and dependent Vec
## callback telescopes, symbolic-length array conversion, a Nim
## proc-type callback position, and rejection at both boundaries.
import std/options
import eponym_mac
import std/[macros, strutils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeType(Int, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc idNatVec(n: Nat, xs: Vec[Nat, n]): Vec[Nat, n] =
    vecElim[Nat](lam(i: Nat) => lam(v: Vec[Nat, i]) => Vec[Nat, i],
      vecnil[Nat](),
      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Vec[Nat, i]) => cons[Nat, i](x, ih),
      n, xs)
  proc idBoolVec(n: Nat, xs: Vec[Bool, n]): Vec[Bool, n] =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Vec[Bool, i],
      vecnil[Bool](),
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Vec[Bool, i]) => cons[Bool, i](x, ih),
      n, xs)
  proc genericVecBoolId[n: Nat](xs: Vec[Bool, n]): Vec[Bool, n] = xs
  proc idDepSig(p: Sig(n: Nat, Vec[Bool, n])):
      Sig(n: Nat, Vec[Bool, n]) = p
  proc idOptionBool(x: Option[Bool]): Option[Bool] = x
  proc applyIntCb(f: Int -> Int, x: Int): Int = f(x)
  proc applyNatCb(f: Nat -> Nat, x: Nat): Nat = f(x)
  proc applyBoolCb(f: Bool -> Bool, b: Bool): Bool = f(b)
  proc piCb(f: Pi(k: Nat, xs: Vec[Bool, k], Vec[Bool, k]), n: Nat,
      ys: Vec[Bool, n]): Vec[Bool, n] = f(n, ys)
  proc procTyCb(f: proc(value: Nat): Nat {.closure.}, x: Nat): Nat = f(x)
  proc resultBoolCb(x: Nat): Bool -> Bool = lam(b: Bool) => b
  # Arithmetic denotations recorded in the plan: outer-binder `add`,
  # dependent Sigma `suc` over the recorded binder, callback `suc`
  # over its own binder -- all with converting Bool elements, so the
  # adapter plan must prove each index denotes.
  proc idAddVec(n: Nat, m: Nat, xs: Vec[Bool, add(n, m)]):
      Vec[Bool, add(n, m)] =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Vec[Bool, i],
      vecnil[Bool](),
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Vec[Bool, i]) => cons[Bool, i](x, ih),
      add(n, m), xs)
  proc idDepSigSuc(p: Sig(n: Nat, Vec[Bool, suc(n)])):
      Sig(n: Nat, Vec[Bool, suc(n)]) = p
  proc applySucCb(f: Pi(k: Nat, xs: Vec[Bool, k], Vec[Bool, suc(k)]),
      n: Nat, xs: Vec[Bool, n]): Vec[Bool, suc(n)] = f(n, xs)
  # Conditional and defined-function denotations recorded in the
  # plan: a `boolElim` length over an outer Bool binder, a defined
  # Nat helper, and a defined Bool-argument helper -- converting
  # Bool elements, so the adapter plan must prove each index
  # denotes from the recorded template.
  proc doubleIdx(n: Nat): Nat = add(n, n)
  proc toNatIdx(b: Bool): Nat =
    boolElim(lam(u: Bool) => Nat, suc(zero), zero, b)
  proc rebuildBoolVec(k: Nat, xs: Vec[Bool, k]): Vec[Bool, k] =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Vec[Bool, i],
      vecnil[Bool](),
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Vec[Bool, i]) => cons[Bool, i](x, ih),
      k, xs)
  proc idCondVec(b: Bool,
      xs: Vec[Bool, boolElim(lam(u: Bool) => Nat, 2, 1, b)]):
      Vec[Bool, boolElim(lam(u: Bool) => Nat, 2, 1, b)] =
    rebuildBoolVec(boolElim(lam(u: Bool) => Nat, 2, 1, b), xs)
  proc idDoubleVec(n: Nat, xs: Vec[Bool, doubleIdx(n)]):
      Vec[Bool, doubleIdx(n)] =
    rebuildBoolVec(doubleIdx(n), xs)
  proc idToNatVec(b: Bool, xs: Vec[Bool, toNatIdx(b)]):
      Vec[Bool, toNatIdx(b)] =
    rebuildBoolVec(toNatIdx(b), xs)
  requireCompiled()

macro bodyCount(x: typed, name: static string): untyped =
  ## Count occurrences in a generated proc's implementation. The
  ## typed wrapper calls the direct proc without inlining it, so a
  ## marker counted here is one the wrapper itself emits.
  newLit(getImpl(x).repr.count(name))

static:
  # Identity collapse: an identity-layout container emits no rebuild
  # loop in the typed wrapper; a converting one rebuilds.
  doAssert bodyCount(idNatVec, "newSeq") == 0,
    "identity Vec must pass through without a rebuild loop"
  doAssert bodyCount(idBoolVec, "newSeq") > 0,
    "Bool-as-int Vec elements must rebuild elementwise"
  # Identity callback: no conversion, so the callable crosses the
  # typed wrapper unwrapped -- for a Nat callback the validation
  # obligation is the direct entry's invocation adapter, delegated
  # to, not re-decided here. A scalar Bool callback the body only
  # invokes also crosses unwrapped, through the surface-callback
  # entry that inlines the leaf conversions (#581 Gate 4).
  doAssert bodyCount(applyIntCb, "boundaryCallback") == 0,
    "identity Int callback must cross unwrapped"
  doAssert bodyCount(applyNatCb, "boundaryCallback") == 0,
    "Nat callback validation delegates to the direct entry"
  doAssert bodyCount(applyBoolCb, "boundaryCallback") == 0,
    "invoke-only Bool-as-int callback crosses unwrapped"

proc expectRejected(message, needle: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = needle in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert idNatVec(3, @[1, 2, 3]) == @[1, 2, 3]
  doAssert idBoolVec(2, @[true, false]) == @[true, false]
  doAssert genericVecBoolId([false, true]) == [false, true]
  doAssert idDepSig((2, @[true, false])) == (2, @[true, false])
  doAssert idOptionBool(some(true)) == some(true)
  doAssert idOptionBool(none(bool)) == none(bool)
  doAssert applyIntCb(proc(x: int): int = x + 1, 41) == 42
  doAssert applyNatCb(proc(x: int): int = x + 1, 41) == 42
  doAssert applyBoolCb(proc(b: bool): bool = not b, true) == false
  doAssert piCb(proc(k: int, xs: seq[bool]): seq[bool] = xs,
    2, @[true, false]) == @[true, false]
  doAssert procTyCb(proc(value: int): int = value + 1, 41) == 42
  doAssert resultBoolCb(0)(true) == true
  doAssert idAddVec(1, 2, @[true, false, true]) == @[true, false, true]
  doAssert idDepSigSuc((2, @[true, false, true])) ==
    (2, @[true, false, true])
  doAssert applySucCb(
    proc(k: int, xs: seq[bool]): seq[bool] = @[true] & xs,
    2, @[true, false]) == @[true, true, false]
  doAssert idCondVec(true, @[true, false]) == @[true, false]
  doAssert idCondVec(false, @[true]) == @[true]
  doAssert idDoubleVec(2, @[true, false, true, false]) ==
    @[true, false, true, false]
  doAssert idToNatVec(true, @[false]) == @[false]
  doAssert idToNatVec(false, newSeq[bool]()) == newSeq[bool]()

  # Rejection at the typed boundary: wrong dependent length, wrong
  # Vec length, and a callback returning a negative Nat.
  expectRejected("typed dependent Sigma length",
    "repr Vec length mismatch", proc() =
      discard idDepSig((3, @[true])))
  expectRejected("typed Vec length", "repr Vec length mismatch",
    proc() = discard idBoolVec(3, @[true]))
  expectRejected("callback negative Nat return", "Nat", proc() =
    discard applyNatCb(proc(x: int): int = -1, 0))
  expectRejected("typed add-index Vec length",
    "repr Vec length mismatch", proc() =
      discard idAddVec(1, 2, @[true]))
  expectRejected("typed dependent Sigma suc length",
    "repr Vec length mismatch", proc() =
      discard idDepSigSuc((2, @[true])))
  expectRejected("suc callback wrong length",
    "repr Vec length mismatch", proc() =
      discard applySucCb(
        proc(k: int, xs: seq[bool]): seq[bool] = xs,
        2, @[true, false]))
  expectRejected("dependent callback wrong length",
    "repr Vec length mismatch", proc() =
      discard piCb(proc(k: int, xs: seq[bool]): seq[bool] = @[true],
        2, @[true, false]))
  expectRejected("typed conditional-index Vec length",
    "repr Vec length mismatch", proc() =
      discard idCondVec(true, @[true]))
  expectRejected("typed conditional-index Vec length (false branch)",
    "repr Vec length mismatch", proc() =
      discard idCondVec(false, @[true, false]))
  expectRejected("typed defined-function-index Vec length",
    "repr Vec length mismatch", proc() =
      discard idDoubleVec(2, @[true, false]))
  expectRejected("typed Bool-argument defined-index Vec length",
    "repr Vec length mismatch", proc() =
      discard idToNatVec(true, @[true, false]))
  # Rejection at the direct boundary: noncanonical Bool element and
  # scalar, raised by the checked entry for direct callers.
  expectRejected("direct element Bool", "Bool", proc() =
    discard eponymCompiledRepr_idBoolVec(2, @[1, 2]))
  expectRejected("direct callback Bool result", "Bool", proc() =
    discard eponymCompiledRepr_applyBoolCb(
      proc(x: int): int = 2, 1))
