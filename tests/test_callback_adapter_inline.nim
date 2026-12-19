## Callback adapter inlining at invoke-only call sites (#581 Gate 4).
##
## A callback invocation adapter is a validating closure; creating
## it allocated one closure environment per boundary crossing even
## when the checked body only invoked the callback and it never
## escaped. The direct entry now inlines the adapter's validation
## at each call site when every use of the adapted callable is a
## direct call (capped), and drops the adapter entirely when the
## callback is unused. An adapted callable that escapes -- returned,
## passed to another definition, captured as a value -- keeps its
## closure, so validation still runs on every host invocation after
## the definition returns. Forged callback results and arguments
## reject exactly as before, at typed and direct boundaries.
import std/[macros, strutils]
import eponym_mac
import eponym_embed

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

macro adapterCount(p: typed): untyped =
  ## Adapter closure bindings in the emitted proc's implementation.
  newLit(getImpl(p).repr.count("cgCheckedVecCallback") +
    getImpl(p).repr.count("cgCheckedCallback"))

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc applyNat(f: Nat -> Nat, x: Nat): Nat = f(x)
  proc applyTwice(f: Nat -> Nat, x: Nat): Nat = f(f(x))
  proc applyBool(f: Bool -> Bool, b: Bool): Bool = f(b)
  proc applyVecCb(n: Nat, f: Pi(xs: Vec[Nat, n], Nat),
                  xs: Vec[Nat, n]): Nat = add (f xs) (add n zero)
  proc piCb(f: Pi(k: Nat, xs: Vec[Bool, k], Vec[Bool, k]), n: Nat,
      ys: Vec[Bool, n]): Vec[Bool, n] = f(n, ys)
  proc ignoreCb(f: Nat -> Nat, x: Nat): Nat = x
  # Higher-order: the adapter argument is itself a callback, so
  # adapter levels nest; symbol identity must not conflate the
  # levels' same-named generated parameters.
  proc applyToFive(g: (Nat -> Nat) -> Nat): Nat =
    g(lam(x: Nat) => suc(x))
  # Escaping shapes keep the adapter closure.
  proc escapeNat(f: Nat -> Nat): Nat -> Nat = f
  proc escapePair(f: Nat -> Nat): Sig(Nat -> Nat, Nat) = (f, zero)
  proc applyNatHelper(f: Nat -> Nat, x: Nat): Nat = f(x)
  proc passCb(f: Nat -> Nat, x: Nat): Nat = applyNatHelper(f, x)
  requireCompiled()

static:
  doAssert adapterCount(eponymCompiledRepr_applyNat) == 0,
    "invoke-only Nat callback must not allocate an adapter closure"
  doAssert adapterCount(eponymCompiledRepr_applyTwice) == 0,
    "twice-invoked Nat callback inlines at both call sites"
  doAssert adapterCount(eponymCompiledRepr_applyBool) == 0,
    "invoke-only Bool callback inlines its validation"
  doAssert adapterCount(eponymCompiledRepr_applyVecCb) == 0,
    "invoke-only Vec-domain callback inlines its validation"
  doAssert adapterCount(eponymCompiledRepr_piCb) == 0,
    "dependent Vec callback inlines its validation"
  doAssert adapterCount(eponymCompiledRepr_ignoreCb) == 0,
    "unused callback drops its adapter"
  doAssert adapterCount(eponymCompiledRepr_escapeNat) == 0,
    "eta-expanded return invokes the callback in the direct entry"
  doAssert adapterCount(eponymCompiledRepr_escapePair) > 0,
    "callback escaping in a Sigma keeps its adapter closure"
  doAssert adapterCount(eponymCompiledRepr_passCb) > 0,
    "callback passed to another definition keeps its closure"

when isMainModule:
  # Semantics, typed and direct.
  doAssert applyNat(proc(x: int): int = x + 1, 41) == 42
  doAssert eponymCompiledRepr_applyNat(
    proc(x: int): int = x + 1, 41) == 42
  doAssert applyTwice(proc(x: int): int = x + 1, 40) == 42
  doAssert applyBool(proc(b: bool): bool = not b, true) == false
  doAssert eponymCompiledRepr_applyBool(
    proc(b: int): int = 1 - b, 1) == 0
  doAssert applyVecCb(3, proc(xs: seq[int]): int = xs.len,
    @[1, 2, 3]) == 6
  doAssert eponymCompiledRepr_applyVecCb(3,
    proc(xs: seq[int]): int = xs.len, @[1, 2, 3]) == 6
  doAssert piCb(proc(k: int, xs: seq[bool]): seq[bool] = xs,
    2, @[true, false]) == @[true, false]
  doAssert ignoreCb(proc(x: int): int = -1, 7) == 7
  doAssert applyToFive(
    proc(g: proc(x: int): int {.closure.}): int = g(5)) == 6
  doAssert eponymCompiledRepr_applyToFive(
    proc(g: proc(x: int): int {.closure.}): int = g(5)) == 6
  doAssert escapeNat(proc(x: int): int = x + 1)(41) == 42
  doAssert escapePair(proc(x: int): int = x + 1)[0](41) == 42
  doAssert passCb(proc(x: int): int = x + 1, 41) == 42

  # Forged callback behavior still rejects at both boundaries:
  # the inlined validation is the adapter's, per invocation.
  doAssert rejects(proc() =
    discard applyNat(proc(x: int): int = -1, 0))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyNat(proc(x: int): int = -1, 0))
  doAssert rejects(proc() =
    discard applyTwice(proc(x: int): int = -1, 0))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyBool(proc(b: int): int = 2, 1))
  doAssert rejects(proc() =
    discard applyVecCb(2, proc(xs: seq[int]): int = -1, @[1, 2]))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyVecCb(2,
      proc(xs: seq[int]): int = xs.len, @[1, -2]))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_applyVecCb(3,
      proc(xs: seq[int]): int = xs.len, @[1, 2]))
  doAssert rejects(proc() =
    discard piCb(proc(k: int, xs: seq[bool]): seq[bool] = @[true],
      2, @[true, false]))
  # Escaping callback: validation runs on host invocation after
  # the definition returns.
  doAssert rejects(proc() =
    discard escapeNat(proc(x: int): int = -1)(0))
  doAssert rejects(proc() =
    discard escapePair(proc(x: int): int = -1)[0](0))
  doAssert rejects(proc() =
    discard passCb(proc(x: int): int = -1, 0))
  echo "test_callback_adapter_inline ok"
