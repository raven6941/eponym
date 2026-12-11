## Conversion closure beyond Bool-as-int (#805): plain-int scalar
## domains (Nat nonnegativity, Bool-as-int canonicality) validate at
## every host boundary position, including through Pi.
##
## Data positions (Sigma/List/Option/Vec payloads) and postulate
## forwarders already validated recursively. A plain callback did not:
## a host callback returning a noncanonical Bool was only caught if the
## value flowed to the definition's exit — consumed internally
## (`boolElim`, another callback, a container projection) it was
## silently accepted, and a host callback handed a checked lambda could
## call it with a negative Nat. The invocation adapter that already
## validated Vec-callback signatures now also wraps any callback whose
## signature mentions a plain-int scalar domain, wherever it sits.
import std/options
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)
  runtimeOption(Option)

  proc consumeBool(g: Nat -> Bool): Nat =
    boolElim(lam(u: Bool) => Nat) 1 0 (g(0))
  proc consumeNat(g: Nat -> Nat): Nat = add(g(0), 10)
  proc fstSig(g: Nat -> Sig(Bool, Nat)): Nat =
    boolElim(lam(u: Bool) => Nat) 1 0 (fst(g(0)))
  proc sndSig(g: Nat -> Sig(Nat, Nat)): Nat = add(snd(g(0)), 10)
  proc optBool(g: Nat -> Option[Bool]): Nat =
    optionElim[Bool, lam(o: Option[Bool]) => Nat](
      0, lam(b: Bool) => boolElim(lam(u: Bool) => Nat) 1 0 b, g(0))
  proc listBoolHead(g: Nat -> List[Bool]): Nat =
    listElim[Bool, lam(xs: List[Bool]) => Nat](
      0,
      lam(b: Bool) => lam(t: List[Bool]) => lam(ih: Nat) =>
        boolElim(lam(u: Bool) => Nat) 1 0 b,
      g(0))
  proc nestedCb(g: Nat -> Bool, h: Bool -> Nat): Nat = h(g(0))
  proc inListConsume(v: List[Pi(x: Nat, Bool)]): Nat =
    listElim[Pi(x: Nat, Bool), lam(xs: List[Pi(x: Nat, Bool)]) => Nat](
      0,
      lam(g: Pi(x: Nat, Bool)) => lam(t: List[Pi(x: Nat, Bool)]) =>
        lam(ih: Nat) => boolElim(lam(u: Bool) => Nat) 1 0 (g(0)),
      v)
  proc inSigConsume(v: Sig(Nat -> Bool, Nat)): Nat =
    boolElim(lam(u: Bool) => Nat) 1 0 (fst(v)(0))
  proc inOptConsume(v: Option[Pi(x: Nat, Bool)]): Nat =
    optionElim[Pi(x: Nat, Bool), lam(o: Option[Pi(x: Nat, Bool)]) => Nat](
      0,
      lam(g: Pi(x: Nat, Bool)) =>
        boolElim(lam(u: Bool) => Nat) 1 0 (g(0)),
      v)
  proc retCbConsume(g: Nat -> Pi(x: Nat, Bool)): Nat =
    boolElim(lam(u: Bool) => Nat) 1 0 (g(0)(0))
  proc argCb(g: Pi(x: Nat, Bool) -> Nat): Nat =
    g(lam(x: Nat) => true)
  proc argCbBool(g: Pi(x: Bool, Nat) -> Nat): Nat =
    g(lam(x: Bool) => boolElim(lam(u: Bool) => Nat) 1 0 x)
  proc sumCallbacks(v: List[Pi(x: Nat, Nat)]): Nat =
    listElim[Pi(x: Nat, Nat), lam(xs: List[Pi(x: Nat, Nat)]) => Nat](
      0,
      lam(g: Pi(x: Nat, Nat)) => lam(t: List[Pi(x: Nat, Nat)]) =>
        lam(ih: Nat) => add(g(4), ih),
      v)
  proc returnCb(g: Nat -> Bool): Nat -> Bool = g
  proc returnCbList(v: List[Pi(x: Nat, Bool)]):
      List[Pi(x: Nat, Bool)] = v
  requireCompiled()

let goodBool: proc(x: int): int {.closure.} =
  proc(x: int): int = 1
let badBool: proc(x: int): int {.closure.} =
  proc(x: int): int = 2
let negNat: proc(x: int): int {.closure.} =
  proc(x: int): int = -5
let idNat: proc(x: int): int {.closure.} =
  proc(x: int): int = x
let sigBad: proc(x: int): (int, int) {.closure.} =
  proc(x: int): (int, int) = (2, 3)
let sigNeg: proc(x: int): (int, int) {.closure.} =
  proc(x: int): (int, int) = (3, -5)
let optBad: proc(x: int): Option[int] {.closure.} =
  proc(x: int): Option[int] = some(2)
let listBad: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[2]
let retBad: proc(x, y: int): int {.closure.} =
  proc(x, y: int): int = 2
let argBadNat: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = g(-1)
let argBadBool: proc(g: proc(x: int): int {.closure.}): int {.closure.} =
  proc(g: proc(x: int): int {.closure.}): int = g(2)

# Positive controls: canonical values pass through the adapter.
doAssert eponymCompiledRepr_consumeBool(goodBool) == 1
doAssert eponymCompiledRepr_consumeNat(idNat) == 10
doAssert eponymCompiledRepr_nestedCb(goodBool, idNat) == 1
doAssert eponymCompiledRepr_returnCb(goodBool, 0) == 1
let goodBoolTyped: proc(x: int): bool {.closure.} =
  proc(x: int): bool = true
doAssert consumeBool(goodBoolTyped) == 1
# Each wrapped element invokes its own callback, not the last element:
# wrappers created in the container loop must not share a capture slot.
let incFn: proc(x: int): int {.closure.} = proc(x: int): int = x + 1
let dblFn: proc(x: int): int {.closure.} = proc(x: int): int = x * 2
doAssert eponymCompiledRepr_sumCallbacks(@[incFn, dblFn]) == 13
doAssert sumCallbacks(@[incFn, dblFn]) == 13

# Noncanonical values are rejected wherever the callback sits and
# however its result is consumed — not only at the definition exit.
for (name, reject) in [
    ("consumeBool", proc() = discard eponymCompiledRepr_consumeBool(badBool)),
    ("consumeNat", proc() = discard eponymCompiledRepr_consumeNat(negNat)),
    ("fstSig", proc() = discard eponymCompiledRepr_fstSig(sigBad)),
    ("sndSig", proc() = discard eponymCompiledRepr_sndSig(sigNeg)),
    ("optBool", proc() = discard eponymCompiledRepr_optBool(optBad)),
    ("listBoolHead",
      proc() = discard eponymCompiledRepr_listBoolHead(listBad)),
    ("nestedCb",
      proc() = discard eponymCompiledRepr_nestedCb(badBool, idNat)),
    ("inListConsume",
      proc() = discard eponymCompiledRepr_inListConsume(@[badBool])),
    ("inSigConsume",
      proc() = discard eponymCompiledRepr_inSigConsume((badBool, 3))),
    ("inOptConsume",
      proc() = discard eponymCompiledRepr_inOptConsume(some(badBool))),
    ("retCbConsume",
      proc() = discard eponymCompiledRepr_retCbConsume(retBad)),
    ("argCb", proc() = discard eponymCompiledRepr_argCb(argBadNat)),
    ("argCbBool",
      proc() = discard eponymCompiledRepr_argCbBool(argBadBool)),
    ("returnCb", proc() = discard eponymCompiledRepr_returnCb(badBool, 0)),
    ("returnCbList",
      proc() = discard eponymCompiledRepr_returnCbList(@[badBool])[0](0))]:
  var rejected = false
  try:
    reject()
  except ValueError as err:
    rejected = err.msg.contains("Bool") or err.msg.contains("Nat")
  doAssert rejected, name & ": noncanonical scalar rejected"

echo "test_callback_scalar_validation: passed"
