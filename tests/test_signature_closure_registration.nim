## Signature-closure registration (#805): a representable helper
## mentioned only in a definition's type — here `double` computing a
## Vec length index, imported and never called in any body below —
## is compiled and registered like a body callee, so boundary
## validation can compute the checked length. Before this, the
## direct boundary rejected the shape ("reference 'double' outside
## the representation fragment") and the typed wrapper rejected the
## index as undenoted, although the same definitions compiled when
## the body happened to call the helper.
import eponym_mac
import std/options

eponymBlock:
  import "../lib/nat.ep"
  import "fixtures/sig_closure_helpers.ep"
  runtimeType(Nat, int)
  proc useDouble(x: Nat): Nat = double(x)
  requireCompiled()

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "fixtures/sig_closure_helpers.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  # Callback signature index; body calls neither helper. `quad`
  # additionally exercises the transitive signature closure: its
  # body calls `double`, reached only through the signature.
  proc applyDouble(n: Nat, f: Pi(x: Nat, Vec[Nat, double(n)]),
                   g: Pi(ys: Vec[Nat, double(n)], Nat), x: Nat): Nat =
    add(g(f(x)), n)
  proc applyQuad(n: Nat, f: Pi(x: Nat, Vec[Nat, quad(n)]),
                 g: Pi(ys: Vec[Nat, quad(n)], Nat), x: Nat): Nat =
    add(g(f(x)), n)

  # First-order parameter index, consumed through a callback so the
  # body still never calls the helper.
  proc lenDouble(n: Nat, xs: Vec[Nat, double(n)],
                 g: Pi(ys: Vec[Nat, double(n)], Nat)): Nat =
    add(g(xs), n)
  requireCompiled()

let mk4: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x, x, x, x]
let mk8: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x, x, x, x, x, x, x, x]
let sm: proc(ys: seq[int]): int {.closure.} =
  proc(ys: seq[int]): int =
    var t = 0
    for y in ys: t += y
    t
let lenOf: proc(ys: seq[int]): int {.closure.} =
  proc(ys: seq[int]): int = ys.len

doAssert useDouble(21) == 42
doAssert applyDouble(2, mk4, sm, 5) == 22
doAssert eponymCompiledRepr_applyDouble(2, mk4, sm, 5) == 22
doAssert applyQuad(2, mk8, sm, 5) == 42
doAssert eponymCompiledRepr_applyQuad(2, mk8, sm, 5) == 42
doAssert lenDouble(3, @[1, 1, 1, 1, 1, 1], lenOf) == 9
doAssert eponymCompiledRepr_lenDouble(3, @[1, 1, 1, 1, 1, 1], lenOf) == 9

# Wrong lengths are rejected against the helper-computed length, at
# both boundaries.
var rejected = 0
try:
  discard lenDouble(3, @[1, 2], lenOf)
except CatchableError:
  inc rejected
try:
  discard eponymCompiledRepr_lenDouble(3, @[1, 2], lenOf)
except CatchableError:
  inc rejected
let mkWrong: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x]
try:
  discard applyDouble(2, mkWrong, sm, 5)
except CatchableError:
  inc rejected
try:
  discard eponymCompiledRepr_applyDouble(2, mkWrong, sm, 5)
except CatchableError:
  inc rejected
doAssert rejected == 4

# Generic helper in a signature index (#805 Gate 1): the direct
# entry compiled these shapes while the typed wrapper rejected the
# index -- the plan template classified the bracket type argument
# as a value argument and failed. The template now records only
# the helper's runtime arguments; the adapter calls its compiled
# representation proc, whose retained generic parameters Nim
# infers from those arguments (a phantom parameter was dropped
# from the proc, #866). Converting Bool elements force the typed
# adapter to denote the length, so identity-layout delegation to
# the direct entry cannot mask a missing denotation.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  import "fixtures/sig_closure_helpers.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  proc twice[A: Univ](n: Nat): Nat = add(n, n)
  proc present[A: Univ](o: Option[A]): Nat =
    optionElim[A, lam(z: Option[A]) => Nat](zero,
      lam(x: A) => suc(zero), o)
  proc negCount[A: Univ](b: Bool, n: Nat): Nat =
    boolElim[lam(z: Bool) => Nat](n, suc(n), b)
  # Phantom parameter, local and imported signature-only helpers.
  proc lenTwice(n: Nat, xs: Vec[Bool, twice[Nat](n)],
                g: Pi(ys: Vec[Bool, twice[Nat](n)], Nat)): Nat =
    add(g(xs), n)
  proc lenGDouble(n: Nat, xs: Vec[Bool, gdouble[Nat](n)],
                  g: Pi(ys: Vec[Bool, gdouble[Nat](n)], Nat)): Nat =
    add(g(xs), n)
  # Parameter mentioned in a runtime formal: inferred at the call.
  proc lenPresent(o: Option[Nat], xs: Vec[Bool, present[Nat](o)],
                  g: Pi(ys: Vec[Bool, present[Nat](o)], Nat)): Nat =
    add(g(xs), present[Nat](o))
  # Bool value argument after the type argument: carrier conversion
  # is recorded against the value binders only.
  proc lenNeg(b: Bool, n: Nat, xs: Vec[Bool, negCount[Nat](b, n)],
              g: Pi(ys: Vec[Bool, negCount[Nat](b, n)], Nat)): Nat =
    add(g(xs), negCount[Nat](b, n))
  requireCompiled()

let boolLen: proc(ys: seq[bool]): int {.closure.} =
  proc(ys: seq[bool]): int = ys.len
let intLen: proc(ys: seq[int]): int {.closure.} =
  proc(ys: seq[int]): int = ys.len
doAssert lenTwice(2, @[true, false, true, false], boolLen) == 6
doAssert eponymCompiledRepr_lenTwice(2, @[1, 0, 1, 0], intLen) == 6
doAssert lenGDouble(2, @[true, false, true, false], boolLen) == 6
doAssert eponymCompiledRepr_lenGDouble(2, @[1, 0, 1, 0], intLen) == 6
doAssert lenPresent(some(7), @[true], boolLen) == 2
doAssert eponymCompiledRepr_lenPresent(some(7), @[1], intLen) == 2
doAssert lenNeg(true, 3, @[true, true, true], boolLen) == 6
doAssert lenNeg(false, 3, @[true, true, true, true], boolLen) == 8
doAssert eponymCompiledRepr_lenNeg(1, 3, @[1, 1, 1], intLen) == 6

var genericRejected = 0
try:
  discard lenTwice(2, @[true], boolLen)
except CatchableError:
  inc genericRejected
try:
  discard eponymCompiledRepr_lenTwice(2, @[1], intLen)
except CatchableError:
  inc genericRejected
try:
  discard lenGDouble(2, @[true], boolLen)
except CatchableError:
  inc genericRejected
try:
  discard eponymCompiledRepr_lenGDouble(2, @[1], intLen)
except CatchableError:
  inc genericRejected
try:
  discard lenPresent(some(7), @[true, true], boolLen)
except CatchableError:
  inc genericRejected
try:
  discard eponymCompiledRepr_lenPresent(some(7), @[1, 1], intLen)
except CatchableError:
  inc genericRejected
try:
  discard lenNeg(true, 3, @[true], boolLen)
except CatchableError:
  inc genericRejected
try:
  discard eponymCompiledRepr_lenNeg(1, 3, @[1], intLen)
except CatchableError:
  inc genericRejected
doAssert genericRejected == 8

echo "test_signature_closure_registration: passed"
