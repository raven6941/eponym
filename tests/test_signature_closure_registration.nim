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
echo "test_signature_closure_registration: passed"
