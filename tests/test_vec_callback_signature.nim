## Vec inside a callback signature (#805): the host closure stays
## `seq`-based, so the generated direct procedure wraps it in an
## invocation adapter that validates Vec argument/result lengths (and
## scalar element domains) against the checked lengths on every call.
##
## Representation note: a pure-length binder gives first-order Vec
## parameters the `array[n, T]` representation, which cannot flow into a
## `seq`-based callback without a coercion (fail-closed, named). The
## variable-length cases below therefore denote the length at runtime
## (the body computes with it), so the Vec argument and the callback
## share the `seq` representation; literal-length callbacks are fed
## `cons`-built seqs and their results consumed by `vecElim`.
import eponym_mac
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc applyVecCallback(n: Nat, f: Pi(xs: Vec[Nat, n], Nat),
                        xs: Vec[Nat, n]): Nat =
    add (f xs) (add n zero)
  proc sumMakeVecCallback(n: Nat, f: Pi(x: Nat, Vec[Nat, n]),
                          x: Nat): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      n, f x)

  # Literal length: callbacks remain seq-based even though a first-order
  # Vec[Nat, 2] would cross as array[2, int].
  proc applyLiteralVecCallback(f: Pi(xs: Vec[Nat, 2], Nat)): Nat =
    f (cons[Nat, 1](3, cons[Nat, 0](4, vecnil[Nat]())))
  proc sumLiteralVecCallback(f: Pi(x: Nat, Vec[Nat, 2])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add x ih,
      2, f 0)

  # Callback stored in a Vec container.
  proc applyFirstVecCallback(n: Nat,
      fs: Vec[Pi(xs: Vec[Nat, n], Nat), n], xs: Vec[Nat, n]): Nat =
    add (vecElim[Pi(xs: Vec[Nat, n], Nat),
      lam(i: Nat) => lam(ys: Vec[Pi(xs: Vec[Nat, n], Nat), i]) => Nat](
      zero,
      lam(i: Nat) => lam(f: Pi(xs: Vec[Nat, n], Nat)) =>
        lam(tail: Vec[Pi(xs: Vec[Nat, n], Nat), i]) =>
          lam(ih: Nat) => f xs,
      n, fs)) (add n zero)

  # Returned callback: the typed wrapper returns a closure over the
  # runtime length, and host calls still validate through the adapter.
  proc returnVecCallback(n: Nat, f: Pi(ys: Vec[Nat, n], Nat)):
      Pi(ys: Vec[Nat, n], Nat) =
    lam(ys: Vec[Nat, n]) => add (f ys) (add n zero)
  requireCompiled()

let sumSeq: proc(xs: seq[int]): int {.closure.} =
  proc(xs: seq[int]): int =
    var total = 0
    for x in xs: total += x
    total
let replicate: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x, x + 1, x + 2]
let pair: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x + 10, x + 11]
let wrongLength: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x]

doAssert applyVecCallback(3, sumSeq, @[1, 2, 3]) == 9
doAssert eponymCompiledRepr_applyVecCallback(3, sumSeq, @[1, 2, 3]) == 9
doAssert applyVecCallback(0, sumSeq, @[]) == 0
doAssert sumMakeVecCallback(3, replicate, 10) == 33
doAssert eponymCompiledRepr_sumMakeVecCallback(3, replicate, 10) == 33
doAssert applyLiteralVecCallback(sumSeq) == 7
doAssert eponymCompiledRepr_applyLiteralVecCallback(sumSeq) == 7
doAssert sumLiteralVecCallback(pair) == 21
doAssert eponymCompiledRepr_sumLiteralVecCallback(pair) == 21
doAssert applyFirstVecCallback(2, @[sumSeq, sumSeq], @[10, 20]) == 32
doAssert eponymCompiledRepr_applyFirstVecCallback(2, @[sumSeq, sumSeq],
  @[10, 20]) == 32

let returned = returnVecCallback(2, sumSeq)
doAssert returned(@[5, 6]) == 13
doAssert eponymCompiledRepr_returnVecCallback(2, sumSeq, @[5, 6]) == 13

# Wrong-length callback results are rejected at the adapter, typed and
# direct, for variable and literal lengths.
for attempt in 0 .. 3:
  var rejected = false
  try:
    case attempt
    of 0: discard sumMakeVecCallback(3, wrongLength, 10)
    of 1: discard eponymCompiledRepr_sumMakeVecCallback(3, wrongLength, 10)
    of 2: discard sumLiteralVecCallback(wrongLength)
    else: discard eponymCompiledRepr_sumLiteralVecCallback(wrongLength)
  except ValueError as error:
    rejected = "repr Vec length mismatch" in error.msg
  doAssert rejected

# A wrong-length first-order Vec argument is rejected before the
# callback runs.
var inputRejected = false
try:
  discard applyVecCallback(3, sumSeq, @[1, 2])
except ValueError as error:
  inputRejected = "repr Vec length mismatch: expected 3, got 2" in error.msg
doAssert inputRejected

# Bool elements under runtimeType(Bool, int): the typed wrapper exposes
# seq[bool] callbacks, the direct boundary takes seq[int] and rejects
# noncanonical elements and wrong lengths.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc countBoolVec(n: Nat, f: Pi(xs: Vec[Bool, n], Nat),
                    xs: Vec[Bool, n]): Nat =
    add (f xs) (add n zero)
  proc countMakeBoolVec(f: Pi(x: Nat, Vec[Bool, 3])): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => add (boolElim (lam(u: Bool) => Nat) 1 0 y) ih,
      3, f 0)
  requireCompiled()

let countTrue: proc(xs: seq[bool]): int {.closure.} =
  proc(xs: seq[bool]): int =
    var total = 0
    for x in xs:
      if x: inc total
    total
let countTrueDirect: proc(xs: seq[int]): int {.closure.} =
  proc(xs: seq[int]): int =
    var total = 0
    for x in xs: total += x
    total
let boolTriple: proc(x: int): seq[bool] {.closure.} =
  proc(x: int): seq[bool] = @[true, false, true]
let boolTripleDirect: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[1, 0, 1]
let boolWrongLength: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[1]
let boolNoncanonical: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[1, 2, 0]

doAssert countBoolVec(3, countTrue, @[true, false, true]) == 5
doAssert eponymCompiledRepr_countBoolVec(3, countTrueDirect, @[1, 0, 1]) == 5
doAssert countMakeBoolVec(boolTriple) == 2
doAssert eponymCompiledRepr_countMakeBoolVec(boolTripleDirect) == 2

var boolLengthRejected = false
try:
  discard eponymCompiledRepr_countMakeBoolVec(boolWrongLength)
except ValueError as error:
  boolLengthRejected = "repr Vec length mismatch" in error.msg
doAssert boolLengthRejected

var boolCanonicalRejected = false
try:
  discard eponymCompiledRepr_countMakeBoolVec(boolNoncanonical)
except ValueError:
  boolCanonicalRejected = true
doAssert boolCanonicalRejected

# Computed length indices (#805): arithmetic over denoted binders and
# a conditional over a denoted Bool binder evaluate in the invocation
# adapter and the typed wrapper alike. `mul` in particular must not
# depend on the body calling `mul` — signature-only callees are not
# registered from the body closure.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)

  proc applyMulVecCallback(n: Nat, m: Nat,
      f: Pi(xs: Vec[Nat, mul(n, m)], Nat), xs: Vec[Nat, mul(n, m)]): Nat =
    add(f xs, add(n, m))
  proc applyAddVecCallback(n: Nat, m: Nat,
      f: Pi(xs: Vec[Nat, add(n, m)], Nat), xs: Vec[Nat, add(n, m)]): Nat =
    add(f xs, add(n, m))
  proc applyCondVecCallback(b: Bool,
      f: Pi(xs: Vec[Nat, boolElim(lam(u: Bool) => Nat, 2, 1, b)], Nat),
      xs: Vec[Nat, boolElim(lam(u: Bool) => Nat, 2, 1, b)]): Nat =
    add(f xs, boolElim(lam(u: Bool) => Nat, 2, 1, b))
  requireCompiled()

doAssert applyMulVecCallback(2, 3, sumSeq, @[1, 2, 3, 4, 5, 6]) == 26
doAssert eponymCompiledRepr_applyMulVecCallback(2, 3, sumSeq,
  @[1, 2, 3, 4, 5, 6]) == 26
doAssert applyAddVecCallback(2, 1, sumSeq, @[1, 2, 3]) == 9
doAssert eponymCompiledRepr_applyAddVecCallback(2, 1, sumSeq,
  @[1, 2, 3]) == 9
doAssert applyCondVecCallback(true, sumSeq, @[10, 20]) == 32
doAssert eponymCompiledRepr_applyCondVecCallback(true, sumSeq,
  @[10, 20]) == 32
doAssert applyCondVecCallback(false, sumSeq, @[10]) == 11
doAssert eponymCompiledRepr_applyCondVecCallback(false, sumSeq,
  @[10]) == 11

# Wrong lengths against computed indices are rejected typed and direct.
for attempt in 0 .. 5:
  var rejected = false
  try:
    case attempt
    of 0: discard applyMulVecCallback(2, 3, sumSeq, @[1, 2, 3])
    of 1: discard eponymCompiledRepr_applyMulVecCallback(2, 3, sumSeq,
            @[1, 2, 3])
    of 2: discard applyAddVecCallback(2, 1, sumSeq, @[1, 2])
    of 3: discard eponymCompiledRepr_applyAddVecCallback(2, 1, sumSeq,
            @[1, 2])
    of 4: discard applyCondVecCallback(true, sumSeq, @[10])
    else: discard eponymCompiledRepr_applyCondVecCallback(false, sumSeq,
            @[10, 20])
  except ValueError as error:
    rejected = "repr Vec length mismatch" in error.msg
  doAssert rejected

# Parenthesized and command-spelling indices (#805 consolidation): the
# checked term has no parenthesis or command node, so `Vec[Nat, (n)]`
# and `Vec[Nat, (add n m)]` elaborated and direct-compiled while the
# typed wrapper's separate index language rejected them as undenoted.
# Both analyses now classify into the shared NatIndexPlan and lower
# through the one lowering, so the spellings agree at both boundaries.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)

  proc applyParenVecCallback(n: Nat, g: Pi(ys: Vec[Nat, (n)], Nat),
                             xs: Vec[Nat, (n)]): Nat =
    add (g xs) (add n zero)
  proc applyParenAddVecCallback(n: Nat, m: Nat,
      g: Pi(ys: Vec[Nat, (add n m)], Nat),
      xs: Vec[Nat, (add n m)]): Nat =
    add (g xs) (add n (add m zero))
  proc applyParenSucVecCallback(n: Nat,
      g: Pi(ys: Vec[Nat, (suc n)], Nat), xs: Vec[Nat, (suc n)]): Nat =
    add (g xs) (add n zero)
  requireCompiled()

doAssert applyParenVecCallback(2, sumSeq, @[10, 20]) == 32
doAssert eponymCompiledRepr_applyParenVecCallback(2, sumSeq,
  @[10, 20]) == 32
doAssert applyParenAddVecCallback(1, 2, sumSeq, @[10, 20, 30]) == 63
doAssert eponymCompiledRepr_applyParenAddVecCallback(1, 2, sumSeq,
  @[10, 20, 30]) == 63
doAssert applyParenSucVecCallback(2, sumSeq, @[10, 20, 30]) == 62
doAssert eponymCompiledRepr_applyParenSucVecCallback(2, sumSeq,
  @[10, 20, 30]) == 62

# Wrong lengths against parenthesized indices are rejected typed and
# direct, with the same mismatch diagnostic as the call spelling.
for attempt in 0 .. 5:
  var rejected = false
  try:
    case attempt
    of 0: discard applyParenVecCallback(2, sumSeq, @[10])
    of 1: discard eponymCompiledRepr_applyParenVecCallback(2, sumSeq, @[10])
    of 2: discard applyParenAddVecCallback(1, 2, sumSeq, @[10, 20])
    of 3: discard eponymCompiledRepr_applyParenAddVecCallback(1, 2,
            sumSeq, @[10, 20])
    of 4: discard applyParenSucVecCallback(2, sumSeq, @[10, 20])
    else: discard eponymCompiledRepr_applyParenSucVecCallback(2, sumSeq,
            @[10, 20])
  except ValueError as error:
    rejected = "repr Vec length mismatch" in error.msg
  doAssert rejected

# Dependent Vec callback (#805): `Pi(k: Nat, Pi(xs: Vec[A, k],
# Vec[B, k]))` is claimed by the same typed adapter plan as any other
# callback. A converting element (Bool-as-int) inside the dependent
# telescope previously rejected the whole definition at the typed
# boundary -- the plan returned nil for `checkedDependentVecCallback`
# -- while the identical element in a non-dependent Vec callback
# adapted compositionally. The bakVector nodes record their length
# obligation against the callback's own binder placeholder; length
# validation stays with the direct entry's invocation adapter, the
# one authority, so wrong lengths and noncanonical elements reject
# at both boundaries with the same diagnostics.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc applyDepBoolVec(n: Nat,
      f: Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])),
      xs: Vec[Bool, n]): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => add (boolElim (lam(u: Bool) => Nat) 1 0 y) ih,
      n, f n xs)
  proc returnDepBoolVec(
      f: Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k]))):
      Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])) =
    lam(k: Nat) => lam(xs: Vec[Bool, k]) => f k xs
  proc applyDepBoolVecInPair(n: Nat,
      p: Sig(Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])), Bool),
      xs: Vec[Bool, n]): Nat =
    add (vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => add (boolElim (lam(u: Bool) => Nat) 1 0 y) ih,
      n, fst(p) n xs)) (boolElim (lam(u: Bool) => Nat) 10 0 (snd p))
  proc applyDepBoolVecInVec(n: Nat,
      fs: Vec[Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])), n],
      xs: Vec[Bool, n]): Nat =
    vecElim[Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])),
      lam(i: Nat) =>
        lam(ys: Vec[Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])), i]) =>
          Nat](
      zero,
      lam(i: Nat) =>
        lam(f: Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k]))) =>
        lam(tail: Vec[Pi(k: Nat, Pi(xs: Vec[Bool, k], Vec[Bool, k])), i]) =>
        lam(ih: Nat) =>
          vecElim[Bool, lam(j: Nat) => lam(ys: Vec[Bool, j]) => Nat](
            zero,
            lam(j: Nat) => lam(y: Bool) => lam(rest: Vec[Bool, j]) =>
              lam(jh: Nat) =>
                add (boolElim (lam(u: Bool) => Nat) 1 0 y) jh,
            n, f n xs),
      n, fs)
  requireCompiled()

let depIdBool: proc(k: int, xs: seq[bool]): seq[bool] {.closure.} =
  proc(k: int, xs: seq[bool]): seq[bool] = xs
let depIdBoolDirect: proc(k: int, xs: seq[int]): seq[int] {.closure.} =
  proc(k: int, xs: seq[int]): seq[int] = xs
let depWrongLength: proc(k: int, xs: seq[bool]): seq[bool] {.closure.} =
  proc(k: int, xs: seq[bool]): seq[bool] = @[true]
let depWrongLengthDirect: proc(k: int, xs: seq[int]): seq[int] {.closure.} =
  proc(k: int, xs: seq[int]): seq[int] = @[1]
let depNoncanonicalDirect: proc(k: int, xs: seq[int]): seq[int] {.closure.} =
  proc(k: int, xs: seq[int]): seq[int] = @[1, 2]

doAssert applyDepBoolVec(2, depIdBool, @[true, false]) == 1
doAssert eponymCompiledRepr_applyDepBoolVec(2, depIdBoolDirect,
  @[1, 0]) == 1
doAssert applyDepBoolVec(0, depIdBool, @[]) == 0
let returnedDep = returnDepBoolVec(depIdBool)
doAssert returnedDep(3, @[true, true, false]) == @[true, true, false]
doAssert eponymCompiledRepr_returnDepBoolVec(depIdBoolDirect, 2,
  @[1, 0]) == @[1, 0]
doAssert applyDepBoolVecInPair(2, (depIdBool, true),
  @[true, false]) == 11
doAssert eponymCompiledRepr_applyDepBoolVecInPair(2,
  (depIdBoolDirect, 1), @[1, 0]) == 11
doAssert applyDepBoolVecInVec(2, @[depIdBool, depIdBool],
  @[true, false]) == 1
doAssert eponymCompiledRepr_applyDepBoolVecInVec(2,
  @[depIdBoolDirect, depIdBoolDirect], @[1, 0]) == 1

# Wrong-length dependent results reject typed and direct, including
# through the returned callback; a noncanonical direct element
# rejects at the invocation adapter.
for attempt in 0 .. 4:
  var rejected = false
  try:
    case attempt
    of 0: discard applyDepBoolVec(2, depWrongLength, @[true, false])
    of 1: discard eponymCompiledRepr_applyDepBoolVec(2,
            depWrongLengthDirect, @[1, 0])
    of 2: discard returnedDep(2, @[true])
    of 3: discard eponymCompiledRepr_returnDepBoolVec(
            depWrongLengthDirect, 2, @[1, 0])
    else: discard eponymCompiledRepr_applyDepBoolVec(2,
            depNoncanonicalDirect, @[1, 0])
  except ValueError as error:
    rejected = if attempt == 4: true
               else: "repr Vec length mismatch" in error.msg or
                 "runtime callback Vec output length" in error.msg
  doAssert rejected

echo "test_vec_callback_signature: Vec callback adapter checks passed"
