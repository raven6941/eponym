## Vec/List argument borrow at the boundary (#581 Gate 4).
##
## A quantity-1 `seq` parameter whose generated body only reads the
## buffer (eliminator fold, length/index reads, validation scan)
## borrows it: the direct formal is a plain `seq`, the fold
## scrutinee binding is a `{.cursor.}` let, and the typed wrapper
## passes the caller's buffer through with no allocation or copy.
## A body that needs ownership -- returning the buffer, passing it
## to a callee, lifting it into a mutable chain -- keeps the
## `sink` formal (#413), so the wrapper still copies once at entry
## and a caller-retained buffer is never mutated or aliased.
## Wrong-length and noncanonical-element rejection are unchanged
## at typed and direct boundaries.
import std/macros
import eponym_mac
import eponym_embed

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

macro formalIsSink(p: typed): untyped =
  ## Does any formal of the emitted proc use `sink`?
  let impl = getImpl(p)
  var hasSink = false
  proc walk(n: NimNode) =
    if n.kind == nnkCommand and n.len > 0 and $n[0] == "sink":
      hasSink = true
    for c in n:
      walk(c)
  walk(impl)
  result = newLit(hasSink)

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  # Read-only fold: borrows.
  proc vecIntSum(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt y ih, n, xs)
  proc vecNatSum(n: Nat, xs: Vec[Nat, n]): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih, n, xs)
  proc vecBoolCount(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => boolElim(lam(u: Bool) => Nat) (suc ih) ih y,
      n, xs)
  # Identity return: ownership position, keeps `sink`.
  proc idVecInt(n: Nat, xs: Vec[Int, n]): Sig(Nat, Vec[Int, n]) =
    (n, xs)
  requireCompiled()

when isMainModule:
  # Structural: read-only folds borrow, identity keeps sink.
  doAssert not formalIsSink(eponymCompiledRepr_vecIntSum),
    "read-only Vec fold formal should borrow, not sink"
  doAssert not formalIsSink(eponymCompiledRepr_vecNatSum),
    "read-only Nat Vec fold formal should borrow, not sink"
  doAssert not formalIsSink(eponymCompiledRepr_vecBoolCount),
    "read-only Bool Vec fold formal should borrow, not sink"
  doAssert formalIsSink(eponymCompiledRepr_idVecInt),
    "identity return keeps the sink formal"

  # Semantics at typed and direct boundaries; caller buffer intact.
  var xs = @[1, 2, 3, 4]
  doAssert vecIntSum(4, xs) == 10
  doAssert vecNatSum(4, xs) == 10
  doAssert eponymCompiledRepr_vecIntSum(4, xs) == 10
  doAssert eponymCompiledRepr_vecNatSum(4, xs) == 10
  doAssert vecBoolCount(4, @[true, false, true, true]) == 3
  doAssert eponymCompiledRepr_vecBoolCount(4, @[1, 0, 1, 1]) == 3
  doAssert xs == @[1, 2, 3, 4], "borrowed buffer mutated: " & $xs
  doAssert vecIntSum(0, newSeq[int]()) == 0

  # Identity still returns an independent copy.
  var retained = @[7, 8, 9]
  let packed = idVecInt(3, retained)
  doAssert packed == (3, @[7, 8, 9])
  retained[0] = 70
  doAssert packed[1] == @[7, 8, 9],
    "identity result aliases the caller buffer"

  # Wrong length / noncanonical elements still reject, both entries.
  doAssert rejects(proc() = discard vecIntSum(3, xs)),
    "typed wrong length not rejected"
  doAssert rejects(proc() = discard eponymCompiledRepr_vecIntSum(5, xs)),
    "direct wrong length not rejected"
  doAssert rejects(proc() = discard vecNatSum(4, @[1, -2, 3, 4])),
    "typed negative Nat element not rejected"
  doAssert rejects(
    proc() = discard eponymCompiledRepr_vecBoolCount(2, @[1, 2])),
    "direct noncanonical Bool element not rejected"

  echo "test_vec_borrow_boundary: passed"
