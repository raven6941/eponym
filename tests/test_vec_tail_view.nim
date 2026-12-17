## Vec/List tail view (#581 Gate 4 follow-up).
##
## A `vecElim`/`listElim` cons body that inspects its tail only as an
## eliminator scrutinee binds a zero-copy suffix window
## (`EponymSeqView`) instead of slicing the suffix at every step; a
## pure cons body using neither accumulator nor tail compiles to the
## outermost step alone (head-only shortcut), so adjacent-head
## inspection is linear. Tail uses that need the `seq` carrier
## (escaping in a result, passing to a defined function, capture by a
## lambda) keep materializing. Semantics and wrong-length rejection
## are unchanged at typed and direct boundaries.
import eponym_mac
import eponym_embed

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  # Adjacent-head inspection: tail only as nested scrutinee, nested
  # cons body is head-only.
  proc adjHeads(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt(ih, addInt(y,
          vecElim[Int, lam(j: Nat) => lam(zs: Vec[Int, j]) => Int](
            0, lam(j: Nat) => lam(z: Int) => lam(t2: Vec[Int, j]) =>
              lam(ih2: Int) => z, i, tail))), n, xs)

  # Nested fold over the tail at every step (view, no suffix copy).
  proc tailSums(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt(ih,
          vecElim[Int, lam(j: Nat) => lam(zs: Vec[Int, j]) => Int](
            0, lam(j: Nat) => lam(z: Int) => lam(t2: Vec[Int, j]) =>
              lam(ih2: Int) => addInt(z, ih2), i, tail)), n, xs)

  # Head-only fold directly: cons body ignores accumulator and tail.
  proc headOrZero(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => y, n, xs)

  # Tail escapes in the result: materializes, semantics unchanged.
  proc dropHead(n: Nat, xs: Vec[Int, n]): Sig(k: Nat, Vec[Int, k]) =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) =>
        Sig(k: Nat, Vec[Int, k])](
      (zero, vecnil[Int]()),
      lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Sig(k: Nat, Vec[Int, k])) => (i, tail), n, xs)

  requireCompiled()

doAssert adjHeads(0, @[]) == 0
doAssert adjHeads(1, @[5]) == 5
doAssert adjHeads(4, @[1, 2, 3, 4]) == (1 + 2) + (2 + 3) + (3 + 4) + 4
doAssert tailSums(0, @[]) == 0
doAssert tailSums(4, @[1, 2, 3, 4]) == (2 + 3 + 4) + (3 + 4) + 4
doAssert headOrZero(0, @[]) == 0
doAssert headOrZero(3, @[7, 8, 9]) == 7
doAssert dropHead(3, @[1, 2, 3]) == (2, @[2, 3])
doAssert dropHead(0, @[]) == (0, newSeq[int]())
# Wrong length rejects at the typed boundary and the direct entry.
doAssert rejects(proc() = discard adjHeads(3, @[1, 2]))
doAssert rejects(proc() = discard eponymCompiledRepr_adjHeads(3, @[1, 2]))
doAssert rejects(proc() = discard tailSums(1, @[1, 2]))

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeList(List)
  proc listAdjHeads(xs: List[Int]): Int =
    listElim[Int, lam(ys: List[Int]) => Int](
      0, lam(y: Int) => lam(tail: List[Int]) =>
        lam(ih: Int) => addInt(ih, addInt(y,
          listElim[Int, lam(zs: List[Int]) => Int](
            0, lam(z: Int) => lam(t2: List[Int]) =>
              lam(ih2: Int) => z, tail))), xs)
  proc listHeadOrZero(xs: List[Int]): Int =
    listElim[Int, lam(ys: List[Int]) => Int](
      0, lam(y: Int) => lam(tail: List[Int]) =>
        lam(ih: Int) => y, xs)
  requireCompiled()

doAssert listAdjHeads(newSeq[int]()) == 0
doAssert listAdjHeads(@[1, 2, 3]) == (1 + 2) + (2 + 3) + 3
doAssert listHeadOrZero(newSeq[int]()) == 0
doAssert listHeadOrZero(@[7, 8]) == 7

echo "vec tail view ok"
