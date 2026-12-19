## Nested Vec allocations at the boundary (#581 Gate 4).
##
## Two deep-copy sites removed:
## - A fold/option element binder whose carrier contains a seq
##   borrows the element (`{.cursor.}` let over the element
##   lvalue) when the generated step body only reads through it,
##   instead of deep-copying the inner buffer per step. An
##   escaping/stored/captured element keeps the owning copy.
## - The typed wrapper mirrors the direct entry's `sink` formal
##   for an unadapted seq argument whose body needs ownership, so
##   a temporary moves through both entries instead of
##   deep-copying at the wrapper. An lvalue still copies exactly
##   once, and the returned buffer is independent of the caller's.
## Forged inner lengths / negative elements reject at typed and
## direct boundaries as before.
import std/[macros, options]
import eponym_mac
import eponym_embed

proc rejects(body: proc()): bool =
  try:
    body()
    false
  except ValueError:
    true

macro formalIsSink(p: typed): untyped =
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
  import "../lib/option.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc nestedNatId(m: Nat, xs: Vec[Vec[Nat, 3], m]):
      Sig(Nat, Vec[Vec[Nat, 3], m]) = (m, xs)
  proc idNested(m: Nat, xs: Vec[Option[Vec[Int, 3]], m]):
      Sig(Nat, Vec[Option[Vec[Int, 3]], m]) = (m, xs)
  # Read-only nested scan: element binder borrows each row.
  proc nestedHeadSum(m: Nat, xs: Vec[Vec[Nat, 3], m]): Nat =
    vecElim[Vec[Nat, 3],
        lam(i: Nat) => lam(ys: Vec[Vec[Nat, 3], i]) => Nat](
      zero,
      lam(i: Nat) => lam(row: Vec[Nat, 3]) =>
        lam(tail: Vec[Vec[Nat, 3], i]) => lam(ih: Nat) =>
          add ih (vecElim[Nat,
              lam(j: Nat) => lam(zs: Vec[Nat, j]) => Nat](
            zero, lam(j: Nat) => lam(z: Nat) =>
              lam(t2: Vec[Nat, j]) => lam(ih2: Nat) => z,
            3, row)),
      m, xs)
  # Read-only Option element scan.
  proc optHeadSum(m: Nat, xs: Vec[Option[Vec[Nat, 3]], m]): Nat =
    vecElim[Option[Vec[Nat, 3]],
        lam(i: Nat) => lam(ys: Vec[Option[Vec[Nat, 3]], i]) => Nat](
      zero,
      lam(i: Nat) => lam(o: Option[Vec[Nat, 3]]) =>
        lam(tail: Vec[Option[Vec[Nat, 3]], i]) => lam(ih: Nat) =>
          add ih (optionElim[Vec[Nat, 3],
              lam(z: Option[Vec[Nat, 3]]) => Nat](
            zero,
            lam(row: Vec[Nat, 3]) =>
              vecElim[Nat, lam(j: Nat) => lam(zs: Vec[Nat, j]) => Nat](
                zero, lam(j: Nat) => lam(z: Nat) =>
                  lam(t2: Vec[Nat, j]) => lam(ih2: Nat) => z,
                3, row),
            o)),
      m, xs)
  # Escaping element: the row is returned inside Option; owning copy.
  proc optRow(o: Option[Vec[Nat, 3]]): Option[Vec[Nat, 3]] =
    optionElim[Vec[Nat, 3], lam(z: Option[Vec[Nat, 3]]) =>
        Option[Vec[Nat, 3]]](
      none[Vec[Nat, 3]](),
      lam(row: Vec[Nat, 3]) => some[Vec[Nat, 3]](row),
      o)
  requireCompiled()

when isMainModule:
  # Structural: identity wrapper and direct entry both sink; the
  # read-only scan borrows at both entries.
  doAssert formalIsSink(nestedNatId),
    "identity typed wrapper should mirror the sink formal"
  doAssert formalIsSink(eponymCompiledRepr_nestedNatId)
  doAssert not formalIsSink(nestedHeadSum),
    "read-only nested scan wrapper should borrow"
  doAssert not formalIsSink(eponymCompiledRepr_nestedHeadSum)

  var rows = @[@[1, 2, 3], @[4, 5, 6], @[7, 8, 9]]
  doAssert nestedHeadSum(3, rows) == 12
  doAssert eponymCompiledRepr_nestedHeadSum(3, rows) == 12
  doAssert rows == @[@[1, 2, 3], @[4, 5, 6], @[7, 8, 9]]
  var opts = @[some(@[1, 2, 3]), none(seq[int]), some(@[7, 8, 9])]
  doAssert optHeadSum(3, opts) == 8

  # Identity: result independent of caller buffer both ways.
  var idRes = nestedNatId(3, rows)
  doAssert idRes == (3, rows)
  idRes[1][0][0] = 99
  doAssert rows[0][0] == 1
  rows[1][0] = 44
  doAssert idRes[1][1][0] == 4
  rows[1][0] = 4
  # Temporary identity moves through; value correct.
  doAssert nestedNatId(2, @[@[1, 2, 3], @[4, 5, 6]])[1] ==
    @[@[1, 2, 3], @[4, 5, 6]]
  var nested = @[some(@[1, 2, 3]), none(seq[int])]
  doAssert idNested(2, nested)[1] == nested

  # Escaping element is an independent copy.
  var head = optRow(some(rows[0])).get
  doAssert head == @[1, 2, 3]
  head[0] = 99
  doAssert rows[0][0] == 1

  # Forged inputs reject at typed and direct boundaries.
  doAssert rejects(proc() = discard nestedNatId(2, rows))
  doAssert rejects(proc() =
    discard nestedNatId(3, @[@[1, 2], @[4, 5, 6], @[7, 8, 9]]))
  doAssert rejects(proc() =
    discard nestedNatId(3, @[@[1, -2, 3], @[4, 5, 6], @[7, 8, 9]]))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_nestedNatId(3,
      @[@[1, 2], @[4, 5, 6], @[7, 8, 9]]))
  doAssert rejects(proc() =
    discard nestedHeadSum(3, @[@[1, 2], @[4, 5, 6], @[7, 8, 9]]))
  doAssert rejects(proc() =
    discard eponymCompiledRepr_nestedHeadSum(3,
      @[@[1, -2, 3], @[4, 5, 6], @[7, 8, 9]]))
  echo "nested vec borrow ok"
