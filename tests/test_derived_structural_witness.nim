## Automatic structural witness derivation (#581 Gate 3): a generic
## Univ parameter instantiated with a structural host carrier composed
## of unambiguous registered leaves gets the recursive validation and
## codec a manual `runtimeTypeWitness` declaration would select,
## without the declaration. Ambiguous carriers (int for both Nat and
## Bool-as-int) derive nothing and keep opaque pass-through; an
## explicit witness still chooses and wins.
import eponym_mac
import std/options
import std/strutils

type Point = object
  x: float64
  y: float64

# Derived: Nat is the only int leaf, Bool is native, Float and the
# record carrier are unique. No runtimeTypeWitness anywhere.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  postulate(Float, Univ)
  runtimeType(Float, float64)
  runtimeOption(Option)
  runtimeList(List)
  record(PointRec):
    field(x, Float)
    field(y, Float)
  runtimeType(PointRec, Point)
  proc genericIdentity[A: Univ](value: A): A = value
  proc genericListIdentity[A: Univ](xs: List[A]): List[A] = xs
  requireCompiled()

# Manual twin: the same shape selected by explicit declaration in a
# block where int is ambiguous, for derived = manual behavior.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeTypeWitness(Option[Sig(Nat, Nat)],
    Option[tuple[first: int, second: int]])
  proc manualIdentity[A: Univ](value: A): A = value
  requireCompiled()

proc rejects(body: proc(): string): bool =
  try:
    discard body()
    false
  except ValueError as err:
    err.msg.contains("negative")

when isMainModule:
  # Derived Option[Sig(Nat, Nat)] named-tuple carrier, typed and
  # direct boundaries.
  doAssert genericIdentity[Option[tuple[first: int, second: int]]](
    some((3, 1))) == some((first: 3, second: 1))
  doAssert rejects(proc(): string =
    $genericIdentity[Option[tuple[first: int, second: int]]](
      some((-1, 1))))
  doAssert rejects(proc(): string =
    $eponymCompiledRepr_genericIdentity[
        Option[tuple[first: int, second: int]]](some((3, -2))))
  # Derived = manual: same acceptance and rejection.
  doAssert manualIdentity[Option[tuple[first: int, second: int]]](
    some((3, 1))) == some((first: 3, second: 1))
  doAssert rejects(proc(): string =
    $manualIdentity[Option[tuple[first: int, second: int]]](
      some((-1, 1))))
  # Composition through List and nested Sigma.
  doAssert genericListIdentity[Option[tuple[first: int, second: int]]](
    @[some((1, 2)), none(tuple[first: int, second: int])]).len == 2
  doAssert rejects(proc(): string =
    $genericListIdentity[Option[tuple[first: int, second: int]]](
      @[some((-1, 2))]))
  doAssert rejects(proc(): string =
    $genericIdentity[seq[tuple[first: int, second: int]]](
      @[(first: 1, second: -2)]))
  # Sig(Nat, Bool) with native Bool leaf; Float and record leaves
  # compose without validation obligations of their own.
  doAssert genericIdentity[Option[tuple[first: int, second: bool]]](
    some((3, true))) == some((first: 3, second: true))
  doAssert rejects(proc(): string =
    $genericIdentity[Option[tuple[first: int, second: bool]]](
      some((-3, true))))
  doAssert genericIdentity[seq[Option[float64]]](
    @[some(1.5), none(float64)]).len == 2
  doAssert genericIdentity[Option[Point]](
    some(Point(x: 1.0, y: 2.0))).get.x == 1.0
  doAssert rejects(proc(): string =
    $genericIdentity[tuple[first: Point, second: int]](
      (first: Point(x: 1.0, y: 2.0), second: -3)))
  # Ambiguous int in the manual block: shapes without an explicit
  # witness stay opaque pass-through, exactly as before derivation.
  doAssert manualIdentity[seq[int]](@[-1, -2]) == @[-1, -2]
  doAssert manualIdentity[tuple[first: int, second: int]](
    (first: -1, second: 5)).first == -1
  # Unmatched carriers stay opaque in the derived block too.
  doAssert genericIdentity[string]("hi") == "hi"
  echo "derived structural witness ok"
