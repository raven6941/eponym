## Direct-entry boundary validation precedence (#805).
##
## The direct entry validates each data position in two phases: every
## Vec length (shape) check for the position runs before any scalar
## domain check (Nat nonnegativity, Bool-as-int canonicality) scans
## the position's elements. A malformed shape therefore reports as a
## length mismatch even when an earlier element also violates its
## scalar domain -- including across nested rows and Sigma
## components, where an interleaved walk would report the scalar
## violation first. Scalar-only positions (no live Vec) validate
## before Vec positions, in parameter order within each group.
##
## These pins characterize the order the unified boundary-validation
## walk must preserve; they were verified against the previous
## two-walk implementation (appendVecShapeChecks, then
## appendRuntimeScalarChecks).
import eponym_mac
import std/[options, strutils]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeVector(Vec)

  proc countTrue(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool](lam(i: Nat) => lam(v: Vec[Bool, i]) => Nat, zero,
      lam(i: Nat) => lam(x: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) =>
          add(boolElim(lam(b: Bool) => Nat, suc zero, zero, x), ih),
      n, xs)
  proc countNested(m: Nat, n: Nat, xss: Vec[Vec[Bool, n], m]): Nat =
    vecElim[Vec[Bool, n],
      lam(i: Nat) => lam(v: Vec[Vec[Bool, n], i]) => Nat](
      zero,
      lam(i: Nat) => lam(row: Vec[Bool, n]) =>
        lam(tail: Vec[Vec[Bool, n], i]) => lam(ih: Nat) => add(m, add(n, ih)),
      m, xss)
  proc twoVecPack(n: Nat, m: Nat,
      p: Sig(xs: Vec[Bool, n], Vec[Nat, m])):
      Sig(Sig(xs: Vec[Bool, n], Vec[Nat, m]), Nat) = (p, add(n, m))
  proc optionVecCount(n: Nat, x: Option[Vec[Bool, n]]):
      Sig(Option[Vec[Bool, n]], Nat) = (x, n)
  proc vecThenNat(n: Nat, xs: Vec[Bool, n], k: Nat):
      Sig(Vec[Bool, n], Nat) = (xs, add(n, k))
  proc natOptionCount(x: Option[Nat]): Option[Nat] = x
  proc boolVecFrom(f: Pi(x: Nat, Bool)): Vec[Bool, 1] =
    cons[Bool, 0](f 0, vecnil[Bool]())
  requireCompiled()

# List and Vec constructor names collide in one block, so the
# List scalar position lives in its own block.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeList(List)

  proc boolListCount(xs: List[Bool]): List[Bool] = xs
  requireCompiled()

proc expectRejected(message, fragment: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = fragment in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert countTrue(2, @[true, false]) == 1
  doAssert eponymCompiledRepr_countTrue(2, @[1, 0]) == 1
  doAssert eponymCompiledRepr_countNested(2, 2, @[@[1, 0], @[0, 1]]) == 8
  doAssert eponymCompiledRepr_twoVecPack(2, 2, (@[1, 0], @[7, 8])) == ((@[1, 0], @[7, 8]), 4)
  doAssert eponymCompiledRepr_optionVecCount(2, some(@[1, 0])) == (some(@[1, 0]), 2)
  doAssert boolVecFrom(proc(x: int): bool = true) == @[true]

  # Shape before scalar within one position: wrong length and a
  # noncanonical element report the length.
  expectRejected("vec length before element scalar",
    "repr Vec length mismatch", proc() =
      discard eponymCompiledRepr_countTrue(3, @[2, 0]))
  # Nested: row 1 has a noncanonical element, row 2 has the wrong
  # length. Every shape check precedes the scalar scan, so the
  # length reports -- an interleaved walk would report row 1's Bool.
  expectRejected("nested inner length before earlier row scalar",
    "repr Vec length mismatch", proc() =
      discard eponymCompiledRepr_countNested(2, 2, @[@[2, 0], @[1]]))
  expectRejected("nested outer length before element scalar",
    "repr Vec length mismatch", proc() =
      discard eponymCompiledRepr_countNested(3, 2, @[@[2, 0]]))
  # Sigma: first component's scalar violation vs second component's
  # wrong length -- shape phase covers both components first.
  expectRejected("sigma second length before first scalar",
    "repr Vec length mismatch", proc() =
      discard eponymCompiledRepr_twoVecPack(2, 2, (@[2, 0], @[7])))
  # Containers of Vecs: same phase order through Option.
  expectRejected("option vec length before element scalar",
    "repr Vec length mismatch", proc() =
      discard eponymCompiledRepr_optionVecCount(2, some(@[2, 0, 1])))

  # Scalar violations still reject when the shape is well-formed, in
  # Vec, List, and Option positions.
  expectRejected("vec element scalar", "runtime Bool integer payload",
    proc() = discard eponymCompiledRepr_countTrue(2, @[2, 0]))
  expectRejected("nested element scalar", "runtime Bool integer payload",
    proc() =
      discard eponymCompiledRepr_countNested(1, 2, @[@[1, 2]]))
  expectRejected("list element scalar", "runtime Bool integer payload",
    proc() = discard eponymCompiledRepr_boolListCount(@[1, 2]))
  expectRejected("option element scalar", "runtime Nat cannot be negative",
    proc() = discard eponymCompiledRepr_natOptionCount(some(-1)))
  expectRejected("sigma second element scalar",
    "runtime Nat cannot be negative", proc() =
      discard eponymCompiledRepr_twoVecPack(2, 2, (@[1, 0], @[-3, 0])))

  # Across parameters: scalar-only positions validate before Vec
  # positions, so the negative Nat reports before the Vec length.
  expectRejected("scalar-only param before vec param",
    "runtime Nat cannot be negative", proc() =
      discard eponymCompiledRepr_vecThenNat(3, @[1], -1))

  # Result position: a callback-produced noncanonical Bool in the
  # returned Vec rejects.
  let badBool: proc(x: int): int {.closure.} =
    proc(x: int): int = 2
  expectRejected("result element scalar", "runtime Bool integer payload",
    proc() = discard eponymCompiledRepr_boolVecFrom(badBool))

  echo "test_boundary_validation_precedence: shape phase before scalar phase"
