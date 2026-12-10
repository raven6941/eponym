## Strict Vec[Option[...]] direct-codegen and boundary coverage.
import std/options
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)

  proc keepOptions(n: Nat, values: Vec[Option[Nat], n]):
      Vec[Option[Nat], n] =
    vecElim[Option[Nat],
      lam(i: Nat) => lam(xs: Vec[Option[Nat], i]) => Vec[Option[Nat], i]](
      vecnil[Option[Nat]](),
      lam(i: Nat) => lam(x: Option[Nat]) =>
        lam(tail: Vec[Option[Nat], i]) =>
          lam(ih: Vec[Option[Nat], i]) => cons[Option[Nat], i](x, ih),
      n, values)
  proc optionCount(n: Nat, values: Vec[Option[Nat], n]): Nat =
    vecElim[Option[Nat], lam(i: Nat) => lam(xs: Vec[Option[Nat], i]) => Nat](
      zero,
      lam(i: Nat) => lam(x: Option[Nat]) =>
        lam(tail: Vec[Option[Nat], i]) => lam(ih: Nat) => suc ih,
      n, values)
  requireCompiled()

doAssert keepOptions(0, @[]) == @[]
doAssert keepOptions(2, @[none(int), some(3)]) == @[none(int), some(3)]
doAssert optionCount(3, @[none(int), some(3), some(8)]) == 3
doAssert eponymCompiledRepr_keepOptions(2, @[none(int), some(7)]) ==
  @[none(int), some(7)]
doAssert eponymCompiledRepr_optionCount(2, @[none(int), some(7)]) == 2

var rejected = false
try:
  discard keepOptions(2, @[some(3)])
except ValueError:
  rejected = true
doAssert rejected, "typed Vec[Option[Nat]] boundary validates dynamic length"

rejected = false
try:
  discard eponymCompiledRepr_keepOptions(2, @[some(3)])
except ValueError:
  rejected = true
doAssert rejected, "direct Vec[Option[Nat]] boundary validates dynamic length"

rejected = false
try:
  discard keepOptions(1, @[some(-1)])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected, "typed Vec[Option[Nat]] boundary validates nested Nat"

rejected = false
try:
  discard eponymCompiledRepr_keepOptions(1, @[some(-1)])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected, "direct Vec[Option[Nat]] boundary validates nested Nat"

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeVector(Vec)

  proc keepOptionPoints(n: Nat,
      values: Vec[Option[Sig(Nat, Bool)], n]):
      Vec[Option[Sig(Nat, Bool)], n] =
    vecElim[Option[Sig(Nat, Bool)], lam(i: Nat) =>
      lam(xs: Vec[Option[Sig(Nat, Bool)], i]) =>
        Vec[Option[Sig(Nat, Bool)], i]](
      vecnil[Option[Sig(Nat, Bool)]](),
      lam(i: Nat) => lam(point: Option[Sig(Nat, Bool)]) =>
        lam(tail: Vec[Option[Sig(Nat, Bool)], i]) =>
          lam(ih: Vec[Option[Sig(Nat, Bool)], i]) =>
            cons[Option[Sig(Nat, Bool)], i](point, ih),
      n, values)
  requireCompiled()

doAssert keepOptionPoints(2, @[none((int, bool)), some((4, true))]) ==
  @[none((int, bool)), some((4, true))]
doAssert eponymCompiledRepr_keepOptionPoints(2,
  @[none((int, int)), some((4, 1))]) == @[none((int, int)), some((4, 1))]

rejected = false
try:
  discard eponymCompiledRepr_keepOptionPoints(1, @[some((4, 2))])
except ValueError as err:
  rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
doAssert rejected,
  "direct Vec[Option[Sigma]] boundary validates Bool-as-int payload"

rejected = false
try:
  discard keepOptionPoints(1, @[some((-1, true))])
except ValueError as err:
  rejected = err.msg.contains("runtime Nat cannot be negative")
doAssert rejected,
  "typed Vec[Option[Sigma]] boundary validates Nat payload"

echo "test_vec_option_composition: strict Vec Option composition passed"

## A Vec nested under Option still carries a boundary length obligation.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)

  proc keepOptionalVector(value: Option[Vec[Nat, 2]]):
      Option[Vec[Nat, 2]] = value
  proc keepNestedVectors(value: Vec[Vec[Nat, 2], 2]):
      Vec[Vec[Nat, 2], 2] = value
  proc keepInterleavedVectors(value: Vec[Option[Vec[Nat, 2]], 2]):
      Vec[Option[Vec[Nat, 2]], 2] = value
  requireCompiled()

doAssert keepOptionalVector(none(seq[int])) == none(seq[int])
doAssert keepOptionalVector(some(@[1, 2])) == some(@[1, 2])
doAssert eponymCompiledRepr_keepOptionalVector(none(seq[int])) ==
  none(seq[int])
doAssert eponymCompiledRepr_keepOptionalVector(some(@[1, 2])) ==
  some(@[1, 2])

var rejectedOptionalVector = false
try:
  discard keepOptionalVector(some(@[1]))
except ValueError as err:
  rejectedOptionalVector = err.msg.contains("repr Vec length mismatch")
doAssert rejectedOptionalVector,
  "typed Option[Vec] boundary validates the inner Vec length"

rejectedOptionalVector = false
try:
  discard eponymCompiledRepr_keepOptionalVector(some(@[1]))
except ValueError as err:
  rejectedOptionalVector = err.msg.contains("repr Vec length mismatch")
doAssert rejectedOptionalVector,
  "direct Option[Vec] boundary validates the inner Vec length"

let validNestedVectors = [@[1, 2], @[3, 4]]
doAssert keepNestedVectors(validNestedVectors) == validNestedVectors
doAssert eponymCompiledRepr_keepNestedVectors(validNestedVectors) ==
  validNestedVectors

let malformedNestedVectors = [@[1], @[3, 4]]
var rejectedNestedVectors = false
try:
  discard keepNestedVectors(malformedNestedVectors)
except ValueError as err:
  rejectedNestedVectors = err.msg.contains("repr Vec length mismatch")
doAssert rejectedNestedVectors,
  "typed nested Vec boundary validates each inner Vec length"

rejectedNestedVectors = false
try:
  discard eponymCompiledRepr_keepNestedVectors(malformedNestedVectors)
except ValueError as err:
  rejectedNestedVectors = err.msg.contains("repr Vec length mismatch")
doAssert rejectedNestedVectors,
  "direct nested Vec boundary validates each inner Vec length"

echo "test_vec_option_composition: nested Option Vec shapes passed"

## A new composition exercises recursive closure across both Option and Vec.
let validInterleavedVectors = [some(@[1, 2]), none(seq[int])]
doAssert keepInterleavedVectors(validInterleavedVectors) ==
  validInterleavedVectors
doAssert eponymCompiledRepr_keepInterleavedVectors(validInterleavedVectors) ==
  validInterleavedVectors

let malformedInterleavedVectors = [some(@[1]), none(seq[int])]
var rejectedInterleavedVectors = false
try:
  discard keepInterleavedVectors(malformedInterleavedVectors)
except ValueError as err:
  rejectedInterleavedVectors = err.msg.contains("repr Vec length mismatch")
doAssert rejectedInterleavedVectors,
  "typed Vec[Option[Vec]] boundary validates the nested Vec length"

rejectedInterleavedVectors = false
try:
  discard eponymCompiledRepr_keepInterleavedVectors(malformedInterleavedVectors)
except ValueError as err:
  rejectedInterleavedVectors = err.msg.contains("repr Vec length mismatch")
doAssert rejectedInterleavedVectors,
  "direct Vec[Option[Vec]] boundary validates the nested Vec length"

echo "test_vec_option_composition: interleaved Vec Option Vec shapes passed"
