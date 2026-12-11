## Dependent Sigma at runtime boundaries (#805): `Sig(n: Nat, Vec[T, n])`
## crosses typed and direct wrappers as the host tuple `(int, seq[T])`,
## and the boundary plan validates the second component's Vec length
## against the first component's value. The first component may also
## be a Sigma whose Nat leaves the length index projects
## (`Sig(q: Sig(Nat, Bool), Vec[T, fst q])`). This composes through
## containers (Vec/Option elements), nested dependent Sigma, callbacks
## stored in or taking the pair, and Bool-as-int element adaptation.
import std/options
import std/strutils
import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc packLen(p: Sig(n: Nat, Vec[Nat, n])): Nat = fst p
  proc sumPack(p: Sig(n: Nat, Vec[Nat, n])): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      fst p, snd p)
  proc idPack(p: Sig(n: Nat, Vec[Nat, n])): Sig(n: Nat, Vec[Nat, n]) = p
  proc sumIndices(m: Nat,
                  values: Vec[Sig(index: Nat, Vec[Nat, index]), m]): Nat =
    vecElim[Sig(index: Nat, Vec[Nat, index])](
      lam(i: Nat) => lam(xs: Vec[Sig(index: Nat, Vec[Nat, index]), i]) => Nat,
      zero,
      lam(i: Nat) => lam(value: Sig(index: Nat, Vec[Nat, index])) =>
        lam(tail: Vec[Sig(index: Nat, Vec[Nat, index]), i]) =>
          lam(ih: Nat) => add(fst value, ih),
      m, values)
  proc optPackLen(p: Option[Sig(n: Nat, Vec[Nat, n])]): Nat =
    optionElim[Sig(n: Nat, Vec[Nat, n]),
               lam(x: Option (Sig(n: Nat, Vec[Nat, n]))) => Nat](
      zero, lam(q: Sig(n: Nat, Vec[Nat, n])) => fst q, p)
  proc nestedLen(p: Sig(n: Nat, Sig(m: Nat, Vec[Nat, add(n, m)]))): Nat =
    fst p
  proc sumPackCallback(p: Sig(n: Nat, Pi(x: Nat, Vec[Nat, n])),
                       x: Nat): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      fst p, snd(p) x)
  proc applyToPack(f: Pi(p: Sig(n: Nat, Vec[Nat, n]), Nat),
                   p: Sig(n: Nat, Vec[Nat, n])): Nat =
    f p
  # Pair construction against a dependent Sigma expected type (#805):
  # the first component checks against the Sigma domain and the second
  # against the codomain instantiated with it. Result position goes
  # through the quantity-first retry in checking mode; argument and
  # annotated-let positions reach checking mode directly.
  proc makePack(n: Nat, xs: Vec[Nat, n]): Sig(k: Nat, Vec[Nat, k]) = (n, xs)
  proc makeNested(n: Nat, m: Nat, ys: Vec[Nat, add(n, m)]):
      Sig(k: Nat, Sig(j: Nat, Vec[Nat, add(k, j)])) =
    (n, (m, ys))
  proc useArg(n: Nat, xs: Vec[Nat, n]): Nat = packLen((n, xs))
  proc useLetAnn(n: Nat, xs: Vec[Nat, n]): Nat =
    let p: Sig(k: Nat, Vec[Nat, k]) = (n, xs)
    fst p
  proc dupNat(n: Nat): Sig(a: Nat, Nat) = (n, n)
  # Literal first component with a literal-length cons chain (#805):
  # the Sigma descriptor is `(int, seq[int])` even though the length
  # is literal, so the chain builds a seq at the construction site
  # instead of the array a first-order Vec[Nat, 2] would cross as.
  # The same selection composes through Option and nested Sigma,
  # while a non-dependent literal-length component keeps its array.
  proc makeLit(): Sig(k: Nat, Vec[Nat, k]) =
    (2, cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())))
  proc makeLitZero(): Sig(k: Nat, Vec[Nat, k]) = (0, vecnil[Nat]())
  proc makeLitOpt(): Sig(k: Nat, Option[Vec[Nat, k]]) =
    (2, some[Vec[Nat, 2]](
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]()))))
  proc makeLitNested(n: Nat): Sig(k: Nat, Sig(j: Nat, Vec[Nat, j])) =
    (n, (2, cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]()))))
  proc makeLitFixed(): Sig(k: Nat, Vec[Nat, 2]) =
    (7, cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())))
  proc makeLitFixedZero(): Sig(k: Nat, Vec[Nat, 0]) = (7, vecnil[Nat]())
  requireCompiled()

doAssert makePack(2, @[10, 20]) == (2, @[10, 20])
doAssert eponymCompiledRepr_makePack(2, @[10, 20]) == (2, @[10, 20])
doAssert makePack(0, @[]) == (0, @[])
doAssert makeNested(2, 1, @[1, 2, 3]) == (2, (1, @[1, 2, 3]))
doAssert eponymCompiledRepr_makeNested(2, 1, @[1, 2, 3]) == (2, (1, @[1, 2, 3]))
doAssert useArg(2, @[10, 20]) == 2
doAssert useLetAnn(2, @[10, 20]) == 2
doAssert dupNat(3) == (3, 3)
doAssert makeLit() == (2, @[10, 20])
doAssert eponymCompiledRepr_makeLit() == (2, @[10, 20])
doAssert makeLitZero() == (0, @[])
doAssert eponymCompiledRepr_makeLitZero() == (0, @[])
doAssert makeLitOpt() == (2, some(@[10, 20]))
doAssert eponymCompiledRepr_makeLitOpt() == (2, some(@[10, 20]))
doAssert makeLitNested(5) == (5, (2, @[10, 20]))
doAssert eponymCompiledRepr_makeLitNested(5) == (5, (2, @[10, 20]))
doAssert makeLitFixed() == (7, [10, 20])
doAssert eponymCompiledRepr_makeLitFixed() == (7, [10, 20])
doAssert makeLitFixedZero() == (7, default(array[0, int]))
doAssert eponymCompiledRepr_makeLitFixedZero() ==
  (7, default(array[0, int]))

doAssert packLen((2, @[10, 20])) == 2
doAssert eponymCompiledRepr_packLen((0, @[])) == 0
doAssert sumPack((3, @[1, 2, 3])) == 6
doAssert eponymCompiledRepr_sumPack((3, @[1, 2, 3])) == 6
doAssert idPack((2, @[1, 2])) == (2, @[1, 2])
doAssert eponymCompiledRepr_idPack((2, @[1, 2])) == (2, @[1, 2])
doAssert sumIndices(2, @[(2, @[1, 2]), (1, @[3])]) == 3
doAssert eponymCompiledRepr_sumIndices(2, @[(2, @[1, 2]), (1, @[3])]) == 3
doAssert optPackLen(some((2, @[1, 2]))) == 2
doAssert optPackLen(none((int, seq[int]))) == 0
doAssert nestedLen((2, (1, @[1, 2, 3]))) == 2

let replicate: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x, x + 1, x + 2]
let wrongLength: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x]
doAssert sumPackCallback((3, replicate), 10) == 33
doAssert eponymCompiledRepr_sumPackCallback((3, replicate), 10) == 33

let packFirst: proc(p: (int, seq[int])): int {.closure.} =
  proc(p: (int, seq[int])): int = p[0]
doAssert applyToPack(packFirst, (2, @[1, 2])) == 2
doAssert eponymCompiledRepr_applyToPack(packFirst, (2, @[1, 2])) == 2

# Mismatched lengths are rejected at typed and direct boundaries, in
# every composition position.
for attempt in 0 .. 9:
  var rejected = false
  try:
    case attempt
    of 0: discard packLen((3, @[1, 2]))
    of 1: discard eponymCompiledRepr_packLen((3, @[1, 2]))
    of 2: discard sumPack((1, @[1, 2]))
    of 3: discard idPack((3, @[1, 2]))
    of 4: discard sumIndices(2, @[(2, @[1, 2]), (3, @[3])])
    of 5: discard eponymCompiledRepr_sumIndices(1, @[(2, @[1])])
    of 6: discard optPackLen(some((3, @[1, 2])))
    of 7: discard eponymCompiledRepr_optPackLen(some((3, @[1, 2])))
    of 8: discard nestedLen((2, (1, @[1, 2])))
    else: discard eponymCompiledRepr_nestedLen((2, (2, @[1, 2, 3])))
  except ValueError as error:
    rejected = "repr Vec length mismatch" in error.msg
  doAssert rejected, "attempt " & $attempt

# A callback stored in the pair validates its result length against the
# first component on every call.
var callbackRejected = false
try:
  discard sumPackCallback((3, wrongLength), 10)
except ValueError as error:
  callbackRejected = "repr Vec length mismatch: expected 3, got 1" in error.msg
doAssert callbackRejected

# Eliminator branch results inherit the Sigma component descriptor
# (#805): a literal-length cons chain in a branch builds the seq the
# dependent Sigma denotes, not the array its literal length would
# select in a first-order position. This holds for the canonical
# eliminators, composes through Option and nested Sigma, and a
# non-dependent literal-length component keeps its array.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc makeElimVec(n: Nat, xs: Vec[Nat, n]): Sig(k: Nat, Vec[Nat, k]) =
    (2, vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Vec[Nat, 2]](
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Vec[Nat, 2]) =>
          cons[Nat, 1](y, cons[Nat, 0](y, vecnil[Nat]())),
      n, xs))
  proc makeElimOption(o: Option[Nat]): Sig(k: Nat, Vec[Nat, k]) =
    (2, optionElim[Nat, lam(x: Option[Nat]) => Vec[Nat, 2]](
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      lam(v: Nat) => cons[Nat, 1](v, cons[Nat, 0](v, vecnil[Nat]())),
      o))
  proc makeElimNat(n: Nat): Sig(k: Nat, Vec[Nat, k]) =
    (2, natElim(lam(i: Nat) => Vec[Nat, 2],
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      lam(p: Nat) => lam(ih: Vec[Nat, 2]) =>
        cons[Nat, 1](p, cons[Nat, 0](p, vecnil[Nat]())),
      n))
  proc makeElimBool(b: Bool): Sig(k: Nat, Vec[Nat, k]) =
    (2, boolElim(lam(x: Bool) => Vec[Nat, 2],
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      cons[Nat, 1](30, cons[Nat, 0](40, vecnil[Nat]())),
      b))
  proc makeElimNestedOpt(b: Bool): Sig(k: Nat, Option[Vec[Nat, k]]) =
    (2, boolElim(lam(x: Bool) => Option[Vec[Nat, 2]],
      some[Vec[Nat, 2]](
        cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]()))),
      none[Vec[Nat, 2]](),
      b))
  proc makeElimNestedSigma(n: Nat, xs: Vec[Nat, n]):
      Sig(k: Nat, Sig(j: Nat, Vec[Nat, j])) =
    (n, (2, vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Vec[Nat, 2]](
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Vec[Nat, 2]) =>
          cons[Nat, 1](y, cons[Nat, 0](y, vecnil[Nat]())),
      n, xs)))
  proc makeElimFixed(b: Bool): Sig(k: Nat, Vec[Nat, 2]) =
    (7, boolElim(lam(x: Bool) => Vec[Nat, 2],
      cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())),
      cons[Nat, 1](30, cons[Nat, 0](40, vecnil[Nat]())),
      b))
  requireCompiled()

doAssert makeElimVec(2, @[1, 2]) == (2, @[1, 1])
doAssert eponymCompiledRepr_makeElimVec(2, @[1, 2]) == (2, @[1, 1])
doAssert makeElimVec(0, @[]) == (2, @[10, 20])
doAssert makeElimOption(some(3)) == (2, @[3, 3])
doAssert eponymCompiledRepr_makeElimOption(some(3)) == (2, @[3, 3])
doAssert makeElimOption(none(int)) == (2, @[10, 20])
doAssert makeElimNat(5) == (2, @[4, 4])
doAssert eponymCompiledRepr_makeElimNat(5) == (2, @[4, 4])
doAssert makeElimNat(0) == (2, @[10, 20])
doAssert makeElimBool(true) == (2, @[10, 20])
doAssert makeElimBool(false) == (2, @[30, 40])
doAssert eponymCompiledRepr_makeElimBool(1) == (2, @[10, 20])
doAssert eponymCompiledRepr_makeElimBool(0) == (2, @[30, 40])
doAssert makeElimNestedOpt(true) == (2, some(@[10, 20]))
doAssert eponymCompiledRepr_makeElimNestedOpt(1) == (2, some(@[10, 20]))
doAssert makeElimNestedOpt(false) == (2, none(seq[int]))
doAssert makeElimNestedSigma(2, @[1, 2]) == (2, (2, @[1, 1]))
doAssert eponymCompiledRepr_makeElimNestedSigma(2, @[1, 2]) ==
  (2, (2, @[1, 1]))
doAssert makeElimFixed(true) == (7, [10, 20])
doAssert eponymCompiledRepr_makeElimFixed(0) == (7, [30, 40])

# Bool elements under runtimeType(Bool, int): typed wrappers expose
# seq[bool] inside the pair, the direct boundary takes seq[int] and
# rejects noncanonical elements and mismatched lengths.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)

  proc boolPackLen(p: Sig(n: Nat, Vec[Bool, n])): Nat = fst p
  proc boolIdPack(p: Sig(n: Nat, Vec[Bool, n])): Sig(n: Nat, Vec[Bool, n]) = p
  requireCompiled()

doAssert boolPackLen((2, @[true, false])) == 2
doAssert boolIdPack((2, @[true, false])) == (2, @[true, false])
doAssert eponymCompiledRepr_boolIdPack((2, @[1, 0])) == (2, @[1, 0])

var boolRejected = false
try:
  discard boolPackLen((3, @[true, false]))
except ValueError as error:
  boolRejected = "repr Vec length mismatch" in error.msg
doAssert boolRejected

boolRejected = false
try:
  discard eponymCompiledRepr_boolPackLen((2, @[1, 2]))
except ValueError as error:
  boolRejected = "must be 0 or 1" in error.msg
doAssert boolRejected

# Sigma first component (#805): the Vec length index projects a Nat
# leaf from the first component (`Sig(q: Sig(Nat, Bool), Vec[T, fst q])`
# crosses as `((int, bool), seq[T])`), under Nat arithmetic over
# projection chains. The boundary validates the first component
# itself recursively (canonical Bool-as-int leaves, nonnegative Nat
# leaves, a nested dependent Sigma's own length) and the second
# component's length against the projected leaf, at typed and direct
# entries, composing through Option, nested Sigma, callbacks stored
# in the pair, and pair construction.
eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)

  proc pairLen(p: Sig(q: Sig(Nat, Bool), Vec[Nat, fst q])): Nat =
    fst (fst p)
  proc pairId(p: Sig(q: Sig(Nat, Bool), Vec[Nat, fst q])):
      Sig(q: Sig(Nat, Bool), Vec[Nat, fst q]) = p
  proc nestedProjLen(
      p: Sig(q: Sig(Nat, Sig(Bool, Nat)),
             Vec[Nat, add(fst q, snd (snd q))])): Nat =
    fst (fst p)
  proc depFirstLen(p: Sig(q: Sig(n: Nat, Vec[Nat, n]),
                          Vec[Nat, fst q])): Nat =
    fst (fst p)
  proc outerInnerLen(
      p: Sig(q: Sig(Nat, Bool),
             Sig(r: Sig(Nat, Bool), Vec[Nat, add(fst q, fst r)]))): Nat =
    fst (fst p)
  proc optPairLen(p: Option[Sig(q: Sig(Nat, Bool), Vec[Nat, fst q])]): Nat =
    optionElim[Sig(q: Sig(Nat, Bool), Vec[Nat, fst q]),
               lam(x: Option (Sig(q: Sig(Nat, Bool), Vec[Nat, fst q]))) =>
                 Nat](
      zero, lam(q: Sig(q: Sig(Nat, Bool), Vec[Nat, fst q])) => fst (fst q), p)
  proc makePairPack(n: Nat, b: Bool, xs: Vec[Nat, n]):
      Sig(q: Sig(Nat, Bool), Vec[Nat, fst q]) =
    ((n, b), xs)
  proc makePairLit(): Sig(q: Sig(Nat, Bool), Vec[Nat, fst q]) =
    ((2, true), cons[Nat, 1](10, cons[Nat, 0](20, vecnil[Nat]())))
  proc pairCallbackLen(
      p: Sig(q: Sig(Nat, Bool), Pi(x: Nat, Vec[Nat, fst q])),
      x: Nat): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      fst (fst p), snd(p) x)
  requireCompiled()

doAssert pairLen(((2, true), @[10, 20])) == 2
doAssert eponymCompiledRepr_pairLen(((2, 1), @[10, 20])) == 2
doAssert pairId(((2, false), @[10, 20])) == ((2, false), @[10, 20])
doAssert eponymCompiledRepr_pairId(((2, 0), @[10, 20])) ==
  ((2, 0), @[10, 20])
doAssert nestedProjLen(((2, (true, 1)), @[1, 2, 3])) == 2
doAssert eponymCompiledRepr_nestedProjLen(((2, (1, 1)), @[1, 2, 3])) == 2
doAssert depFirstLen(((2, @[7, 8]), @[10, 20])) == 2
doAssert eponymCompiledRepr_depFirstLen(((2, @[7, 8]), @[10, 20])) == 2
doAssert outerInnerLen(((2, true), ((1, false), @[1, 2, 3]))) == 2
doAssert eponymCompiledRepr_outerInnerLen(((2, 1), ((1, 0), @[1, 2, 3]))) == 2
doAssert optPairLen(some(((2, true), @[1, 2]))) == 2
doAssert eponymCompiledRepr_optPairLen(some(((2, 1), @[1, 2]))) == 2
doAssert makePairPack(2, true, @[10, 20]) == ((2, true), @[10, 20])
doAssert eponymCompiledRepr_makePairPack(2, 1, @[10, 20]) ==
  ((2, 1), @[10, 20])
doAssert makePairLit() == ((2, true), @[10, 20])
doAssert eponymCompiledRepr_makePairLit() == ((2, 1), @[10, 20])

let pairReplicate: proc(x: int): seq[int] {.closure.} =
  proc(x: int): seq[int] = @[x, x + 1]
doAssert pairCallbackLen(((2, true), pairReplicate), 10) == 21
doAssert eponymCompiledRepr_pairCallbackLen(((2, 1), pairReplicate), 10) == 21

for attempt in 0 .. 11:
  var rejected = false
  try:
    case attempt
    of 0: discard pairLen(((3, true), @[1, 2]))
    of 1: discard eponymCompiledRepr_pairLen(((3, 1), @[1, 2]))
    of 2: discard eponymCompiledRepr_pairLen(((-1, 1), @[]))
    of 3: discard eponymCompiledRepr_pairLen(((2, 2), @[1, 2]))
    of 4: discard nestedProjLen(((2, (true, 2)), @[1, 2, 3]))
    of 5: discard depFirstLen(((3, @[7, 8]), @[10, 20, 30]))
    of 6: discard depFirstLen(((2, @[7, 8]), @[10]))
    of 7: discard outerInnerLen(((2, true), ((2, false), @[1, 2, 3])))
    of 8: discard optPairLen(some(((3, true), @[1, 2])))
    of 9: discard pairId(((3, true), @[1, 2]))
    of 10:
      let wrong: proc(x: int): seq[int] {.closure.} =
        proc(x: int): seq[int] = @[x]
      discard pairCallbackLen(((2, true), wrong), 10)
    else: discard eponymCompiledRepr_nestedProjLen(((2, (2, 1)), @[1, 2, 3]))
  except ValueError as error:
    rejected = ("repr Vec length mismatch" in error.msg) or
      ("must be 0 or 1" in error.msg) or ("nonnegative" in error.msg) or
      ("must be >= 0" in error.msg)
    if not rejected: echo "attempt ", attempt, " msg: ", error.msg
  doAssert rejected, "attempt " & $attempt


echo "test_dependent_sigma_boundary: dependent Sigma boundary checks passed"
