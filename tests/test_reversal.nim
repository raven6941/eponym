## Issue #583: checked derivation of an efficient list reversal.
##
## The proof definitions are elaborated and checked at compile time.  The two
## computational definitions are also emitted as ordinary Nim and exercised
## through typed runtime wrappers below.
##
## Trust boundary (issue #583).
##
## Checked: `revAccCorrect`/`revAccNil` in `lib/reverse.ep` are
## kernel-checked Eq proofs with no new axioms — every step is `refl`,
## `cong`, `trans` (`calc2`), the `listElim` eliminator, or the
## already-proved `appendAssoc`/`appendNilR` from `lib/list.ep`; the
## `refl` conversions in the block below re-check the computational behaviour at
## compile time. Trusted: the elaborator/kernel implementation, the
## Phase 2 codegen that emits the Nim run here (what is timed is the
## generated code, not the proof term), Nim's `seq` semantics, and the
## benchmark harness itself — the scaling numbers are median-of-3 wall
## clock, evidence for the O(n^2)/O(n) separation, not a proof of it.
import std/[algorithm, monotimes, sequtils, strutils, times]
import eponym_mac

eponymBlock:
  import "../lib/reverse.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeList(List)

  proc evalReverseEmpty: Eq (List Nat) (reverse Nat (vecnil[Nat]())) (vecnil[Nat]()) =
    refl (List Nat) (vecnil[Nat]())
  proc evalReverseOne: Eq (List Nat) (reverse Nat (cons Nat zero (vecnil[Nat]()))) (cons Nat zero (vecnil[Nat]())) =
    refl (List Nat) (cons Nat zero (vecnil[Nat]()))
  proc evalReverseThree: Eq (List Nat) (reverse Nat (cons Nat zero (cons Nat (suc zero) (cons Nat (suc (suc zero)) (vecnil[Nat]()))))) (cons Nat (suc (suc zero)) (cons Nat (suc zero) (cons Nat zero (vecnil[Nat]())))) =
    refl (List Nat) (cons Nat (suc (suc zero)) (cons Nat (suc zero) (cons Nat zero (vecnil[Nat]()))))
  proc evalRevAccEmpty: Eq (List Nat) (revAcc Nat (vecnil[Nat]()) (vecnil[Nat]())) (vecnil[Nat]()) =
    refl (List Nat) (vecnil[Nat]())
  proc evalRevAccOne: Eq (List Nat) (revAcc Nat (cons Nat zero (vecnil[Nat]())) (vecnil[Nat]())) (cons Nat zero (vecnil[Nat]())) =
    refl (List Nat) (cons Nat zero (vecnil[Nat]()))
  proc evalRevAccThree: Eq (List Nat) (revAcc Nat (cons Nat zero (cons Nat (suc zero) (cons Nat (suc (suc zero)) (vecnil[Nat]())))) (vecnil[Nat]())) (cons Nat (suc (suc zero)) (cons Nat (suc zero) (cons Nat zero (vecnil[Nat]())))) =
    refl (List Nat) (cons Nat (suc (suc zero)) (cons Nat (suc zero) (cons Nat zero (vecnil[Nat]()))))

  compileTimeOnly(evalReverseEmpty)
  compileTimeOnly(evalReverseOne)
  compileTimeOnly(evalReverseThree)
  compileTimeOnly(evalRevAccEmpty)
  compileTimeOnly(evalRevAccOne)
  compileTimeOnly(evalRevAccThree)
  proc reverseNat(xs: List[Int]): List[Int] = reverse Int xs
  proc revAccNat(xs: List[Int]): List[Int] = revAcc Int xs (vecnil[Int]())
  # #602 Gap 3: the eliminator applied directly to the accumulator (the
  # over-application spelling), not only through the `revAcc` def.
  proc revAccDirect(xs: List[Int]): List[Int] = listElim Int (lam(u: List Int) => Pi(a: List Int, List Int)) (lam(a: List Int) => a) (lam(x: Int) => lam(tl: List Int) => lam(ih: Pi(a: List Int, List Int)) => lam(a: List Int) => ih (cons Int x a)) xs (vecnil[Int]())

proc median3(a, b, c: float): float =
  [a, b, c].sorted(cmp[float])[1]

proc timed(f: proc(xs: seq[int]): seq[int], xs: seq[int]): float =
  var samples: array[3, float]
  var checksum = 0
  for run in 0 .. 2:
    let started = getMonoTime()
    let got = f(xs)
    samples[run] = (getMonoTime() - started).inNanoseconds.float / 1e6
    checksum += got.len
  doAssert checksum == xs.len * 3
  median3(samples[0], samples[1], samples[2])

when isMainModule:
  let cases = [@[], @[0], @[0, 1, 2], @[4, 1, 7, 2, 9]]
  for xs in cases:
    let want = xs.reversed
    doAssert reverseNat(xs) == want
    doAssert revAccNat(xs) == want
    doAssert revAccDirect(xs) == want
  echo "test_reversal: checked proof conversions and runtime results passed"

  echo "size reverse_ms revAcc_ms reverse_share revAcc_share"
  var rows: seq[(int, float, float)]
  for n in [100, 200, 400, 800, 1600, 3200]:
    let xs = toSeq(0 ..< n)
    # Lambda-wrapped: an owning wrapper formal (`sink`, revAccNat
    # passes its buffer to a callee) is not convertible to a
    # borrowed proc type, nor the reverse (#581 Gate 4).
    let reverseMs = timed(proc(ys: seq[int]): seq[int] = reverseNat(ys), xs)
    let revAccMs = timed(proc(ys: seq[int]): seq[int] = revAccNat(ys), xs)
    rows.add((n, reverseMs, revAccMs))
    echo n, " ", reverseMs.formatFloat(ffDecimal, 3), " ",
      revAccMs.formatFloat(ffDecimal, 3), " ",
      (reverseMs / max(revAccMs, 0.000001)).formatFloat(ffDecimal, 2), "x 1x"
    if n == 1600:
      break

  let row200 = rows[1]
  let row1600 = rows[^1]
  let reverseRatio = row1600[1] / max(row200[1], 0.000001)
  let revAccRatio = row1600[2] / max(row200[2], 0.000001)
  let largestShare = row1600[1] / max(row1600[2], 0.000001)
  # The ratios deliberately have slack: they assert the algorithmic
  # separation, not a machine-specific absolute time.  Report shares/ratios.
  echo "scaling ratios: reverse 1600/200=", reverseRatio.formatFloat(ffDecimal, 2),
    "x; revAcc 1600/200=", revAccRatio.formatFloat(ffDecimal, 2),
    "x; largest reverse/revAcc=", largestShare.formatFloat(ffDecimal, 2), "x"
  doAssert largestShare > 2.0
  doAssert reverseRatio > revAccRatio * 1.35
  doAssert reverseRatio > 3.0
  echo "test_reversal: scaling separation passed"
