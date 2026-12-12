## Dependent record fields at runtime boundaries (#865): a mapped
## record whose field representation depends on an earlier field
## (`values: Vec[Nat, length]` after `length: Nat`) crosses typed and
## direct wrappers as its declared host object/tuple, and the shared
## boundary plan validates fields in declared order — dependent Vec
## lengths against the earlier fields they mention, mirroring
## dependent Sigma admission (Nat arithmetic over a bare Nat field or
## fst/snd projections of a Sigma field). This composes through
## containers (Option/Vec elements), callbacks taking or returning
## the record, record construction/projection in checked code, and
## Bool-as-int field adaptation. A `runtimeRecordTrusted` mapping is
## admitted the same way: the plan discharges the field obligations
## it can check, the trust opt-in covers the rest.
import std/options
import std/strutils
import eponym_mac

type Sized = object
  length: int
  values: seq[int]

type Flagged = object
  enabled: int  # Bool field: host carrier is int (Bool-as-int)
  length: int
  values: seq[int]

type TrustedSized = object
  prefixLength: int
  suffixLength: int
  values: seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  record(SizedRec):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(SizedRec, Sized)
  record(FlaggedRec):
    field(enabled, Bool)
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(FlaggedRec, Flagged)
  record(TrustedRec):
    field(prefixLength, Nat)
    field(suffixLength, Nat)
    field(values, Vec[Nat, add(prefixLength, suffixLength)])
  runtimeType(TrustedRec, TrustedSized)
  runtimeRecordTrusted(TrustedRec)

  proc recLen(r: SizedRec): Nat = r.length
  proc idRec(r: SizedRec): SizedRec = r
  proc sumRec(r: SizedRec): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih,
      r.length, r.values)
  proc makeRec(n: Nat, xs: Vec[Nat, n]): SizedRec = mkSizedRec(n, xs)
  proc optRecLen(r: Option[SizedRec]): Nat =
    optionElim[SizedRec, lam(x: Option SizedRec) => Nat](
      zero, lam(q: SizedRec) => q.length, r)
  proc vecRecLen(m: Nat, rs: Vec[SizedRec, m]): Nat =
    vecElim[SizedRec, lam(i: Nat) => lam(ys: Vec[SizedRec, i]) => Nat](
      zero,
      lam(i: Nat) => lam(y: SizedRec) => lam(tail: Vec[SizedRec, i]) =>
        lam(ih: Nat) => add y.length ih,
      m, rs)
  proc applyRec(f: Pi(r: SizedRec, Nat), r: SizedRec): Nat = f r
  proc callMaker(f: Pi(n: Nat, SizedRec), n: Nat): Nat = (f n).length
  proc flaggedLen(r: FlaggedRec): Nat =
    boolElim[lam(b: Bool) => Nat](r.length, zero, r.enabled)
  proc trustedLen(r: TrustedRec): Nat = add r.prefixLength r.suffixLength
  record(TupRec):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(TupRec, tuple[length: int, values: seq[int]])
  proc tupLen(r: TupRec): Nat = r.length
  proc idTup(r: TupRec): TupRec = r
  requireCompiled()

doAssert recLen(Sized(length: 2, values: @[10, 20])) == 2
doAssert eponymCompiledRepr_recLen(Sized(length: 2, values: @[10, 20])) == 2
doAssert idRec(Sized(length: 1, values: @[7])) ==
  Sized(length: 1, values: @[7])
doAssert sumRec(Sized(length: 3, values: @[10, 20, 30])) == 60
doAssert makeRec(2, @[10, 20]) == Sized(length: 2, values: @[10, 20])
doAssert optRecLen(some(Sized(length: 3, values: @[1, 2, 3]))) == 3
doAssert optRecLen(none(Sized)) == 0
doAssert vecRecLen(2, @[Sized(length: 1, values: @[7]),
                        Sized(length: 2, values: @[8, 9])]) == 3
doAssert applyRec(proc(r: Sized): int = r.length + r.values.len,
                  Sized(length: 2, values: @[5, 6])) == 4
doAssert callMaker(proc(n: int): Sized =
                     Sized(length: n, values: newSeq[int](n)), 3) == 3
doAssert flaggedLen(Flagged(enabled: 1, length: 2,
                            values: @[10, 20])) == 2
doAssert flaggedLen(Flagged(enabled: 0, length: 2,
                            values: @[10, 20])) == 0
doAssert trustedLen(TrustedSized(prefixLength: 1, suffixLength: 2,
                                 values: @[10, 20, 30])) == 3
doAssert tupLen((length: 2, values: @[10, 20])) == 2
doAssert idTup((length: 1, values: @[7])) == (length: 1, values: @[7])

for attempt in 0 .. 11:
  var rejected = false
  try:
    case attempt
    of 0: discard recLen(Sized(length: 3, values: @[10, 20]))
    of 1: discard eponymCompiledRepr_recLen(Sized(length: 3,
                                                  values: @[10, 20]))
    of 2: discard recLen(Sized(length: -1, values: @[]))
    of 3: discard idRec(Sized(length: 2, values: @[10]))
    of 4: discard optRecLen(some(Sized(length: 1, values: @[1, 2])))
    of 5: discard vecRecLen(2, @[Sized(length: 1, values: @[7]),
                                 Sized(length: 3, values: @[8, 9])])
    of 6:
      discard applyRec(proc(r: Sized): int = r.length,
                       Sized(length: 3, values: @[10, 20]))
    of 7:
      discard callMaker(proc(n: int): Sized =
                          Sized(length: n, values: @[1]), 3)
    of 8: discard flaggedLen(Flagged(enabled: 2, length: 2,
                                     values: @[10, 20]))
    of 9: discard trustedLen(TrustedSized(prefixLength: 1,
                                          suffixLength: 2,
                                          values: @[10, 20]))
    of 10: discard sumRec(Sized(length: 2, values: @[10, -20]))
    of 11: discard trustedLen(TrustedSized(prefixLength: -1,
                                           suffixLength: 2,
                                           values: @[10]))
    else: discard tupLen((length: 3, values: @[10, 20]))
  except ValueError as error:
    rejected = ("repr Vec length mismatch" in error.msg) or
      ("must be 0 or 1" in error.msg) or ("nonnegative" in error.msg) or
      ("must be >= 0" in error.msg) or
      ("cannot be negative" in error.msg) or
      ("outside Nim int range" in error.msg)
    if not rejected: echo "attempt ", attempt, " msg: ", error.msg
  doAssert rejected, "attempt " & $attempt

echo "test_dependent_record_fields: dependent record boundary checks passed"
