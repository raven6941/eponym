## Dependent-record validation has one authority (#805 Gate 4): the
## checked entry of the definition the host called.
##
## Gate 4 measured dependent-record validation at ~2x the identical
## Sigma scan (5.6 vs 2.7 ns/element). The double scan was not the
## typed guard: `r.length` is a call to the record projection
## definition `SizedRec.length`, and the checked body called its
## checked entry, which re-validated the whole record (length check
## plus Nat element scan) after `recLen`'s own entry had already
## scanned it. Sigma `fst` inlines, so it paid once.
##
## Checked-body call sites now select the callee's private body
## entry, which discharges every boundary check: values inside
## checked code are canonical (boundary entries, postulate
## forwarders, and callback invocation adapters validate on entry;
## constructors produce canonical values). The checked entry
## remains the one authority for host callers, typed and direct.
import eponym_mac
import std/[macros, strutils]

type Sized = object
  length: int
  values: seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  record(SizedRec):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(SizedRec, Sized)

  proc recLen(r: SizedRec): Nat = r.length
  proc packLen(p: Sig(n: Nat, Vec[Nat, n])): Nat = fst p
  proc recLenTwice(r: SizedRec): Nat = add r.length r.length
  proc incNat(x: Nat): Nat = suc x
  proc inc3(x: Nat): Nat = incNat (incNat (incNat x))
  requireCompiled()

macro validatorCalls(x: typed, name: static string): untyped =
  newLit(getImpl(x).repr.count(name))

static:
  # One scan in the checked entry: length field, element loop, and
  # the Nat result check. The projection call inside selects the
  # private body entry (a `_body` symbol), not a second checked
  # entry with its own scan.
  doAssert validatorCalls(eponymCompiledRepr_recLen,
    "validateRuntimeNatPayload") == 3
  doAssert validatorCalls(eponymCompiledRepr_recLen,
    "repr Vec length mismatch") == 1
  doAssert validatorCalls(eponymCompiledRepr_recLen, "_body") >= 1
  doAssert validatorCalls(eponymCompiledRepr_packLen,
    "validateRuntimeNatPayload") == 3
  # Two projections, still one scan.
  doAssert validatorCalls(eponymCompiledRepr_recLenTwice,
    "validateRuntimeNatPayload") == 3
  # Helper chain: argument and result checks only; the three
  # internal calls discharge theirs.
  doAssert validatorCalls(eponymCompiledRepr_inc3,
    "validateRuntimeNatPayload") == 2
  # Typed wrappers delegate; they contain no scan of their own.
  doAssert validatorCalls(recLen, "validateRuntimeNatPayload") == 0

proc expectRejected(message, needle: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = needle in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert recLen(Sized(length: 2, values: @[10, 20])) == 2
  doAssert packLen((2, @[10, 20])) == 2
  doAssert recLenTwice(Sized(length: 3, values: @[1, 2, 3])) == 6
  doAssert inc3(41) == 44
  # Both boundaries still reject: wrong length and negative element
  # are caught by the one checked entry the host called.
  expectRejected("typed wrong length", "repr Vec length mismatch",
    proc() = discard recLen(Sized(length: 3, values: @[10, 20])))
  expectRejected("direct wrong length", "repr Vec length mismatch",
    proc() = discard eponymCompiledRepr_recLen(
      Sized(length: 3, values: @[10, 20])))
  expectRejected("typed negative element", "Nat",
    proc() = discard recLen(Sized(length: 2, values: @[10, -1])))
  expectRejected("direct negative element", "Nat",
    proc() = discard eponymCompiledRepr_recLen(
      Sized(length: 2, values: @[10, -1])))
  # Shape phase first: a negative length with an empty values seq
  # reports the length mismatch before the Nat domain check.
  expectRejected("typed negative length", "repr Vec length mismatch",
    proc() = discard recLen(Sized(length: -1, values: @[])))
  echo "test_record_validation_authority: one scan, both boundaries reject"
