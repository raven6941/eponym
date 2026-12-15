## Record-field host types derive from the field plan node (#805
## Gate 1 row 3).
##
## A mapped record's field host carrier is recorded once from the
## checked record plan (`recordFieldHostTypes` in codegen.nim):
## a Bool field under `runtimeType(Bool, int)` carries `int`, a
## dependent `Vec[Bool, length]` field carries `seq[int]`, and an
## indexed-family field carries the node layout the
## `<Family>RuntimeNode` alias names. Previously the Value codec
## re-spelled each field by walking its surface type, which spelled
## the typed-wrapper surface (`bool`, `seq[bool]`) instead of the
## declared host object/tuple field carrier and generated ill-typed
## conversions (`boolToValue` applied to the host `int` field).
## Admission and failure diagnostics read the same recorded carrier.
##
## This suite pins the host object/tuple wrapper signatures
## (unchanged), dependent-record validation at the typed and direct
## boundaries, and the Value codec round-trip with noncanonical
## Bool and wrong-length rejection.
import std/[macros, options, strutils]
import eponym_mac
import eponym_embed

macro signatureContains(x: typed, needle: static string): untyped =
  let impl = getImpl(x).repr
  let sig = impl[0 ..< impl.find(" =\n")].splitWhitespace().join(" ")
  newLit(needle in sig)

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

type Flagged = object
  enabled: int  # Bool field: host carrier is int (Bool-as-int)
  length: int
  values: seq[int]  # Vec[Bool, length]: host carrier is seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  record(FlaggedRec):
    field(enabled, Bool)
    field(length, Nat)
    field(values, Vec[Bool, length])
  runtimeType(FlaggedRec, Flagged)
  record(FlaggedTupRec):
    field(enabled, Bool)
    field(length, Nat)
    field(values, Vec[Bool, length])
  runtimeType(FlaggedTupRec,
    tuple[enabled: int, length: int, values: seq[int]])
  proc flaggedLen(r: FlaggedRec): Nat =
    boolElim[lam(b: Bool) => Nat](r.length, zero, r.enabled)
  proc idFlagged(r: FlaggedRec): FlaggedRec = r
  proc idFlaggedTup(r: FlaggedTupRec): FlaggedTupRec = r
  requireCompiled()

doAssert signatureContains(idFlagged, ": Flagged): Flagged")
doAssert signatureContains(idFlaggedTup,
  "tuple[enabled: int, length: int, values: seq[int]]")
doAssert flaggedLen(Flagged(enabled: 1, length: 2, values: @[1, 0])) == 2
doAssert flaggedLen(Flagged(enabled: 0, length: 2, values: @[1, 0])) == 0
doAssert idFlagged(Flagged(enabled: 1, length: 1, values: @[0])) ==
  Flagged(enabled: 1, length: 1, values: @[0])
doAssert idFlaggedTup((enabled: 1, length: 2, values: @[1, 1])) ==
  (enabled: 1, length: 2, values: @[1, 1])
expectReject("typed noncanonical Bool field",
  proc() = discard flaggedLen(Flagged(enabled: 2, length: 2,
                                      values: @[1, 0])))
expectReject("direct noncanonical Vec Bool element",
  proc() = discard eponymCompiledRepr_idFlagged(
    Flagged(enabled: 1, length: 2, values: @[1, 2])))
expectReject("typed dependent Vec length mismatch",
  proc() = discard idFlagged(Flagged(enabled: 1, length: 3,
                                     values: @[1, 0])))
expectReject("tuple dependent Vec length mismatch",
  proc() = discard idFlaggedTup((enabled: 1, length: 1,
                                 values: @[1, 0])))

# Indexed-family field: the host field spells the carrier through
# the `<Family>RuntimeNode` alias; the recorded plan carrier is the
# same node layout.
eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkOff(): Flag[false] = flagOff

type Holder = object
  flag: Option[FlagRuntimeNode]
  n: int

eponymBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Flag)
  record(HolderRec):
    field(flag, Option[Flag[true]])
    field(n, Nat)
  runtimeType(HolderRec, Holder)
  proc passHolder(h: HolderRec): HolderRec = h
  requireCompiled()

doAssert signatureContains(passHolder, ": Holder): Holder")
doAssert passHolder(Holder(flag: some(mkOn(1)), n: 3)).n == 3
expectReject("record field wrong index via carrier alias",
  proc() = discard passHolder(Holder(flag: some(mkOff()), n: 3)))

# Value codec: the record crosses as its declared host object, with
# Bool fields in their canonical int carrier. This block generated
# ill-typed code before the recorded field carriers.
eponymRuntimeBridgeTestBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  record(FlaggedRec):
    field(enabled, Bool)
    field(length, Nat)
    field(values, Vec[Bool, length])
  runtimeType(FlaggedRec, Flagged)
  proc passFlagged(r: FlaggedRec): FlaggedRec = r
  runtimeValue(passFlagged)

doAssert passFlagged(Flagged(enabled: 1, length: 2, values: @[1, 0])) ==
  Flagged(enabled: 1, length: 2, values: @[1, 0])
doAssert passFlagged(Flagged(enabled: 0, length: 0, values: @[])) ==
  Flagged(enabled: 0, length: 0, values: @[])
expectReject("codec noncanonical Bool field",
  proc() = discard passFlagged(Flagged(enabled: 2, length: 2,
                                       values: @[1, 0])))
expectReject("codec noncanonical Vec Bool element",
  proc() = discard passFlagged(Flagged(enabled: 1, length: 2,
                                       values: @[1, 2])))
expectReject("codec dependent Vec length mismatch",
  proc() = discard passFlagged(Flagged(enabled: 1, length: 3,
                                       values: @[1, 0])))

echo "test_record_field_host_types: plan-derived field carriers passed"
