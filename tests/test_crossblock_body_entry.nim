## Cross-block body-entry threading (#805, Gate 1 row 6).
##
## An import-origin definition with a Bool-as-int data leaf has no
## typed wrapper in the compiling block to nest its discharged body
## helper in (#917), so the helper is a private module-level proc
## under a genSym symbol, threaded through the cross-block export
## registry. Checked bodies in the compiling block and in a later
## reusing block call it: Bool values inside checked code are
## canonical (entries, forwarders, and invocation adapters validate
## on entry), so the callee's canonicality re-check is redundant.
## The checked direct entry keeps every check for ordinary callers,
## and the body entry is unnameable from Nim source.
import eponym_mac
import std/[macros, strutils]

eponymBlock:
  requireCompiled()
  import "fixtures/crossblock_body_fixture.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  proc useA(n: Nat, xs: Vec[Bool, n]): Nat = countTrue(n, xs)
  proc flagA(b: Bool): Nat = classifyTwice(b)

eponymBlock:
  requireCompiled()
  import "fixtures/crossblock_body_fixture.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  proc useB(n: Nat, xs: Vec[Bool, n]): Nat = countTrue(n, xs)
  proc flagB(b: Bool): Nat = classify(b)

macro implCount(x: typed, name: static string): untyped =
  newLit(getImpl(x).repr.count(name))

static:
  # Both blocks' checked entries call the imported definitions' body
  # entries (genSym name contains `_body`), not the checked entries:
  # the only Bool validator left in each is its own argument check.
  doAssert implCount(eponymCompiledRepr_useA, "_body") >= 1
  doAssert implCount(eponymCompiledRepr_useB, "_body") >= 1
  doAssert implCount(eponymCompiledRepr_flagA, "_body") >= 1
  doAssert implCount(eponymCompiledRepr_flagB, "_body") >= 1
  doAssert implCount(eponymCompiledRepr_useA,
    "validateRuntimeBoolIntPayload") == 1
  doAssert implCount(eponymCompiledRepr_useB,
    "validateRuntimeBoolIntPayload") == 1
  # The imported checked entries keep their Bool checks for direct
  # callers, and the body entry cannot be named from Nim source.
  doAssert implCount(eponymCompiledRepr_countTrue,
    "validateRuntimeBoolIntPayload") == 1
  doAssert implCount(eponymCompiledRepr_classify,
    "validateRuntimeBoolIntPayload") == 1
  doAssert not compiles(eponymCompiledRepr_countTrue_body(1, @[1]))
  doAssert not compiles(eponymCompiledRepr_classify_body(1))

proc expectRejected(message, needle: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError as error:
    rejected = needle in error.msg
  doAssert rejected, message

when isMainModule:
  doAssert useA(3, @[true, false, true]) == 2
  doAssert useB(3, @[true, false, true]) == 2
  doAssert flagA(true) == 0
  doAssert flagB(false) == 1
  # Direct callers of the imported checked entries still get
  # canonicality rejection, element and scalar positions.
  expectRejected("direct element Bool", "Bool", proc() =
    discard eponymCompiledRepr_countTrue(2, @[1, 2]))
  expectRejected("direct scalar Bool", "Bool", proc() =
    discard eponymCompiledRepr_classify(2))
  # The typed path through the body entry still rejects what
  # conversion did not discharge: negative Nat, wrong Vec length.
  expectRejected("typed negative Nat", "Nat", proc() =
    discard useB(-1, @[]))
  expectRejected("typed wrong length", "repr Vec length mismatch", proc() =
    discard useB(3, @[true]))
  echo "test_crossblock_body_entry: cross-block body entry passed"
