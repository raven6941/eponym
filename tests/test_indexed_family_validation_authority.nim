## Indexed-family validation has one authority per crossing
## (#805 Gate 4).
##
## Gate 4 measured ~280 ns/node for `passAny` over a `Flag[true]`
## wrap chain, ~150x a hand-written recursive index check. The
## mechanism was not descriptor interpretation: the generated
## validators are already specialized per family. It was
## allocation plus duplication -- every node of every walk
## heap-allocated the descriptor tables as seq literals
## (`@[0, 1, -1]`, `@[0, 0, 1]`), and a typed call paid four walks
## (typed guard on argument and result, direct entry on argument
## and result), each calling uninlined generic accessors.
##
## Descriptor tables now emit as array literals (the shallow
## validator takes `openArray`), the node accessors and shallow
## validators are `{.inline.}`, and the typed wrapper selects the
## private body entry when its guard walk discharged every indexed
## obligation -- the guard is the same descriptor walk the direct
## entry runs, with the binder index the direct entry cannot see,
## so the direct walks were pure duplication. The checked direct
## entry remains the authority for direct callers.
##
## The remaining ~68 ns/node was descriptor dispatch in name only:
## profiling the generated C showed the dominant cost was ORC
## cycle marking. The generated validator bound each recursive
## child to a `let`, copying the ref; the copy's move/destroy pair
## ran `nimMarkCyclic`/`eqdestroy` per node per walk, and the
## shallow validator's child loop copied every slot the same way.
## The child and payload accessors now return by reference, the
## generated validators pass the child accessor straight to the
## recursive call (borrowing), the shallow loops index slots
## without binding copies, and the family identity is a
## compile-time FNV hash int instead of the long source-path key
## string memcmp-ed twice per node. Measured slope after:
## ~13 ns/node (docs/boundary-costs.md).
import eponym_mac
import eponym_embed
import std/[macros, strutils]

eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOff(): Flag[false] = flagOff
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkWrap(b: Bool, c: Flag[b]): Flag[b] = flagWrap(b, c)
  proc passOn(v: Flag[true]): Flag[true] = v
  proc passAny(b: Bool, v: Flag[b]): Flag[b] = v

macro implCount(x: typed, name: static string): untyped =
  newLit(getImpl(x).repr.count(name))

static:
  # The typed wrapper guards argument and result (two shallow
  # calls, one per guard proc) and selects the private body entry;
  # it does not also call the checked direct entry, whose walks
  # would duplicate the guard's.
  doAssert implCount(passAny,
    "validateRuntimeIndexedFamilyValueShallow") == 2
  doAssert implCount(passAny, "_body") >= 1
  doAssert implCount(passAny, "eponymCompiledRepr_passAny(") == 0
  # Descriptor tables are array literals, never seq allocations.
  doAssert implCount(passAny, "@[0, 1, -1]") == 0
  doAssert implCount(passAny, "[0, 1, -1]") == 2
  doAssert implCount(eponymCompiledRepr_passAny, "@[0, 1, -1]") == 0
  # The checked direct entry keeps its own argument and result
  # walks for direct callers.
  doAssert implCount(eponymCompiledRepr_passAny,
    "validateRuntimeIndexedFamilyValueShallow") == 2
  # No child `let` in either validator: binding the child ref
  # copies it and pays ORC cycle marking per node. The recursive
  # call borrows the by-reference child accessor result directly.
  doAssert implCount(passAny, "indexedFamilyBoundaryChild") == 0
  doAssert implCount(eponymCompiledRepr_passAny,
    "indexedFamilyDirectChild") == 0
  doAssert implCount(passAny, "runtimeIndexedFamilyChild(") == 2
  doAssert implCount(eponymCompiledRepr_passAny,
    "runtimeIndexedFamilyChild(") == 2

proc expectRejected(message: string, body: proc()) =
  var rejected = false
  try:
    body()
  except ValueError:
    rejected = true
  doAssert rejected, message

when isMainModule:
  var chain = mkOn(1)
  for i in 1 ..< 20:
    chain = mkWrap(true, chain)
  doAssert runtimeIndexedFamilyIndex(passAny(true, chain)) == 1
  doAssert runtimeIndexedFamilyIndex(passOn(chain)) == 1
  doAssert runtimeIndexedFamilyIndex(
    eponymCompiledRepr_passAny(chain)) == 1
  # Wrong index rejects at both boundaries, literal and binder,
  # shallow and deep in the chain.
  expectRejected("typed literal wrong index",
    proc() = discard passOn(mkOff()))
  expectRejected("typed binder wrong index",
    proc() = discard passAny(true, mkOff()))
  expectRejected("typed deep wrong index",
    proc() = discard mkWrap(true, mkOff()))
  expectRejected("direct wrong index",
    proc() = discard eponymCompiledRepr_passOn(mkOff()))
  # Payload scalar domains still validate through the guard.
  expectRejected("typed negative payload",
    proc() = discard mkOn(-1))
  echo "test_indexed_family_validation_authority: one walk per " &
    "crossing, both boundaries reject"
