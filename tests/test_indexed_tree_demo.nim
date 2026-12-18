## Indexed-tree demonstration acceptance (issue #925).
##
## Ordinary Nim code consumes the checked library in
## `examples/indexed_tree/` across a module boundary: valid
## construction, recursive transformation, and vector consumption at
## several instantiations, plus the adversarial boundary cases --
## wrong leaf-count index, wrong branch counts, negative Nat
## payload, negative callback result, mutable-host payload -- and
## the guarantee that importing callers cannot name the unchecked
## direct entries. The deliberate implementation mistake (a flatten
## that drops the right subtree) is pinned as a compile-error
## fixture in `test_embedded_error_path`.
import std/options
import ../examples/indexed_tree/tree_lib

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

# Valid construction and transformation at a simple payload.
let plan = mkBranch(2, 3,
  mkBranch(1, 1, mkLeaf("fetch"), mkLeaf("parse")),
  mkBranch(1, 2, mkLeaf("check"),
    mkBranch(1, 1, mkLeaf("compile"), mkLeaf("link"))))
doAssert flattenMap[string, string](5, plan,
  proc(item: string): string = item) ==
  @["fetch", "parse", "check", "compile", "link"]

# The same generic definition at a structured payload.
let batches = mkBranch(1, 2, mkLeaf(some(@[10, 11])),
  mkBranch(1, 1, mkLeaf(none(seq[int])), mkLeaf(some(@[12]))))
doAssert flattenMap[Option[seq[int]], int](3, batches,
  proc(batch: Option[seq[int]]): int =
    if batch.isSome: batch.get.len else: 0) == @[2, 0, 1]
doAssert flattenCount[Option[seq[int]]](3, batches,
  proc(batch: Option[seq[int]]): int =
    if batch.isSome: batch.get.len else: 0) == @[2, 0, 1]

# Adversarial boundary cases: each malformed host interaction is
# rejected at the documented checked boundary, not silently
# accepted or miscompiled.
let t = mkBranch(1, 1, mkLeaf(10), mkLeaf(20))
expectReject("wrong leaf-count index", proc() =
  discard flattenMap[int, string](3, t, proc(x: int): string = $x))
expectReject("wrong branch counts", proc() =
  discard mkBranch(2, 1, mkLeaf(1), mkLeaf(2)))
expectReject("negative Nat payload", proc() = discard mkNatLeaf(-1))
expectReject("negative callback result", proc() =
  discard flattenCount[int](2, t, proc(x: int): int = -1))

# Mutable host payload: mutating the source seq after construction
# does not change the stored leaf.
var batch = @[1, 2]
let bt = mkLeaf(some(batch))
batch.add(3)
doAssert flattenCount[Option[seq[int]]](1, bt,
  proc(b: Option[seq[int]]): int = b.get.len) == @[2]

# Importing callers cannot name the unchecked direct entries; only
# the checked wrappers cross the module boundary.
doAssert not compiles(eponymCompiledRepr_flattenMap)
doAssert not compiles(eponymCompiledRepr_mkLeaf)
doAssert not compiles(eponymCompiledRepr_mkBranch)

echo "indexed-tree demo ok"
