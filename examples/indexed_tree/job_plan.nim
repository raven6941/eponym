## Ordinary Nim application consuming the indexed-tree library
## (issue #925): collect the ordered work items of a hierarchical
## job plan.
##
## The plan is a tree of phases; each leaf is one work item. The
## scheduler downstream allocates one slot per work item, so the
## flattened list's length must equal the plan's leaf count -- the
## classic integration mistake is a flatten that silently drops or
## duplicates a subtree, after which every slot assignment is off.
## Here that mistake is unrepresentable in the checked definition:
## `flattenMap`'s result type `Vec[B, n]` is indexed by the same
## leaf count as the input tree, and the boundary validates the
## produced sequence's length against it.

import std/options
import tree_lib

proc main() =
  # A job plan: three phases, five work items. The leaf count (5)
  # is part of the tree's type, computed by `mkBranch` from its
  # children's counts; there is no separate count to keep in sync.
  let plan = mkBranch(2, 3,
    mkBranch(1, 1, mkLeaf("fetch"), mkLeaf("parse")),
    mkBranch(1, 2, mkLeaf("check"),
      mkBranch(1, 1, mkLeaf("compile"), mkLeaf("link"))))
  let items = flattenMap[string, string](5, plan,
    proc(item: string): string = item)
  doAssert items == @["fetch", "parse", "check", "compile", "link"]
  echo "work items (", items.len, "): ", items

  # The same generic definition at a structured payload: each leaf
  # carries an optional batch of sub-job ids, flattened to batch
  # sizes. No per-instantiation code exists in the library.
  let batches = mkBranch(1, 2, mkLeaf(some(@[10, 11])),
    mkBranch(1, 1, mkLeaf(none(seq[int])), mkLeaf(some(@[12]))))
  let sizes = flattenMap[Option[seq[int]], int](3, batches,
    proc(batch: Option[seq[int]]): int =
      if batch.isSome: batch.get.len else: 0)
  doAssert sizes == @[2, 0, 1]
  echo "batch sizes: ", sizes

when isMainModule:
  main()
