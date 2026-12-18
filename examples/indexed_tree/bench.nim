## Representative measurements for the indexed-tree demo
## (issue #925): flattenMap runtime and allocation at increasing
## leaf counts. Build with `-d:release`; see README.md for the
## recorded numbers, compile time, and generated-code size.
import std/[monotimes, times]
import tree_lib

type Node = typeof(mkLeaf(0))

proc build(depth: int): tuple[node: Node, leaves: int] =
  if depth == 0:
    (mkLeaf(1), 1)
  else:
    let l = build(depth - 1)
    let r = build(depth - 1)
    (mkBranch(l.leaves, r.leaves, l.node, r.node), l.leaves + r.leaves)

for depth in [4, 8, 10, 12, 14]:
  let (tree, leaves) = build(depth)
  let reps = max(1, 200_000 div leaves)
  let memBefore = getOccupiedMem()
  let start = getMonoTime()
  var total = 0
  for _ in 1 .. reps:
    let flat = flattenMap[int, int](leaves, tree,
      proc(x: int): int = x + 1)
    total += flat.len
  let elapsed = (getMonoTime() - start).inNanoseconds
  let memAfter = getOccupiedMem()
  doAssert total == reps * leaves
  echo "leaves=", leaves, " reps=", reps,
    " ns/flatten=", elapsed div reps,
    " ns/leaf=", elapsed div (reps * leaves),
    " occupiedMemDelta=", memAfter - memBefore
