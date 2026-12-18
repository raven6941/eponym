## Public surface of the indexed-tree library (issue #925).
##
## Re-exports the checked wrappers from `tree_impl` and nothing
## else: the unchecked direct entries (`eponymCompiledRepr_*`) stay
## inside the implementation module, so an importing caller cannot
## name a path that skips boundary validation.

import tree_impl
export tree_impl except eponymCompiledRepr_mkLeaf,
  eponymCompiledRepr_mkBranch, eponymCompiledRepr_flattenMap,
  eponymCompiledRepr_flattenCount, eponymCompiledRepr_mkNatLeaf
