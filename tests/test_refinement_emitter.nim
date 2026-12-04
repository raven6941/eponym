## Issue #584: generated refinement projections elaborate in an eponymBlock
## and execute through the strict typed wrapper path.

import std/algorithm
import eponym_mac

eponymBlock:
  import "../examples/refinement-reversal.generated.ep"
  import "../examples/refinement-trans.generated.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeList(List)

  proc emittedRevAcc(xs: List[Int]): List[Int] =
    rev_induction_nil_term Int xs
  proc emittedRoundtrip(xs: List[Int]): List[Int] =
    roundtrip_trans_term Int xs

when isMainModule:
  for xs in [@[], @[1], @[1, 2, 3], @[4, 1, 7, 2]]:
    doAssert emittedRevAcc(xs) == xs.reversed
    doAssert emittedRoundtrip(xs) == xs
  echo "test_refinement_emitter: generated reversal and trans projections passed"
