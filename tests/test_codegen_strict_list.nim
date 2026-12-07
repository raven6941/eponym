## Strict public-wrapper coverage for the direct List representation.
import eponym_mac

eponymBlock:
  import "../lib/list.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeList(List)

  proc doubleList(values: List[Int]): List[Int] = map Int Int (lam(item: Int) => addInt item item) values

  requireCompiled()

doAssert doubleList(@[]) == @[]
doAssert doubleList(@[2, -3, 5]) == @[4, -6, 10]
echo "test_codegen_strict_list: strict List wrapper passed"
