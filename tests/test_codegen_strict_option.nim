## Strict public-wrapper coverage for the direct Option representation.
import std/options
import eponym_mac

eponymBlock:
  import "../lib/option.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeOption(Option)

  proc doubleOption(value: Option[Int]): Option[Int] = optionElim Int (lam(opt: Option Int) => Option Int) (none Int) (lam(item: Int) => some Int (addInt item item)) value

  requireCompiled()

doAssert doubleOption(none(int)) == none(int)
doAssert doubleOption(some(4)) == some(8)
doAssert doubleOption(some(-3)) == some(-6)
echo "test_codegen_strict_option: strict Option wrapper passed"
