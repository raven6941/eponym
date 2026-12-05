## Issue #603: runtime definitions whose value is a function.
import eponym_mac

eponymBlock:
  import "../lib/list.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeList(List)
  requireCompiled()

  proc stepFn(xs: List[Int]): Pi(acc: List Int, List Int) = listElim Int (lam(u: List Int) => Pi(a: List Int, List Int)) (lam(a: List Int) => a) (lam(x: Int) => lam(tl: List Int) => lam(ih: Pi(a: List Int, List Int)) => lam(a: List Int) => ih (cons Int x a)) xs

when isMainModule:
  let step = stepFn(@[1, 2, 3])
  doAssert step(@[]) == @[3, 2, 1]
  doAssert step(@[4]) == @[3, 2, 1, 4]
  echo "test_codegen_pi_result: function-valued definition passed"
