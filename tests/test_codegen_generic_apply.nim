## Issue #581: call-site specialization passes typed callbacks through
## higher-order generic helpers in the representation backend.
import eponym_mac

eponymBlock:
  postulate(Int, Univ)
  runtimeType(Int, int)

  proc genericApply[A: Univ](f: Pi(x: A, A), x: A): A = f x
  proc applyTwice(x: Int): Int =
    genericApply[Int](lam(y: Int) => addInt(y, y), x)

when isMainModule:
  doAssert applyTwice(21) == 42
  echo "test_codegen_generic_apply: generic callback passed"
