## Issue #581: a higher-order generic helper gets one reusable Nim generic
## implementation and passes typed callbacks directly.
import eponym_mac

eponymBlock:
  postulate(Int, Univ)
  runtimeType(Int, int)

  proc genericApply[A: Univ](f: Pi(x: A, A), x: A): A = f x
  proc applyTwice(x: Int): Int =
    genericApply[Int](lam(y: Int) => addInt(y, y), x)
  requireCompiled()

when isMainModule:
  doAssert declared(eponymCompiledRepr_genericApply)
  doAssert eponymCompiledRepr_genericApply[int](
    proc (y: int): int = y + 1, 41) == 42
  doAssert genericApply[int](proc (y: int): int = y + 1, 41) == 42
  doAssert applyTwice(21) == 42
  echo "test_codegen_generic_apply: generic callback passed"
