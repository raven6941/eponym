## Focused strict-codegen coverage for scalar terms, calls, lets, and Sigma
## pairs. These runtime forms are also exercised individually by the Phase 2
## repr differential tests; this fixture checks the public requireCompiled
## contract over them together.
import eponym_mac

eponymBlock:
  postulate(Int, Univ)
  runtimeType(Int, int)

  proc addPair(left: Int, right: Int): Sig(left: Int, Int) =
    let total = addInt(left, right)
    (total, right)
  proc first(pair: Sig(left: Int, Int)): Int = fst pair
  proc second(pair: Sig(left: Int, Int)): Int = snd pair
  proc applyTwice(f: Int -> Int, value: Int): Int = f (f value)
  proc increment(value: Int): Int = addInt(value, 1)

  # Explicitly compile-time-only definitions remain legal in strict blocks.
  compileTimeOnly(unitValue)
  proc unitValue(): unitTy = unitv

  requireCompiled()

let pair = addPair(7, 5)
doAssert first(pair) == 12
doAssert second(pair) == 5
doAssert applyTwice(increment, 10) == 12
echo "test_codegen_strict_forms: strict scalar/Sigma/closure forms passed"
