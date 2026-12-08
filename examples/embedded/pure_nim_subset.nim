## A small Nim-shaped pure expression with a checked simplification.
## `doubleNegation` uses embedded Nim `not` syntax; Eponym checks the body
## and the theorem that it is equivalent to the original Boolean value.

import eponym_mac

eponymBlock:
  import "../../lib/bool.ep"
  import "../../lib/eq.ep"
  runtimeType(Bool, bool)

  proc doubleNegation(flag: Bool): Bool = not (not flag)
  proc unchanged(flag: Bool): Bool = flag

  compileTimeOnly(doubleNegationCorrect)
  proc doubleNegationCorrect(flag: Bool): Eq[Bool, doubleNegation(flag), unchanged(flag)] = notNot(flag)

when isMainModule:
  doAssert doubleNegation(true)
  doAssert not doubleNegation(false)
  echo "pure Nim subset: checked double-negation simplification passed"
