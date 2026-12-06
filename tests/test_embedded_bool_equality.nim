## Bool-only lowering for Nim's `==` inside eponymBlock.
import eponym_mac

eponymBlock:
  import "../lib/bool.ep"
  import "../lib/eq.ep"
  compileTimeOnly(boolEqual)
  proc boolEqual(left: Bool, right: Bool): Bool = left == right
  compileTimeOnly(equalTrueTrue)
  proc equalTrueTrue(): Eq[Bool, boolEqual(true, true), true] = byTac(refl)
  compileTimeOnly(equalTrueFalse)
  proc equalTrueFalse(): Eq[Bool, boolEqual(true, false), false] = byTac(refl)
  compileTimeOnly(equalFalseTrue)
  proc equalFalseTrue(): Eq[Bool, boolEqual(false, true), false] = byTac(refl)
  compileTimeOnly(equalFalseFalse)
  proc equalFalseFalse(): Eq[Bool, boolEqual(false, false), true] = byTac(refl)

when isMainModule:
  echo "test_embedded_bool_equality: checked Bool equality truth table passed"
