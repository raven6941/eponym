## A direct repr wrapper bridges Eponym Bool's int encoding to Nim bool.
import eponym_mac

eponymBlock:
  import "../lib/bool.ep"
  runtimeType(Bool, int)
  proc boolEqual(left: Bool, right: Bool): Bool = left == right
  proc boolNotEqual(left: Bool, right: Bool): Bool = left != right

static:
  # Strict eponymBlock only accepts a typed wrapper when it calls the direct
  # repr proc; it cannot silently fall back through Value conversion.
  doAssert declared(eponymCompiledRepr_boolEqual)
  doAssert declared(eponymCompiledRepr_boolNotEqual)

when isMainModule:
  doAssert eponymCompiledRepr_boolEqual(1, 1) == 1
  doAssert eponymCompiledRepr_boolEqual(1, 0) == 0
  doAssert eponymCompiledRepr_boolEqual(0, 1) == 0
  doAssert eponymCompiledRepr_boolEqual(0, 0) == 1
  doAssert boolEqual(true, true)
  doAssert not boolEqual(true, false)
  doAssert not boolEqual(false, true)
  doAssert boolEqual(false, false)
  doAssert eponymCompiledRepr_boolNotEqual(1, 1) == 0
  doAssert eponymCompiledRepr_boolNotEqual(1, 0) == 1
  doAssert eponymCompiledRepr_boolNotEqual(0, 1) == 1
  doAssert eponymCompiledRepr_boolNotEqual(0, 0) == 0
  doAssert not boolNotEqual(true, true)
  doAssert boolNotEqual(true, false)
  doAssert boolNotEqual(false, true)
  doAssert not boolNotEqual(false, false)
  echo "test_runtime_bool_repr_boundary: bool/int direct boundary passed"
