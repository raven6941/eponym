import eponym_mac
import eponym_embed

eponymBlock:
  import "runtime_indexed_family_bad_arithmetic.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(BadArithmetic)
  requireCompiled()
