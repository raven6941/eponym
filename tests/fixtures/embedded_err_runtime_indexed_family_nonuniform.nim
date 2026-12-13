import eponym_mac
import eponym_embed

eponymBlock:
  import "runtime_indexed_family_nonuniform.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(SwapFam)
  requireCompiled()
