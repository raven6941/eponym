## The checked definition is valid, but its declared float boundary cannot
## adapt the compiled Int argument. The diagnostic should identify the source
## binder responsible for the rejected adapter.
import eponym_mac

eponymBlock:
  postulate(Int, Univ)
  runtimeType(Int, float)
  proc identityInt(x: Int): Int = x
  requireCompiled()
