import eponym_mac

eponymBlock:
  postulate(Int, Univ)
  runtimeType(Int, int)
  compileTimeOnly(identityPoly)
  proc identityPoly[A: Univ](value: A): A = value
  proc useIdentity(value: Int): Int = identityPoly[Int](value)
  requireCompiled()
