import eponym_mac

proc unsafeHost(x: int): int = x

eponymBlock:
  postulate(Int, Univ)
  postulate(unsafe, Pi(x: Int, Int))
  runtimeType(Int, int)
  bindPostulate(unsafe, unsafeHost, Int, Int)
  proc identity (x : Int) : Int = unsafe x
