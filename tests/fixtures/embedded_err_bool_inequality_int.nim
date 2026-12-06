import eponym_mac

eponymBlock:
  import "../../lib/bool.ep"
  postulate(Int, Univ)
  proc compareInts(left: Int, right: Int): Bool = left != right
