import eponym_mac

eponymBlock:
  import "../../lib/bool.ep"
  postulate(Int, Univ)
  compileTimeOnly(intEqual)
  proc intEqual(left: Int, right: Int): Bool = left == right
