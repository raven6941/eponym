import eponym_mac
import std/options

# Issue #866: `B` appears only in the body, not in the compiled
# signature, so no Nim call can instantiate it. The definition keeps
# call-site specialization for checked callers and fails closed by
# name as a standalone strict definition -- never silent boxing.
eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/option.ep"
  import "../../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)
  proc ghide[A: Univ, B: Univ](x: A): A =
    let y: Option[B] = none[B]()
    x
  requireCompiled()
