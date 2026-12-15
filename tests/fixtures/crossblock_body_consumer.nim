## Cross-module body-entry threading (#805): this module's block
## reuses the producer module's compiled import-origin definition;
## generated checked bodies call its private body entry through the
## threaded genSym symbol, while ordinary code here can name only
## the checked entry (see the `_bad` companion).
import crossblock_body_producer
import eponym_mac

eponymBlock:
  requireCompiled()
  import "crossblock_body_fixture.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  proc useB(n: Nat, xs: Vec[Bool, n]): Nat = countTrue(n, xs)

doAssert useA(2, @[true, false]) == 1
doAssert useB(2, @[true, true]) == 2

var rejected = false
try:
  discard eponymCompiledRepr_countTrue(2, @[1, 2])
except ValueError:
  rejected = true
doAssert rejected, "the exported direct entry must validate Bool payloads"
