## Indexed-family closure (#867): Bool-indexed families.
##
## Before this slice `runtimeIndexedFamily` admitted only unindexed
## and `Nat -> Univ` families, so a `Bool -> Univ` family rejected at
## the declaration. The index now crosses as the canonical Bool
## carrier stored in the node's int index field (false = 0,
## true = 1): literal-index constructors may carry payloads
## (`flagOn (x : Nat) : Flag true`), a direct Bool argument may be
## the result and recursive-child index (`flagWrap`), and the
## eliminator folds over both. Pins cover construction, typed and
## direct wrong-index rejection, noncanonical Bool-as-int rejection
## at the direct constructor entry, callback/Sigma composition, and
## the Value codec round trip. Computed Bool indices (`not b`),
## parameterized families, and containers of indexed families remain
## outside the fragment.
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  proc passAnyV(b: Bool, v: Flag[b]): Flag[b] = v
  runtimeValue(passAnyV)

eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOff(): Flag[false] = flagOff
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkWrap(b: Bool, c: Flag[b]): Flag[b] = flagWrap(b, c)
  proc passOn(v: Flag[true]): Flag[true] = v
  proc passAny(b: Bool, v: Flag[b]): Flag[b] = v
  proc flagScore(b: Bool, v: Flag[b]): Nat =
    flagElim (lam(i: Bool) => lam(node: Flag[i]) => Nat) zero (lam(x: Nat) => suc(x)) (lam(k: Bool) => lam(child: Flag[k]) => lam(ih: Nat) => suc(ih)) b v
  proc applyFlag(f: Flag[true] -> Nat, v: Flag[true]): Nat = f(v)
  proc pairFlag(v: Flag[true]): Sig(Nat, Flag[true]) = (suc(zero), v)

doAssert runtimeIndexedFamilyIndex(mkOff()) == 0
doAssert runtimeIndexedFamilyIndex(mkOn(3)) == 1
doAssert runtimeIndexedFamilyIndex(passOn(mkOn(3))) == 1
doAssert runtimeIndexedFamilyIndex(passAny(false, mkOff())) == 0
doAssert flagScore(true, mkWrap(true, mkOn(3))) == 5
doAssert flagScore(false, mkWrap(false, mkOff())) == 1
doAssert applyFlag(
  proc(v: auto): int = runtimeIndexedFamilyIndex(v), mkOn(1)) == 1
doAssert pairFlag(mkOn(1))[0] == 1
doAssert runtimeIndexedFamilyIndex(pairFlag(mkOn(1))[1]) == 1

# Wrong index at the typed boundary rejects, literal and binder alike.
var rejected = false
try:
  discard passOn(mkOff())
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passAny(false, mkOn(1))
except ValueError:
  rejected = true
doAssert rejected

# Value codec: round trip preserves the index; a wrong-index value
# rejects through the same descriptor validator.
doAssert runtimeIndexedFamilyIndex(
  passAnyV(true, mkWrap(true, mkOn(2)))) == 1
rejected = false
try:
  discard passAnyV(false, mkOn(2))
except ValueError:
  rejected = true
doAssert rejected

# Bool-as-int mapping: the typed surface stays Nim bool, the direct
# entry takes the canonical int carrier.
eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOnI(x: Nat): Flag[true] = flagOn(x)
  proc mkWrapI(b: Bool, c: Flag[b]): Flag[b] = flagWrap(b, c)
  proc scoreI(b: Bool, v: Flag[b]): Nat =
    flagElim (lam(i: Bool) => lam(node: Flag[i]) => Nat) zero (lam(x: Nat) => suc(x)) (lam(k: Bool) => lam(child: Flag[k]) => lam(ih: Nat) => suc(ih)) b v

doAssert scoreI(true, mkWrapI(true, mkOnI(3))) == 5
# Noncanonical Bool-as-int at the direct constructor entry rejects.
rejected = false
try:
  discard eponymCompiledRepr_mkWrapI(2, mkOnI(1))
except ValueError:
  rejected = true
doAssert rejected
# Wrong index at the direct eliminator entry rejects.
rejected = false
try:
  discard eponymCompiledRepr_scoreI(0, mkOnI(1))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family Bool indices ok"
