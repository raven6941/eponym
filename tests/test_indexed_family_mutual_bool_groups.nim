## Indexed-family closure (#867): mutual Bool-indexed groups.
##
## Before this slice `mutual data` admitted only Nat-indexed families
## and `runtimeIndexedFamilyGroup` rejected Bool members, so two
## Bool-indexed families referring to each other (or a mixed Nat/Bool
## pair) could not be declared or cross a boundary. Each member's
## index now crosses as its canonical int carrier (Bool false = 0,
## true = 1) through the shared group descriptor: construction,
## cross-family fields at direct/computed/literal Bool indices, the
## mutual eliminator fold, containers, and the Value codec compose,
## with wrong-index values rejected at typed and direct boundaries.
import eponym_mac
import eponym_embed

# Value codec first: the bridge block is the non-strict harness that
# still emits `runtimeValue` wrappers.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_mutual_bool_family_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Ping, Pong)
  runtimeIndexedFamilyGroup(Count, FlagM)
  proc passPingV(b: Bool, v: Ping[b]): Ping[b] = v
  proc passFlagMV(b: Bool, v: FlagM[b]): FlagM[b] = v
  runtimeValue(passPingV)
  runtimeValue(passFlagMV)

eponymBlock:
  import "fixtures/runtime_mutual_bool_family_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Ping, Pong)
  runtimeIndexedFamilyGroup(Count, FlagM)
  requireCompiled()
  proc mkOff(): Ping[false] = pingOff
  proc mkPongOn(x: Nat): Pong[true] = pongOn(x)
  proc mkPing(b: Bool, p: Pong[b]): Ping[b] = pingPong(b, p)
  proc mkPingNot(b: Bool, p: Pong[(not b)]): Ping[b] = pingNot(b, p)
  proc mkPingGateTrue(b: Bool, p: Pong[b]): Ping[true] = pingGateTrue(b, p)
  proc mkPong(b: Bool, p: Ping[b]): Pong[b] = pongPing(b, p)
  proc passPing(b: Bool, v: Ping[b]): Ping[b] = v
  proc passPongTrue(v: Pong[true]): Pong[true] = v
  proc pingScore(b: Bool, v: Ping[b]): Nat = pingElim (lam(i: Bool) => lam(node: Ping[i]) => Nat) (lam(i: Bool) => lam(node: Pong[i]) => Nat) zero (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[(not k)]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(x: Nat) => x) (lam(k: Bool) => lam(p: Ping[k]) => lam(ih: Nat) => suc(ih)) b v
  proc pongScore(b: Bool, v: Pong[b]): Nat = pongElim (lam(i: Bool) => lam(node: Ping[i]) => Nat) (lam(i: Bool) => lam(node: Pong[i]) => Nat) zero (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[(not k)]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(x: Nat) => x) (lam(k: Bool) => lam(p: Ping[k]) => lam(ih: Nat) => suc(ih)) b v
  proc mkFlagMOn(x: Nat): FlagM[true] = flagMOn(x)
  proc mkCountFlag(n: Nat, f: FlagM[true]): Count[n] = countFlag(n, f)
  proc mkFlagMCount(b: Bool, n: Nat, c: Count[n]): FlagM[b] = flagMCount(b, n, c)
  proc passCount(n: Nat, v: Count[n]): Count[n] = v
  proc passFlagM(b: Bool, v: FlagM[b]): FlagM[b] = v
  proc flagMScore(b: Bool, v: FlagM[b]): Nat = flagMElim (lam(i: Nat) => lam(node: Count[i]) => Nat) (lam(i: Bool) => lam(node: FlagM[i]) => Nat) zero (lam(n: Nat) => lam(f: FlagM[true]) => lam(ih: Nat) => suc(ih)) (lam(x: Nat) => x) (lam(k: Bool) => lam(n: Nat) => lam(c: Count[n]) => lam(ih: Nat) => suc(ih)) b v
  proc countScore(n: Nat, v: Count[n]): Nat = countElim (lam(i: Nat) => lam(node: Count[i]) => Nat) (lam(i: Bool) => lam(node: FlagM[i]) => Nat) zero (lam(n: Nat) => lam(f: FlagM[true]) => lam(ih: Nat) => suc(ih)) (lam(x: Nat) => x) (lam(k: Bool) => lam(n: Nat) => lam(c: Count[n]) => lam(ih: Nat) => suc(ih)) n v

# Both-Bool group: construction, fold across families, computed and
# external-only-binder child indices.
doAssert runtimeIndexedFamilyIndex(mkOff()) == 0
doAssert runtimeIndexedFamilyIndex(mkPing(true, mkPongOn(3))) == 1
doAssert pingScore(true, mkPing(true, mkPongOn(3))) == 4
doAssert pongScore(true, mkPong(true, mkPing(true, mkPongOn(3)))) == 5
doAssert pingScore(false, mkPingNot(false, mkPongOn(2))) == 3
doAssert pingScore(true, mkPingGateTrue(true, mkPongOn(2))) == 3
doAssert runtimeIndexedFamilyIndex(passPing(false, mkOff())) == 0

# Mixed Nat/Bool group.
doAssert flagMScore(true, mkFlagMCount(true, 2,
  mkCountFlag(2, mkFlagMOn(5)))) == 7
doAssert countScore(2, mkCountFlag(2, mkFlagMOn(5))) == 6
doAssert runtimeIndexedFamilyIndex(passFlagM(true, mkFlagMOn(1))) == 1
doAssert runtimeIndexedFamilyIndex(passCount(2,
  mkCountFlag(2, mkFlagMOn(1)))) == 2

# Wrong index at the typed boundary rejects, both groups.
var rejected = false
try:
  discard passPing(false, mkPing(true, mkPongOn(1)))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passPongTrue(mkPong(false, mkOff()))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passFlagM(false, mkFlagMOn(1))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passCount(3, mkCountFlag(2, mkFlagMOn(1)))
except ValueError:
  rejected = true
doAssert rejected

# Value codec: round trips preserve family and index; wrong-index
# values reject through the same descriptor validator.
doAssert runtimeIndexedFamilyIndex(
  passPingV(true, mkPing(true, mkPongOn(2)))) == 1
doAssert runtimeIndexedFamilyIndex(passFlagMV(true, mkFlagMOn(2))) == 1
rejected = false
try:
  discard passPingV(false, mkPing(true, mkPongOn(2)))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passFlagMV(false, mkFlagMOn(2))
except ValueError:
  rejected = true
doAssert rejected

# Bool-as-int mapping: the direct entry takes the canonical int
# carrier; noncanonical and wrong-index values reject there.
eponymBlock:
  import "fixtures/runtime_mutual_bool_family_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeIndexedFamilyGroup(Ping, Pong)
  requireCompiled()
  proc mkPongOnI(x: Nat): Pong[true] = pongOn(x)
  proc mkPingI(b: Bool, p: Pong[b]): Ping[b] = pingPong(b, p)
  proc pingScoreI(b: Bool, v: Ping[b]): Nat = pingElim (lam(i: Bool) => lam(node: Ping[i]) => Nat) (lam(i: Bool) => lam(node: Pong[i]) => Nat) zero (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[(not k)]) => lam(ih: Nat) => suc(ih)) (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Nat) => suc(ih)) (lam(x: Nat) => x) (lam(k: Bool) => lam(p: Ping[k]) => lam(ih: Nat) => suc(ih)) b v

doAssert pingScoreI(true, mkPingI(true, mkPongOnI(3))) == 4
rejected = false
try:
  discard eponymCompiledRepr_mkPingI(2, mkPongOnI(1))
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard eponymCompiledRepr_pingScoreI(0, mkPingI(true, mkPongOnI(1)))
except ValueError:
  rejected = true
doAssert rejected

echo "indexed-family mutual Bool groups ok"
