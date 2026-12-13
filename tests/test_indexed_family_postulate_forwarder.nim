## Indexed-family closure (#867): postulate forwarder boundary.
##
## A host-bound postulate whose type mentions an indexed family
## crosses through the representation-tier forwarder
## (`compilePostulateProcRepr`). That forwarder validated only
## scalar domains, so a host implementation returning a wrong-index
## node — or receiving one from checked code whose index was forged
## earlier — crossed unchecked, even though the same value rejects
## at typed/direct definition boundaries. The forwarder now runs
## the descriptor validation on arguments and result, in containers
## and dependent positions too.
import std/options
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

# Host implementations are generic identity/index readers: the
# forwarder instantiates them at the node carrier. `hostForge`
# returns its argument unchanged, so a postulate typed
# `Flag[false] -> Flag[true]` forges a wrong-index result.
proc hostForge[T](v: T): T = v
proc hostConsume[T](v: T): int = runtimeIndexedFamilyIndex(v)
proc hostConsumeAny[T](b: bool, v: T): int = runtimeIndexedFamilyIndex(v)
proc hostForgeAny[T](b: bool, v: T): T = v

eponymBlock:
  import "../lib/option.ep"
  import "../lib/list.ep"
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  postulate(forgeOn, Flag[false] -> Flag[true])
  bindPostulate(forgeOn, hostForge, Flag, Flag)
  postulate(forgeOpt, Option[Flag[false]] -> Option[Flag[true]])
  bindPostulate(forgeOpt, hostForge, Option, Option)
  postulate(forgeList, List[Flag[false]] -> List[Flag[true]])
  bindPostulate(forgeList, hostForge, List, List)
  postulate(passOnP, Flag[true] -> Flag[true])
  bindPostulate(passOnP, hostForge, Flag, Flag)
  postulate(consumeOn, Flag[true] -> Nat)
  bindPostulate(consumeOn, hostConsume, Flag, Nat)
  postulate(consumeAny, Pi(b: Bool, Pi(v: Flag[b], Nat)))
  bindPostulate(consumeAny, hostConsumeAny, Bool, Flag, Nat)
  proc mkOff(): Flag[false] = flagOff
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc forged(): Flag[true] = forgeOn(flagOff)
  proc forgedOpt(): Option[Flag[true]] =
    forgeOpt(some[Flag[false]](flagOff))
  proc forgedList(xs: List[Flag[false]]): List[Flag[true]] =
    forgeList(cons[Flag[false]](flagOff, xs))
  proc honest(v: Flag[true]): Flag[true] = passOnP(v)
  proc useConsume(v: Flag[true]): Nat = consumeOn(v)
  proc useConsumeAny(b: Bool, v: Flag[b]): Nat = consumeAny(b, v)
  proc consumeForged(): Nat = consumeOn(forgeOn(flagOff))
  postulate(forgeAny, Pi(b: Bool, Pi(v: Flag[false], Flag[b])))
  bindPostulate(forgeAny, hostForgeAny, Bool, Flag, Flag)
  postulate(passIdx, Pi(b: Bool, Pi(v: Flag[b], Flag[b])))
  bindPostulate(passIdx, hostForge, Flag, Flag)
  proc consumeForgeAny(): Nat = consumeOn(forgeAny(true, flagOff))
  proc honestForgeAny(): Flag[false] = forgeAny(false, flagOff)
  proc passIdxUse(b: Bool, v: Flag[b]): Flag[b] = passIdx(b, v)

# Honest host behavior crosses.
doAssert runtimeIndexedFamilyIndex(honest(mkOn(3))) == 1
doAssert useConsume(mkOn(3)) == 1
doAssert useConsumeAny(false, mkOff()) == 0
doAssert useConsumeAny(true, mkOn(3)) == 1

# Forged results reject at the forwarder, bare and in containers.
expectReject("forged postulate result", proc() = discard forged())
expectReject("forged postulate Option result",
  proc() = discard forgedOpt())
expectReject("forged postulate List result",
  proc() = discard forgedList(@[mkOff()]))

# A wrong-index value reaching a postulate argument rejects before
# the host implementation runs (here the forged value is produced
# inside checked code, so the producing forwarder rejects first).
expectReject("forged value consumed by postulate",
  proc() = discard consumeForged())

doAssert runtimeIndexedFamilyIndex(honestForgeAny()) == 0
doAssert runtimeIndexedFamilyIndex(passIdxUse(true, mkOn(2))) == 1
expectReject("dependent forged postulate result",
  proc() = discard consumeForgeAny())

echo "indexed-family postulate forwarder ok"
