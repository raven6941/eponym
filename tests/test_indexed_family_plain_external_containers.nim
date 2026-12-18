## Container-of-other-family payload fields in a plain
## indexed family (#581 Gate 3 remainder): Option, Vec
## (length from an earlier field), Sigma-first, and deep
## Option-over-Sigma containers of the external family
## admit; elements validate at their descriptor index at
## the typed and direct boundaries and in the fold, with no
## induction hypothesis for the external container. Forged
## wrong-index elements, wrong Vec length, and a negative
## Sigma-first other component reject.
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

eponymBlock:
  import "fixtures/runtime_plain_external_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Plain)
  requireCompiled()
  proc mkLeaf(): Plain[zero] = pLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkCont(n: Nat, o: Option[Fam[suc(zero)]],
      c: Plain[n]): Plain[suc(n)] = pCont(n, o, c)
  proc mkVec(k: Nat, v: Vec[Fam[suc(zero)], k]): Plain[k] =
    pVec(k, v)
  proc mkSigFirst(s: Sig(q: Fam[suc(zero)], Nat)):
      Plain[zero] = pSigFirst(s)
  proc mkDeepSig(o: Option[Sig(m: Nat, Fam[m])]):
      Plain[zero] = pDeepSig(o)
  proc passPlain(n: Nat, p: Plain[n]): Plain[n] = p
  proc count(n: Nat, p: Plain[n]): Nat =
    plainElim(lam(i: Nat) => lam(v: Plain[i]) => Nat,
              suc(zero),
              lam(n: Nat) =>
                lam(o: Option (Fam (suc zero))) =>
                  lam(c: Plain n) => lam(ih: Nat) =>
                    add(suc(zero), ih),
              lam(k: Nat) =>
                lam(v: Vec (Fam (suc zero)) k) =>
                  add(k, suc(zero)),
              lam(s: Sig(q: Fam (suc zero), Nat)) => snd(s),
              lam(o: Option (Sig(m: Nat, Fam m))) => suc(zero),
              n, p)

let leaf = mkLeaf()
let fam1 = mkFam1()
discard passPlain(1, mkCont(0, some(fam1), leaf))
discard passPlain(2, mkVec(2, @[fam1, fam1]))
discard passPlain(0, mkSigFirst((fam1, 3)))
discard passPlain(0, mkDeepSig(some((1, fam1))))
discard eponymCompiledRepr_passPlain(mkCont(0, some(fam1), leaf))
doAssert count(1, mkCont(0, some(fam1), leaf)) == 2
doAssert count(2, mkVec(2, @[fam1, fam1])) == 3
doAssert count(0, mkSigFirst((fam1, 3))) == 3
doAssert count(0, mkDeepSig(some((1, fam1)))) == 1

let badElem = mkFam1()
let badPlain = mkCont(0, some(badElem), leaf)
badElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index plain container element (typed)",
  proc() = discard passPlain(1, badPlain))
expectReject("wrong-index plain container element (direct)",
  proc() = discard eponymCompiledRepr_passPlain(badPlain))
expectReject("wrong-index plain container element (fold)",
  proc() = discard eponymCompiledRepr_count(1, badPlain))

let countPlain = mkCont(0, some(mkFam1()), leaf)
var countPayload = runtimeIndexedFamilyPayload(countPlain)
countPayload.b.a.field1.add(countPayload.b.a.field1[0])
testSetRuntimeIndexedFamilyPayload(countPlain, countPayload)
expectReject("plain Option count above one (typed)",
  proc() = discard passPlain(1, countPlain))
expectReject("plain Option count above one (direct)",
  proc() = discard eponymCompiledRepr_passPlain(countPlain))
expectReject("plain Option count above one (fold)",
  proc() = discard eponymCompiledRepr_count(1, countPlain))

let vecPlain = mkVec(2, @[mkFam1(), mkFam1()])
var vecPayload = runtimeIndexedFamilyPayload(vecPlain)
vecPayload.b.b.a.field0.setLen(1)
testSetRuntimeIndexedFamilyPayload(vecPlain, vecPayload)
expectReject("plain wrong Vec length (typed)",
  proc() = discard passPlain(2, vecPlain))
expectReject("plain wrong Vec length (direct)",
  proc() = discard eponymCompiledRepr_passPlain(vecPlain))
expectReject("plain wrong Vec length (fold)",
  proc() = discard eponymCompiledRepr_count(2, vecPlain))

let sigPlain = mkSigFirst((mkFam1(), 3))
var sigPayload = runtimeIndexedFamilyPayload(sigPlain)
sigPayload.b.b.b.a.field0[1] = -1
testSetRuntimeIndexedFamilyPayload(sigPlain, sigPayload)
expectReject("plain negative Sigma-first other (typed)",
  proc() = discard passPlain(0, sigPlain))
expectReject("plain negative Sigma-first other (direct)",
  proc() = discard eponymCompiledRepr_passPlain(sigPlain))
expectReject("plain negative Sigma-first other (fold)",
  proc() = discard eponymCompiledRepr_count(0, sigPlain))

let deepElem = mkFam1()
let deepPlain = mkDeepSig(some((1, deepElem)))
deepElem.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index plain deep Sigma element (typed)",
  proc() = discard passPlain(0, deepPlain))
expectReject("wrong-index plain deep Sigma element (direct)",
  proc() = discard eponymCompiledRepr_passPlain(deepPlain))
expectReject("wrong-index plain deep Sigma element (fold)",
  proc() = discard eponymCompiledRepr_count(0, deepPlain))

# Bool-indexed external target: the descriptor element index
# is the canonical Bool carrier (true = 1).
eponymBlock:
  import "fixtures/runtime_plain_external_bool_container.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Flag)
  runtimeIndexedFamily(PlainB)
  requireCompiled()
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkContB(o: Option[Flag[true]]): PlainB[suc(zero)] =
    pbCont(o)
  proc passPlainB(p: PlainB[suc(zero)]): PlainB[suc(zero)] = p

discard passPlainB(mkContB(some(mkOn(1))))
let badFlag = mkOn(1)
let badPlainB = mkContB(some(badFlag))
badFlag.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index Bool external element (typed)",
  proc() = discard passPlainB(badPlainB))
expectReject("wrong-index Bool external element (direct)",
  proc() = discard eponymCompiledRepr_passPlainB(badPlainB))

echo "plain external containers ok"
