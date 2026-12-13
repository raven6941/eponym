## Parameterized indexed families (#867): one uniform Univ parameter
## before the Nat/Bool index (`PFam : Univ -> Nat -> Univ`) admits
## compositionally through the shared plan. The declared layout is a
## template -- payload fields spell the parameter placeholder,
## substituted with the instantiation's host carrier at every use
## site -- so `PFam[Nat, n]` and `PFam[Bool, n]` are distinct node
## layouts, payload scalar domains validate against the
## instantiation, and wrong-index values reject at typed, direct,
## container, dependent-Sigma, callback, and Value-codec boundaries.
## Construction and the eliminator fold compose; a Vec-of-parameter
## payload and a Bool-indexed parameterized family admit the same
## way. Before this slice the declaration rejected parameterized
## families outright.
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
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(PFam)
  requireCompiled()
  proc mk0(): PFam[Nat, 0] = pEmpty[Nat]
  proc mk1(x: Nat): PFam[Nat, 1] = pNode[Nat](0, x, pEmpty[Nat])
  proc mk2(x: Nat): PFam[Nat, 2] = pNode[Nat](1, x, mk1(x))
  proc pass1(v: PFam[Nat, 1]): PFam[Nat, 1] = v
  proc passOpt(v: Option[PFam[Nat, 1]]): Option[PFam[Nat, 1]] = v
  proc mkB(b: Bool): PFam[Bool, 1] = pNode[Bool](0, b, pEmpty[Bool])
  proc mkB0(): PFam[Bool, 0] = pEmpty[Bool]
  proc passBool(v: PFam[Bool, 1]): PFam[Bool, 1] = v
  proc passDep(v: Sig(n: Nat, PFam[Nat, n])): Sig(n: Nat, PFam[Nat, n]) = v
  proc applyCb(f: PFam[Nat, 1] -> Nat, v: PFam[Nat, 1]): Nat = f(v)
  proc genericPass[A: Univ](v: PFam[A, 1]): PFam[A, 1] = v
  proc score(v: PFam[Nat, 2]): Nat =
    pFamElim[Nat, lam(i: Nat) => lam(v: PFam[Nat, i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: PFam[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      lam(n: Nat) => lam(child: PFam[Nat, n]) => lam(ih: Nat) => ih,
      2, v)

doAssert runtimeIndexedFamilyIndex(pass1(mk1(3))) == 1
doAssert score(mk2(5)) == 2
doAssert passOpt(some(mk1(1))).isSome
doAssert runtimeIndexedFamilyIndex(passBool(mkB(true))) == 1
doAssert passDep((1, mk1(2)))[0] == 1
doAssert applyCb(proc(v: auto): int = 7, mk1(1)) == 7
doAssert runtimeIndexedFamilyIndex(genericPass(mk1(9))) == 1

expectReject("typed wrong index", proc() = discard pass1(mk0()))
expectReject("direct wrong index",
  proc() = discard eponymCompiledRepr_pass1(mk0()))
expectReject("Option wrong index", proc() = discard passOpt(some(mk0())))
expectReject("Bool instantiation wrong index",
  proc() = discard passBool(mkB0()))
expectReject("dependent Sigma wrong index",
  proc() = discard passDep((2, mk1(2))))
expectReject("callback argument wrong index",
  proc() = discard applyCb(proc(v: auto): int = 7, mk0()))

# Payload scalar domain validates against the instantiation: a
# forged node carrying a negative Nat payload rejects at both
# boundaries even though its index is correct.
var forgedPayload = runtimeIndexedFamilyPayload(mk1(1))
forgedPayload.b.a.field0 = -5
let forged = initRuntimeIndexedFamilyWithChildIndices(1, 1, forgedPayload,
  @[0], @[0], mk0())
expectReject("negative Nat payload typed", proc() = discard pass1(forged))
expectReject("negative Nat payload direct",
  proc() = discard eponymCompiledRepr_pass1(forged))

# Vec-of-parameter payload and Bool-indexed parameterized family.
eponymBlock:
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(PVec)
  runtimeIndexedFamily(PFlag)
  requireCompiled()
  proc passPVec(v: PVec[Nat, 2]): PVec[Nat, 2] = v
  proc mkPVec(n: Nat, xs: Vec[Nat, n]): PVec[Nat, suc(n)] =
    pvCons[Nat](n, xs)
  proc passPFlag(v: PFlag[Nat, true]): PFlag[Nat, true] = v
  proc mkPFlag(x: Nat): PFlag[Nat, true] = pfOn[Nat](x)
  proc mkPFlagOff(): PFlag[Nat, false] = pfOff[Nat]

doAssert runtimeIndexedFamilyIndex(passPVec(mkPVec(1, @[3]))) == 2
doAssert runtimeIndexedFamilyIndex(passPFlag(mkPFlag(4))) == 1
expectReject("Bool-indexed parameterized wrong index",
  proc() = discard passPFlag(mkPFlagOff()))
expectReject("direct Bool-indexed parameterized wrong index",
  proc() = discard eponymCompiledRepr_passPFlag(mkPFlagOff()))

# Value codec round-trip at a concrete instantiation.
eponymRuntimeBridgeTestBlock:
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(PFam)
  proc pass1V(v: PFam[Nat, 1]): PFam[Nat, 1] = v
  runtimeValue(pass1V)

doAssert runtimeIndexedFamilyIndex(pass1V(mk1(6))) == 1
expectReject("codec wrong index", proc() = discard pass1V(mk0()))

echo "test_indexed_family_parameterized: parameterized boundary checks passed"
