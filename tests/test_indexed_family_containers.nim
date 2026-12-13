## Containers of indexed families at runtime boundaries (#867):
## `Option`/`List`/`Vec`/`Sigma`/record element positions carrying an
## indexed family (Nat- or Bool-indexed) cross typed and direct
## wrappers, and the boundary validates every element's stored index
## against the element type's index — a wrong-index element is
## rejected at both boundaries, in callback arguments/results, in
## dependent Sigma/record positions (index from the earlier
## component/field), and through the Value codec. Construction and
## eliminators compose inside checked code. Before this slice the
## container shapes were rejected outright and a bare wrong-index
## value crossed the direct entry unchecked.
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

# Bool-indexed family in Option/List/Sigma/nested positions.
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
  proc mkOff(): Flag[false] = flagOff
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc passOn(v: Flag[true]): Flag[true] = v
  proc passOptFlag(v: Option[Flag[true]]): Option[Flag[true]] = v
  proc passListFlag(v: List[Flag[true]]): List[Flag[true]] = v
  proc passSigFlag(v: Sig(Nat, Flag[true])): Sig(Nat, Flag[true]) = v
  proc passOptList(v: Option[List[Flag[true]]]):
      Option[List[Flag[true]]] = v
  proc passListOpt(v: List[Option[Flag[true]]]):
      List[Option[Flag[true]]] = v
  proc passDepSig(v: Sig(b: Bool, Option[Flag[b]])):
      Sig(b: Bool, Option[Flag[b]]) = v
  proc passAny(b: Bool, v: Flag[b]): Flag[b] = v
  proc passOptAny(b: Bool, v: Option[Flag[b]]): Option[Flag[b]] = v
  proc mkOptOn(x: Nat): Option[Flag[true]] = some[Flag[true]](flagOn(x))
  proc optScore(v: Option[Flag[true]]): Nat =
    optionElim[Flag[true], lam(x: Option[Flag[true]]) => Nat](
      zero, lam(q: Flag[true]) => suc(zero), v)
  proc listScore(v: List[Flag[true]]): Nat =
    listElim[Flag[true], lam(xs: List[Flag[true]]) => Nat](
      zero,
      lam(q: Flag[true]) => lam(tail: List[Flag[true]]) =>
        lam(ih: Nat) => suc(ih),
      v)
  proc prependFlag(q: Flag[true], xs: List[Flag[true]]):
      List[Flag[true]] = cons[Flag[true]](q, xs)
  proc mkCallback(seed: Nat): (Nat -> Option[Flag[true]]) =
    lam(x: Nat) => some[Flag[true]](flagOn(x))

doAssert runtimeIndexedFamilyIndex(passOptFlag(some(mkOn(1))).get) == 1
doAssert passListFlag(@[mkOn(1), mkOn(2)]).len == 2
doAssert passSigFlag((3, mkOn(1)))[0] == 3
doAssert passOptList(some(@[mkOn(1)])).get.len == 1
doAssert passListOpt(@[some(mkOn(1)), none(typeof(mkOn(1)))]).len == 2
doAssert passDepSig((true, some(mkOn(1))))[0]
doAssert not passDepSig((false, some(mkOff())))[0]
doAssert runtimeIndexedFamilyIndex(passAny(true, mkOn(1))) == 1
doAssert runtimeIndexedFamilyIndex(passOptAny(true, some(mkOn(1))).get) == 1
doAssert optScore(mkOptOn(3)) == 1
doAssert listScore(prependFlag(mkOn(2), @[])) == 1
doAssert mkCallback(0)(5).isSome

expectReject("direct bare wrong index",
  proc() = discard eponymCompiledRepr_passOn(mkOff()))
expectReject("typed Option wrong index",
  proc() = discard passOptFlag(some(mkOff())))
expectReject("direct Option wrong index",
  proc() = discard eponymCompiledRepr_passOptFlag(some(mkOff())))
expectReject("typed List wrong index",
  proc() = discard passListFlag(@[mkOn(1), mkOff()]))
expectReject("direct List wrong index",
  proc() = discard eponymCompiledRepr_passListFlag(@[mkOff()]))
expectReject("typed Sigma wrong index",
  proc() = discard passSigFlag((1, mkOff())))
expectReject("direct Sigma wrong index",
  proc() = discard eponymCompiledRepr_passSigFlag((1, mkOff())))
expectReject("Option[List] wrong index",
  proc() = discard passOptList(some(@[mkOff()])))
expectReject("List[Option] wrong index",
  proc() = discard passListOpt(@[some(mkOff())]))
expectReject("dependent Sigma wrong index",
  proc() = discard passDepSig((false, some(mkOn(1)))))
expectReject("typed binder Option wrong index",
  proc() = discard passOptAny(false, some(mkOn(1))))

# Record fields carrying the family, including a dependent field
# whose index comes from an earlier Bool field. The host object
# spells the node carrier via `typeof` on a constructor result.
type
  FlagNode = typeof(mkOn(1))
  Holder = object
    flag: Option[FlagNode]
    n: int
  DepHolder = object
    b: bool
    flag: Option[FlagNode]

eponymBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Flag)
  record(HolderRec):
    field(flag, Option[Flag[true]])
    field(n, Nat)
  runtimeType(HolderRec, Holder)
  record(DepHolderRec):
    field(b, Bool)
    field(flag, Option[Flag[b]])
  runtimeType(DepHolderRec, DepHolder)
  requireCompiled()
  proc passHolder(h: HolderRec): HolderRec = h
  proc passDepHolder(h: DepHolderRec): DepHolderRec = h

doAssert passHolder(Holder(flag: some(mkOn(1)), n: 3)).n == 3
doAssert passDepHolder(DepHolder(b: true, flag: some(mkOn(2)))).b
expectReject("record field wrong index",
  proc() = discard passHolder(Holder(flag: some(mkOff()), n: 3)))
expectReject("dependent record field wrong index",
  proc() = discard passDepHolder(DepHolder(b: true, flag: some(mkOff()))))

# Value codec round-trip of a container of the family.
eponymRuntimeBridgeTestBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Flag)
  proc passOptFlagV(v: Option[Flag[true]]): Option[Flag[true]] = v
  runtimeValue(passOptFlagV)

doAssert runtimeIndexedFamilyIndex(passOptFlagV(some(mkOn(1))).get) == 1
expectReject("codec Option wrong index",
  proc() = discard passOptFlagV(some(mkOff())))

# Nat-indexed family in Vec (array and static length) and Option,
# with callback argument/result positions.
eponymBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_arithmetic.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamily(Fam)
  requireCompiled()
  proc mkFam2(x: Nat): Fam[2] = famNode(1, x, famNode(0, x, famEmpty))
  proc mkFam1(x: Nat): Fam[1] = famNode(0, x, famEmpty)
  proc passVecFam(v: Vec[Fam[2], 2]): Vec[Fam[2], 2] = v
  proc passVecFamDyn[n: Nat](v: Vec[Fam[2], n]): Vec[Fam[2], n] = v
  proc passOptFamBinder(n: Nat, v: Option[Fam[n]]): Option[Fam[n]] = v
  proc applyOptFam(f: Option[Fam[2]] -> Nat, v: Option[Fam[2]]): Nat = f(v)
  proc callOptFam(f: Nat -> Option[Fam[2]], x: Nat): Nat =
    optionElim[Fam[2], lam(o: Option[Fam[2]]) => Nat](
      zero, lam(q: Fam[2]) => suc(zero), f(x))

doAssert passVecFam([mkFam2(1), mkFam2(2)]).len == 2
doAssert passVecFamDyn([mkFam2(1), mkFam2(2)]).len == 2
doAssert runtimeIndexedFamilyIndex(
  passOptFamBinder(2, some(mkFam2(1))).get) == 2
doAssert applyOptFam(proc(v: auto): int = (if v.isSome: 7 else: 0),
  some(mkFam2(1))) == 7
doAssert callOptFam(proc(x: int): auto = some(mkFam2(x)), 1) == 1

expectReject("typed Vec wrong element index",
  proc() = discard passVecFam([mkFam2(1), mkFam1(1)]))
expectReject("direct Vec wrong element index",
  proc() = discard eponymCompiledRepr_passVecFam([mkFam1(1), mkFam2(1)]))
expectReject("static Vec wrong element index",
  proc() = discard passVecFamDyn([mkFam1(1)]))
expectReject("typed binder Option wrong index",
  proc() = discard passOptFamBinder(2, some(mkFam1(1))))
expectReject("callback argument wrong element index",
  proc() = discard applyOptFam(proc(v: auto): int = 7, some(mkFam1(1))))
expectReject("callback result wrong element index",
  proc() = discard callOptFam(proc(x: int): auto = some(mkFam1(x)), 1))

echo "test_indexed_family_containers: container boundary checks passed"
