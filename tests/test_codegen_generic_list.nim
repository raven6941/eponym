import eponym_mac
import std/options
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeTypeWitness(Option[Sig(Nat, Bool)],
    Option[tuple[first: int, second: bool]])
  runtimeTypeWitness(Option[Sig(Nat, Bool)],
    Option[tuple[first: int, second: int]])

  proc genericListIdentity[A: Univ](xs: List[A]): List[A] = xs
  proc genericErasedListIdentity[A: Univ](erasedValue {.erased.}: A,
      xs: List[A]): List[A] = xs
  proc genericErasedListIdentityMiddle[A: Univ](xs: List[A],
      erasedValue {.erased.}: A): List[A] = xs
  proc genericListLength[A: Univ](xs: List[A]): Nat =
    listElim[A, lam(ys: List[A]) => Nat](
      zero,
      lam(x: A) => lam(tail: List[A]) => lam(ih: Nat) => suc ih,
      xs)
  proc genericListAppend[A: Univ](xs: List[A], ys: List[A]): List[A] =
    listElim[A, lam(zs: List[A]) => List[A]](
      ys,
      lam(x: A) => lam(tail: List[A]) => lam(ih: List[A]) => cons[A](x, ih),
      xs)
  proc genericListMap[A: Univ, B: Univ](f: Pi(x: A, B),
      xs: List[A]): List[B] =
    listElim[A, lam(zs: List[A]) => List[B]](
      vecnil[B](),
      lam(x: A) => lam(tail: List[A]) => lam(ih: List[B]) => cons[B](f x, ih),
      xs)
  proc genericListMapViaStdlib[A: Univ, B: Univ](xs: List[A],
      f: Pi(x: A, B)): List[B] = map A B f xs
  proc genericIdentity[A: Univ](value: A): A = value
  proc genericListMapViaHelper[A: Univ](xs: List[A]): List[A] =
    listElim[A, lam(zs: List[A]) => List[A]](
      vecnil[A](),
      lam(x: A) => lam(tail: List[A]) => lam(ih: List[A]) =>
        cons[A](genericIdentity[A](x), genericListIdentity[A](ih)),
      xs)
  proc structuralListMapViaHelper(
      xs: List[Option[Sig(Nat, Bool)]]): List[Option[Sig(Nat, Bool)]] =
    listElim[Option[Sig(Nat, Bool)],
      lam(zs: List[Option[Sig(Nat, Bool)]]) => List[Option[Sig(Nat, Bool)]]](
      vecnil[Option[Sig(Nat, Bool)]](),
      lam(x: Option[Sig(Nat, Bool)]) =>
        lam(tail: List[Option[Sig(Nat, Bool)]]) =>
        lam(ih: List[Option[Sig(Nat, Bool)]]) =>
          cons[Option[Sig(Nat, Bool)]](
            genericIdentity[Option[Sig(Nat, Bool)]](x),
            genericListIdentity[Option[Sig(Nat, Bool)]](ih)),
      xs)
  requireCompiled()

when isMainModule:
  doAssert genericListIdentity[int](@[1, 2, 3]) == @[1, 2, 3]
  doAssert eponymCompiledRepr_genericListIdentity[int](@[1, 2, 3]) == @[1, 2, 3]
  let directErasedIdentity = eponymCompiledRepr_genericErasedListIdentity[
    Option[tuple[first: int, second: int]]](@[some((3, 1))])
  doAssert directErasedIdentity == @[some((3, 1))]
  var rejectedErasedIdentity = false
  try:
    discard eponymCompiledRepr_genericErasedListIdentity[
      Option[tuple[first: int, second: int]]](@[some((-1, 1))])
  except ValueError as err:
    rejectedErasedIdentity = err.msg.contains("negative")
  doAssert rejectedErasedIdentity,
    "direct generic boundary validates nested values despite an erased binder"
  rejectedErasedIdentity = false
  try:
    discard eponymCompiledRepr_genericErasedListIdentityMiddle[
      Option[tuple[first: int, second: int]]](@[some((-1, 1))])
  except ValueError as err:
    rejectedErasedIdentity = err.msg.contains("negative")
  doAssert rejectedErasedIdentity,
    "direct generic boundary aligns an erased middle binder"
  rejectedErasedIdentity = false
  try:
    discard eponymCompiledRepr_genericErasedListIdentity[
      Option[tuple[first: int, second: int]]](@[some((3, 2))])
  except ValueError as err:
    rejectedErasedIdentity = err.msg.contains("0 or 1")
  doAssert rejectedErasedIdentity,
    "direct generic boundary validates Bool-as-int after an erased binder"
  doAssert genericListLength[int](@[]) == 0
  doAssert genericListLength[int](@[1, 2, 3]) == 3
  doAssert eponymCompiledRepr_genericListLength[int](@[1, 2, 3]) == 3
  doAssert genericListLength[(int, string)](@[(1, "one"), (2, "two")]) == 2
  doAssert eponymCompiledRepr_genericListLength[(int, string)](
    @[(1, "one"), (2, "two")]) == 2
  let pairs = @[(1, "one"), (2, "two")]
  doAssert genericListAppend[(int, string)](pairs, pairs) == pairs & pairs
  doAssert eponymCompiledRepr_genericListAppend[(int, string)](
    pairs, pairs) == pairs & pairs
  let labels = proc (x: (int, string)): string = x[1]
  doAssert genericListMap[(int, string), string](labels, pairs) == @[
    "one", "two"]
  doAssert eponymCompiledRepr_genericListMap[(int, string), string](
    labels, pairs) == @["one", "two"]
  let incInt = proc (x: int): int = x + 1
  doAssert genericListMapViaStdlib[int, int](@[1, 2], incInt) == @[2, 3]
  doAssert eponymCompiledRepr_genericListMapViaStdlib[int, int](
    @[1, 2], incInt) == @[2, 3]
  doAssert genericListMapViaHelper[(int, string)](pairs) == pairs
  doAssert eponymCompiledRepr_genericListMapViaHelper[(int, string)](
    pairs) == pairs
  let structural = @[some((3, true)), none((int, bool)), some((8, false))]
  let directStructural = @[some((3, 1)), none((int, int)), some((8, 0))]
  doAssert structuralListMapViaHelper(@[]) == @[]
  doAssert structuralListMapViaHelper(structural) == structural
  doAssert eponymCompiledRepr_structuralListMapViaHelper(@[]) == @[]
  doAssert eponymCompiledRepr_structuralListMapViaHelper(directStructural) ==
    directStructural
  var rejected = false
  try:
    discard structuralListMapViaHelper(@[some((-1, true))])
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected, "typed structural List boundary validates nested Nat"
  rejected = false
  try:
    discard eponymCompiledRepr_structuralListMapViaHelper(
      @[some((-1, 1))])
  except ValueError as err:
    rejected = err.msg.contains("runtime Nat cannot be negative")
  doAssert rejected,
    "direct structural List boundary validates nested Nat"
  rejected = false
  try:
    discard eponymCompiledRepr_structuralListMapViaHelper(@[some((3, 2))])
  except ValueError as err:
    rejected = err.msg.contains("runtime Bool integer payload must be 0 or 1")
  doAssert rejected,
    "direct structural List boundary validates Bool-as-int payload"

  let genericTypedStructural = some((3, true))
  let genericDirectStructural = some((3, 1))
  doAssert genericListIdentity[Option[tuple[first: int, second: bool]]](@[
    genericTypedStructural]) == @[genericTypedStructural]
  doAssert eponymCompiledRepr_genericListIdentity[
    Option[tuple[first: int, second: int]]](@[genericDirectStructural]) ==
    @[genericDirectStructural]
  doAssert genericListMapViaHelper[
    Option[tuple[first: int, second: bool]]](@[genericTypedStructural]) ==
    @[genericTypedStructural]
  doAssert eponymCompiledRepr_genericListMapViaHelper[
    Option[tuple[first: int, second: int]]](@[genericDirectStructural]) ==
    @[genericDirectStructural]
  rejected = false
  var mutatedGenericTyped = some((3, true))
  mutatedGenericTyped.get[0] = -1
  try:
    discard genericListIdentity[Option[tuple[first: int, second: bool]]](@[
      mutatedGenericTyped])
  except ValueError as err:
    rejected = err.msg.contains("Nat cannot be negative")
  doAssert rejected, "typed generic structural boundary validates nested Nat"
  rejected = false
  var mutatedGenericDirect = some((3, 1))
  mutatedGenericDirect.get[0] = -1
  try:
    discard eponymCompiledRepr_genericListIdentity[
      Option[tuple[first: int, second: int]]](@[mutatedGenericDirect])
  except ValueError as err:
    rejected = err.msg.contains("negative")
  doAssert rejected,
    "direct generic structural boundary validates nested Nat"
  rejected = false
  var mutatedGenericBool = some((3, 1))
  mutatedGenericBool.get[1] = 2
  try:
    discard eponymCompiledRepr_genericListIdentity[
      Option[tuple[first: int, second: int]]](@[mutatedGenericBool])
  except ValueError as err:
    rejected = err.msg.contains("0 or 1")
  doAssert rejected, "direct generic structural boundary validates nested Bool"
  rejected = false
  var mutatedHelperTyped = some((3, true))
  mutatedHelperTyped.get[0] = -1
  try:
    discard genericListMapViaHelper[
      Option[tuple[first: int, second: bool]]](@[mutatedHelperTyped])
  except ValueError as err:
    rejected = err.msg.contains("negative")
  doAssert rejected,
    "typed generic List helper boundary validates nested Nat"
  rejected = false
  var mutatedHelperDirect = some((3, 1))
  mutatedHelperDirect.get[0] = -1
  try:
    discard eponymCompiledRepr_genericListMapViaHelper[
      Option[tuple[first: int, second: int]]](@[mutatedHelperDirect])
  except ValueError as err:
    rejected = err.msg.contains("negative")
  doAssert rejected,
    "direct generic List helper boundary validates nested Nat"
  rejected = false
  var mutatedHelperBool = some((3, 1))
  mutatedHelperBool.get[1] = 2
  try:
    discard eponymCompiledRepr_genericListMapViaHelper[
      Option[tuple[first: int, second: int]]](@[mutatedHelperBool])
  except ValueError as err:
    rejected = err.msg.contains("0 or 1")
  doAssert rejected,
    "direct generic List helper boundary validates nested Bool"
