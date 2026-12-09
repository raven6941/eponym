import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeList(List)

  proc genericListIdentity[A: Univ](xs: List[A]): List[A] = xs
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
  proc genericIdentity[A: Univ](value: A): A = value
  proc genericListMapViaHelper[A: Univ](xs: List[A]): List[A] =
    listElim[A, lam(zs: List[A]) => List[A]](
      vecnil[A](),
      lam(x: A) => lam(tail: List[A]) => lam(ih: List[A]) =>
        cons[A](genericIdentity[A](x), genericListIdentity[A](ih)),
      xs)
  requireCompiled()

when isMainModule:
  doAssert genericListIdentity[int](@[1, 2, 3]) == @[1, 2, 3]
  doAssert eponymCompiledRepr_genericListIdentity[int](@[1, 2, 3]) == @[1, 2, 3]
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
  doAssert genericListMapViaHelper[(int, string)](pairs) == pairs
  doAssert eponymCompiledRepr_genericListMapViaHelper[(int, string)](
    pairs) == pairs
