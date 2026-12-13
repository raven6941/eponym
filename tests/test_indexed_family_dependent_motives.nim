## Indexed-family closure (#867): general dependent motives.
##
## Before this slice the single-family fold admitted only two
## index-dependent motive results -- `Vec A index` and
## `VectorData[index]` -- and rejected every other dependent motive
## at codegen: Sigma, Option/List containers, the family itself, a
## callback returning an index-dependent Vec, and a computed Vec
## index (`Vec A (suc i)`) all checked but did not compile strict.
## The fold now validates each node's result against the expected
## index with the shared boundary walk (shape and indexed-family
## obligations; scalar domains stay with checked construction, as
## for the Vec motive), and a callable result gets the invocation
## adapter so a forged wrong-length return rejects per call. A
## motive depending on the scrutinee value still fails closed.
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

# Host forgeries: an empty seq at any claimed length, and an
# identity that relabels a node's index.
proc hostEmpty(n: int): seq[int] = @[]
proc hostForgeAny[T](n: int, v: T): T = v

eponymBlock:
  import "fixtures/runtime_indexed_family_arithmetic.ep"
  import "../lib/option.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  runtimeIndexedFamily(GFam)
  requireCompiled()
  postulate(forgeLen, Pi(k: Nat, Vec[Nat, k]))
  bindPostulate(forgeLen, hostEmpty, Nat, Vec)
  postulate(forgeFam, Pi(k: Nat, Pi(v: GFam[zero], GFam[suc(k)])))
  bindPostulate(forgeFam, hostForgeAny, Nat, GFam, GFam)
  proc mkEmpty(): GFam[zero] = gEmpty
  proc mkNode(n: Nat, x: Nat, c: GFam[n]): GFam[suc(n)] = gNode(n, x, c)
  proc zeros(k: Nat): Vec[Nat, k] =
    natElim (lam(i: Nat) => Vec Nat i) (vecnil[Nat]()) (lam(i: Nat) => lam(ih: Vec Nat i) => cons[Nat, i](zero, ih)) k
  proc getOr(k: Nat, o: Option[Vec[Nat, k]], d: Vec[Nat, k]): Vec[Nat, k] =
    optionElim[Vec[Nat, k], lam(o2: Option[Vec[Nat, k]]) => Vec Nat k](d, lam(xs: Vec[Nat, k]) => xs, o)
  proc mkSig(n: Nat, xs: Vec[Nat, n]): Sig(k: Nat, Vec[Nat, n]) =
    (n, xs)

  # Sigma motive: second component length follows the index.
  proc toSigma(n: Nat, v: GFam[n]): Sig(k: Nat, Vec[Nat, n]) =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Sig(k: Nat, Vec Nat i)) (mkSig(zero, vecnil[Nat]())) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Sig(k2: Nat, Vec Nat k)) => mkSig(suc(k), cons[Nat, k](x, snd(ih)))) n v
  # Family motive: rebuild at the same index.
  proc rebuild(n: Nat, v: GFam[n]): GFam[n] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => GFam i) gEmpty (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: GFam[k]) => gNode(k, x, ih)) n v
  # Option motive.
  proc toOpt(n: Nat, v: GFam[n]): Option[Vec[Nat, n]] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Option (Vec Nat i)) (some[Vec[Nat, zero]](vecnil[Nat]())) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Option[Vec[Nat, k]]) => some[Vec[Nat, suc(k)]]( cons[Nat, k](x, getOr(k, ih, zeros(k))))) n v
  # Callback motive: result length follows the index.
  proc toCb(n: Nat, v: GFam[n]): Pi(y: Nat, Vec[Nat, n]) =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Pi(y: Nat, Vec Nat i)) (lam(y: Nat) => vecnil[Nat]()) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => lam(y: Nat) => cons[Nat, k](x, ih(y))) n v
  # Computed Vec index motive.
  proc toVecSuc(n: Nat, v: GFam[n]): Vec[Nat, suc(n)] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Vec Nat (suc i)) (cons[Nat, zero](zero, vecnil[Nat]())) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Vec Nat (suc k)) => cons[Nat, suc(k)](x, ih)) n v

  # Forged method results: the fold validation must reject each.
  proc toSigmaForged(n: Nat, v: GFam[n]): Sig(k: Nat, Vec[Nat, n]) =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Sig(k: Nat, Vec Nat i)) (mkSig(zero, vecnil[Nat]())) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Sig(k2: Nat, Vec Nat k)) => mkSig(suc(k), forgeLen(suc(k)))) n v
  proc rebuildForged(n: Nat, v: GFam[n]): GFam[n] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => GFam i) gEmpty (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: GFam[k]) => forgeFam(k, gEmpty)) n v
  proc toCbForged(n: Nat, v: GFam[n]): Pi(y: Nat, Vec[Nat, n]) =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Pi(y: Nat, Vec Nat i)) (lam(y: Nat) => vecnil[Nat]()) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => lam(y: Nat) => forgeLen(suc(k))) n v
  proc toVecSucForged(n: Nat, v: GFam[n]): Vec[Nat, suc(n)] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Vec Nat (suc i)) (cons[Nat, zero](zero, vecnil[Nat]())) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Vec Nat (suc k)) => forgeLen(suc(suc(k)))) n v

let two = mkNode(1, 10, mkNode(0, 20, mkEmpty()))
doAssert toSigma(2, two) == (2, @[10, 20])
doAssert toSigma(0, mkEmpty()) == (0, newSeq[int]())
doAssert runtimeIndexedFamilyIndex(rebuild(2, two)) == 2
doAssert toOpt(2, two) == some(@[10, 20])
doAssert toOpt(0, mkEmpty()) == some(newSeq[int]())
doAssert toCb(2, two)(7) == @[10, 20]
doAssert toCb(0, mkEmpty())(7).len == 0
doAssert toVecSuc(2, two) == @[10, 20, 0]
doAssert toVecSuc(0, mkEmpty()) == @[0]

expectReject("forged Sigma motive result",
  proc() = discard toSigmaForged(1, mkNode(0, 5, mkEmpty())))
expectReject("forged family motive result",
  proc() = discard rebuildForged(1, mkNode(0, 5, mkEmpty())))
expectReject("forged callback motive result",
  proc() = discard toCbForged(1, mkNode(0, 5, mkEmpty()))(7))
expectReject("forged computed-Vec motive result",
  proc() = discard toVecSucForged(1, mkNode(0, 5, mkEmpty())))

# Bool-indexed family motive: rebuild at the same Bool index, and a
# Sigma whose Vec length is conditional on the index.
eponymBlock:
  import "fixtures/runtime_indexed_family_bool.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeVector(Vec)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOff(): Flag[false] = flagOff
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkWrap(b: Bool, v: Flag[b]): Flag[b] = flagWrap(b, v)
  proc flagRebuild(b: Bool, v: Flag[b]): Flag[b] =
    flagElim (lam(bb: Bool) => lam(node: Flag[bb]) => Flag bb) flagOff (lam(x: Nat) => flagOn(x)) (lam(bb: Bool) => lam(child: Flag[bb]) => lam(ih: Flag[bb]) => flagWrap(bb, ih)) b v

doAssert runtimeIndexedFamilyIndex(flagRebuild(false, mkOff())) == 0
doAssert runtimeIndexedFamilyIndex(flagRebuild(true, mkOn(3))) == 1
doAssert runtimeIndexedFamilyIndex(
  flagRebuild(true, mkWrap(true, mkOn(3)))) == 1

echo "indexed-family dependent motives ok"
