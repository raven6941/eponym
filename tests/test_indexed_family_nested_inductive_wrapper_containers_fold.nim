## Wrapper parameter container fold (#581 Gate 3
## remainder): a fold through member/recursive container
## wrapper fields computes through the wrapper eliminator
## over existential packages, and a wrong-index leaf inside
## a member container rejects in the fold. Separate file:
## the combined block exceeds the macro VM iteration limit.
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
  import "fixtures/runtime_nested_inductive_wrapper_containers_fold.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(WrapF)
  runtimeIndexedFamily(TreeF)
  requireCompiled()
  proc mkLeaf(): TreeF[zero] = tfLeaf
  proc mkWOpt(n: Nat, x: Option[TreeF[n]]): WrapF[TreeF[n]] =
    wfOpt[TreeF[n]](x)
  proc mkWList(n: Nat, xs: List[TreeF[n]]): WrapF[TreeF[n]] =
    wfList[TreeF[n]](xs)
  proc mkWSome(n: Nat, x: TreeF[n]): WrapF[TreeF[n]] =
    wfSome[TreeF[n]](x)
  proc mkWRecOpt(n: Nat, x: Option[WrapF[TreeF[n]]]):
      WrapF[TreeF[n]] = wfRecOpt[TreeF[n]](x)
  proc mkWrap(n: Nat, p: WrapF[TreeF[n]]): TreeF[suc(n)] =
    tfWrap(n, p)
  proc count(n: Nat, t: TreeF[n]): Nat =
    treeFElim(lam(i: Nat) => lam(v: TreeF[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: WrapF (TreeF n)) =>
        lam(ih: WrapF (Sig(q: TreeF n, Nat))) =>
          wrapFElim[Sig(q: TreeF n, Nat),
            lam(w: WrapF (Sig(q: TreeF n, Nat))) => Nat,
            lam(q: Option[Sig(q: TreeF n, Nat)]) =>
              optionElim[Sig(q: TreeF n, Nat),
                lam(o: Option[Sig(q: TreeF n, Nat)]) => Nat,
                suc(zero),
                lam(q2: Sig(q: TreeF n, Nat)) => suc(snd(q2)),
                q],
            lam(qs: List[Sig(q: TreeF n, Nat)]) =>
              listElim[Sig(q: TreeF n, Nat),
                lam(xs: List[Sig(q: TreeF n, Nat)]) => Nat,
                suc(zero),
                lam(q2: Sig(q: TreeF n, Nat)) =>
                  lam(tl: List[Sig(q: TreeF n, Nat)]) =>
                    lam(acc: Nat) => add(snd(q2), acc),
                qs],
            lam(q: Option[WrapF[Sig(q: TreeF n, Nat)]]) =>
              lam(acc: Option[Sig(w: WrapF[Sig(q: TreeF n, Nat)],
                  Nat)]) =>
                optionElim[Sig(w: WrapF[Sig(q: TreeF n, Nat)],
                    Nat),
                  lam(o: Option[Sig(w: WrapF[Sig(q: TreeF n,
                      Nat)], Nat)]) => Nat,
                  suc(zero),
                  lam(a: Sig(w: WrapF[Sig(q: TreeF n, Nat)],
                      Nat)) => suc(snd(a)),
                  acc],
            lam(q: Sig(q: TreeF n, Nat)) => suc(snd(q)),
            ih],
      n, t)

let leaf = mkLeaf()
doAssert count(1, mkWrap(0, mkWOpt(0, some(leaf)))) == 2
doAssert count(1, mkWrap(0, mkWList(0, @[leaf, leaf]))) == 3
doAssert count(1,
  mkWrap(0, mkWRecOpt(0, some(mkWSome(0, leaf))))) == 3

let wrong = mkWrap(1,
  mkWOpt(1, some(mkWrap(0, mkWSome(0, leaf)))))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index member-container leaf (fold)",
  proc() = discard count(1, wrong))

echo "wrapper container fold ok"
