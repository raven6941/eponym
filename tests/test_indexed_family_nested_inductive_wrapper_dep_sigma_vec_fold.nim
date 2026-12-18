## Dependent-Sigma member Vec wrapper fold (#581 Gate 3
## remainder): a fold through dependent-Sigma member,
## recursive, deep-Option, and multi-Sigma wrapper fields
## computes through the wrapper eliminator over existential
## packages; a forged Vec length and a wrong-index leaf
## reject in the fold. Separate file: the combined block
## exceeds the macro VM iteration limit.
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
  import "fixtures/runtime_nested_inductive_wrapper_dep_sigma_vec.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapD)
  runtimeIndexedFamily(TreeD)
  requireCompiled()
  proc mkLeaf(): TreeD[zero] = tdLeaf
  proc mkWDepSig(n: Nat, s: Sig(m: Nat, Vec[TreeD[n], m])):
      WrapD[TreeD[n]] = wdDepSig[TreeD[n]](s)
  proc mkWDepRec(n: Nat,
      s: Sig(m: Nat, Vec[WrapD[TreeD[n]], m])):
      WrapD[TreeD[n]] = wdDepRec[TreeD[n]](s)
  proc mkWSome(n: Nat, x: TreeD[n]): WrapD[TreeD[n]] =
    wdSome[TreeD[n]](x)
  proc mkWrap(n: Nat, p: WrapD[TreeD[n]]): TreeD[suc(n)] =
    tdWrap(n, p)
  proc count(n: Nat, t: TreeD[n]): Nat =
    treeDElim(lam(i: Nat) => lam(v: TreeD[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: WrapD (TreeD n)) =>
        lam(ih: WrapD (Sig(q: TreeD n, Nat))) =>
          wrapDElim[Sig(q: TreeD n, Nat),
            lam(w: WrapD (Sig(q: TreeD n, Nat))) => Nat,
            lam(s: Sig(m: Nat,
                Vec[Sig(q: TreeD n, Nat), m])) =>
              vecElim[Sig(q: TreeD n, Nat),
                lam(i: Nat) =>
                  lam(v: Vec[Sig(q: TreeD n, Nat), i]) => Nat,
                suc(zero),
                lam(i: Nat) => lam(q: Sig(q: TreeD n, Nat)) =>
                  lam(tl: Vec[Sig(q: TreeD n, Nat), i]) =>
                    lam(acc: Nat) => add(snd(q), acc),
                fst(s), snd(s)],
            lam(s: Sig(m: Nat,
                Vec[WrapD[Sig(q: TreeD n, Nat)], m])) =>
              lam(acc: Vec[Sig(w: WrapD[Sig(q: TreeD n, Nat)],
                    Nat), fst(s)]) => suc(fst(s)),
            lam(x: Option[Sig(m: Nat,
                Vec[Sig(q: TreeD n, Nat), m])]) =>
              optionElim[Sig(m: Nat,
                  Vec[Sig(q: TreeD n, Nat), m]),
                lam(o: Option[Sig(m: Nat,
                    Vec[Sig(q: TreeD n, Nat), m])]) => Nat,
                suc(zero),
                lam(s: Sig(m: Nat,
                    Vec[Sig(q: TreeD n, Nat), m])) =>
                  suc(fst(s)),
                x],
            lam(s: Sig(m: Nat, Sig(k: Nat,
                Vec[Sig(q: TreeD n, Nat), add(m, k)]))) =>
              suc(add(fst(s), fst(snd(s)))),
            lam(q: Sig(q: TreeD n, Nat)) => suc(snd(q)),
            ih],
      n, t)

let leaf = mkLeaf()
doAssert count(1, mkWrap(0, mkWDepSig(0, (2, @[leaf, leaf])))) == 3
doAssert count(1,
  mkWrap(0, mkWDepRec(0, (2, @[mkWSome(0, leaf),
    mkWSome(0, leaf)])))) == 3
doAssert eponymCompiledRepr_count(1,
  mkWrap(0, mkWDepSig(0, (1, @[leaf])))) == 2

# Forged Vec length rejects in the fold.
let forgedNode = mkWDepSig(0, (2, @[leaf, leaf]))
let forged = mkWrap(0, forgedNode)
var forgedPayload = runtimeIndexedFamilyPayload(forgedNode)
forgedPayload.a.field0 = (3, forgedPayload.a.field0[1])
testSetRuntimeIndexedFamilyPayload(forgedNode, forgedPayload)
expectReject("wrong-length dep-Sigma Vec (fold)",
  proc() = discard count(1, forged))

# Wrong-index leaf rejects in the fold.
let wrongLeaf = mkWrap(0, mkWSome(0, mkLeaf()))
let wrong = mkWrap(1, mkWDepSig(1, (1, @[wrongLeaf])))
wrongLeaf.testSetRuntimeIndexedFamilyIndex(0)
expectReject("wrong-index dep-Sigma leaf (fold)",
  proc() = discard count(2, wrong))

echo "wrapper dependent-Sigma Vec fold ok"
