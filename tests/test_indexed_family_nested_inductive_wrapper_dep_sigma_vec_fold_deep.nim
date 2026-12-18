## Dependent-Sigma deep/multi wrapper fold (#581 Gate 3
## remainder): a fold through deep-Option and multi-Sigma
## dependent wrapper fields computes through the wrapper
## eliminator; a forged deep Vec length rejects in the
## fold. Separate file: the combined block exceeds the
## macro VM iteration limit.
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
  proc mkWDepDeep(n: Nat,
      x: Option[Sig(m: Nat, Vec[TreeD[n], m])]):
      WrapD[TreeD[n]] = wdDepDeep[TreeD[n]](x)
  proc mkWDepMulti(n: Nat,
      s: Sig(m: Nat, Sig(k: Nat, Vec[TreeD[n], add(m, k)]))):
      WrapD[TreeD[n]] = wdDepMulti[TreeD[n]](s)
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
                Vec[Sig(q: TreeD n, Nat), m])) => suc(fst(s)),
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
doAssert count(1, mkWrap(0,
  mkWDepDeep(0, some((2, @[leaf, leaf]))))) == 3
doAssert count(1, mkWrap(0, mkWDepDeep(0, none(
  (int, seq[typeof(leaf)]))))) == 1
doAssert count(1, mkWrap(0,
  mkWDepMulti(0, (1, (2, @[leaf, leaf, leaf]))))) == 4
doAssert eponymCompiledRepr_count(1,
  mkWrap(0, mkWDepMulti(0, (0, (1, @[leaf]))))) == 2

# Forged deep Vec length rejects in the fold.
let forgedNode = mkWDepDeep(0, some((2, @[leaf, leaf])))
let forged = mkWrap(0, forgedNode)
var forgedPayload = runtimeIndexedFamilyPayload(forgedNode)
forgedPayload.b.b.a.field0 =
  some((1, forgedPayload.b.b.a.field0.get[1]))
testSetRuntimeIndexedFamilyPayload(forgedNode, forgedPayload)
expectReject("wrong-length deep dep-Sigma Vec (fold)",
  proc() = discard count(1, forged))

echo "wrapper dependent-Sigma deep/multi fold ok"
