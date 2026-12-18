## Wrapper parameter under Vec layers (#581 Gate 3
## remainder): `Vec A m` with the length mentioning an
## earlier constructor field, a member-first Sigma, deep
## `Option (Vec A 2)`, and a recursive `Vec (Wrap A) m`
## inside a nested-inductive wrapper admit; boundary
## validation checks Vec lengths against the wrapper node's
## stored scalar arguments and walks leaves at the
## descriptor expected index, and the induction hypothesis
## maps Vec elements to packages. Separate file: lib/vec.ep
## and lib/list.ep both declare nil/cons.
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
  import "fixtures/runtime_nested_inductive_wrapper_vec_containers.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(WrapV)
  runtimeIndexedFamily(TreeV)
  requireCompiled()
  proc mkLeaf(): TreeV[zero] = tvLeaf
  proc mkWVec(n: Nat, m: Nat, xs: Vec[TreeV[n], m]):
      WrapV[TreeV[n]] = wvVec[TreeV[n]](m, xs)
  proc mkWSigF(n: Nat, p: Sig(x: TreeV[n], Bool)):
      WrapV[TreeV[n]] = wvSigF[TreeV[n]](p)
  proc mkWDeep(n: Nat, x: Option[Vec[TreeV[n], suc(suc(zero))]]):
      WrapV[TreeV[n]] = wvDeep[TreeV[n]](x)
  proc mkWSome(n: Nat, x: TreeV[n]): WrapV[TreeV[n]] =
    wvSome[TreeV[n]](x)
  proc mkWRecVec(n: Nat, m: Nat, xs: Vec[WrapV[TreeV[n]], m]):
      WrapV[TreeV[n]] = wvRecVec[TreeV[n]](m, xs)
  proc mkWrap(n: Nat, p: WrapV[TreeV[n]]): TreeV[suc(n)] =
    tvWrap(n, p)
  proc passTree(n: Nat, t: TreeV[n]): TreeV[n] = t

let leaf = mkLeaf()
discard passTree(1, mkWrap(0, mkWVec(0, 2, @[leaf, leaf])))
discard passTree(1, mkWrap(0, mkWSigF(0, (leaf, true))))
discard passTree(1, mkWrap(0, mkWDeep(0, some(@[leaf, leaf]))))
discard passTree(1,
  mkWrap(0, mkWRecVec(0, 1, @[mkWSome(0, leaf)])))
discard eponymCompiledRepr_passTree(
  mkWrap(0, mkWRecVec(0, 1, @[mkWSome(0, leaf)])))

# Wrong-index leaf inside a Vec member container rejects at
# both boundaries.
let wrong = mkWrap(1,
  mkWVec(1, 1, @[mkWrap(0, mkWSome(0, leaf))]))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index Vec member leaf (typed pass)",
  proc() = discard passTree(1, wrong))
expectReject("wrong-index Vec member leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrong))

echo "wrapper Vec container positions ok"
