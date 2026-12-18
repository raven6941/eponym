## Nested-inductive wrapper Mat payload (#581 Gate 3
## remainder): a wrapper carrying a Mat payload beside the
## member field admits, and forged Mat dimensions reject at
## the typed and direct boundaries. Separate file: the
## payload suite's block is at the macro VM iteration limit.
import eponym_mac
import eponym_embed

type Matrix = seq[seq[int]]

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_mat_payload.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeType(Mat, Matrix)
  runtimeOption(Option)
  runtimeVector(Vec)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkWMat(n: Nat, m: Mat[suc(zero), suc(suc(zero))],
      x: Tree[n]): Wrap[Tree[n]] = wMat[Tree[n]](m, x)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(n, p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t

let leaf = mkLeaf()
let w = mkWMat(0, @[@[1, 2]], leaf)
let t = mkWrap(0, w)
discard passTree(1, t)
discard eponymCompiledRepr_passTree(t)
var payload = runtimeIndexedFamilyPayload(w)
payload.field0[0].setLen(1)
testSetRuntimeIndexedFamilyPayload(w, payload)
expectReject("wrong Mat payload dimensions (typed)",
  proc() = discard passTree(1, t))
expectReject("wrong Mat payload dimensions (direct)",
  proc() = discard eponymCompiledRepr_passTree(t))

echo "nested inductive wrapper Mat payload ok"
