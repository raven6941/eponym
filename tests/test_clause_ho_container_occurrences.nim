## Clause-style definitions over datatypes with higher-order,
## container, and wrapper recursive occurrences (#581 Gate 3
## remainder): clause compilation lowers to the eliminator, so the
## method IH binders take the eliminator's IH types (Pi-telescope
## motive for higher-order fields, container mapped over existential
## packages, Sigma motive at the member component) with the clause
## motive substituted. Recursive calls rewrite to IH applications:
## `f (k a...)` for a higher-order field, `f (snd s)` / `f (fst s)`
## for a Sigma field. A wrong-index node produced by a higher-order
## field rejects at the typed and direct boundaries, as through the
## eliminator form. Clause definitions over mutual-group families
## compile jointly from a `mutual` block with one def per member
## (test_clause_mutual_joint); a lone def over one member rejects
## by name (pinned in test_embedded_error_path).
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

# Higher-order occurrences: recursive clause calls on `k a...`.
eponymBlock:
  import "fixtures/runtime_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(treeSize, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tFun(m, k)], suc(treeSize(k(zero))))
    clause([tDep(k)], suc(treeSize(k(zero))))
    clause([tBool(b, k)], suc(treeSize(k(true))))
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkTree(n: Nat, k: Nat -> Tree[n]): Tree[suc(n)] = tFun(n, k)
  proc mkDep(k: Pi(m: Nat, Tree[m])): Tree[zero] = tDep(k)

let goodTree = mkTree(0, proc(x: int): auto = mkLeaf())
doAssert treeSize(1, goodTree) == 2
doAssert eponymCompiledRepr_treeSize(1, goodTree) == 2
doAssert treeSize(0, mkDep(proc(m: int): auto = mkLeaf())) == 2

# Wrong-index produced node rejects through typed and direct entries.
let badTree = mkTree(0, proc(x: int): auto =
  mkTree(0, proc(y: int): auto = mkLeaf()))
expectReject("wrong-index produced node (typed)",
  proc() = discard treeSize(1, badTree))
expectReject("wrong-index produced node (direct)",
  proc() = discard eponymCompiledRepr_treeSize(1, badTree))

# Container occurrences: Sigma fields recurse through the projection;
# Option/List fields take the package IH binder.
eponymBlock:
  import "fixtures/runtime_nested_containers_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(ctreeSize, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tOpt(m, o)], suc(suc(zero)))
    clause([tList(m, xs)], suc(suc(zero)))
    clause([tSig(s)], suc(ctreeSize(snd(s))))
    clause([tSigFirst(m, s)], suc(ctreeSize(fst(s))))
  proc mkCLeaf(): Tree[zero] = tLeaf
  proc mkCOpt(n: Nat, o: Option[Tree[n]]): Tree[n] = tOpt(n, o)
  proc mkCSig(s: Sig(m: Nat, Tree[m])): Tree[zero] = tSig(s)
  proc mkCSigFirst(n: Nat, s: Sig(p: Tree[n], Bool)): Tree[n] =
    tSigFirst(n, s)

doAssert ctreeSize(0, mkCLeaf()) == 1
doAssert ctreeSize(0, mkCOpt(0, some(mkCLeaf()))) == 2
doAssert ctreeSize(0, mkCSig((0, mkCLeaf()))) == 2
doAssert ctreeSize(0, mkCSigFirst(0, (mkCLeaf(), true))) == 2
doAssert eponymCompiledRepr_ctreeSize(0, mkCSig((0, mkCLeaf()))) == 2

# Wrapper (nested-inductive) occurrences take the wrapper IH binder.
eponymBlock:
  import "fixtures/runtime_nested_inductive_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(wtreeSize, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tWrap(m, p)], suc(suc(zero)))
    clause([tOptWrap(m, p)], suc(suc(zero)))
    clause([tWrapOpt(m, p)], suc(suc(zero)))
  proc mkWLeaf(): Tree[zero] = tLeaf
  proc mkWSome(n: Nat, x: Tree[n]): Wrap[Tree[n]] = wSome[Tree[n]](x)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] = tWrap(n, p)

doAssert wtreeSize(0, mkWLeaf()) == 1
doAssert wtreeSize(1, mkWrap(0, mkWSome(0, mkWLeaf()))) == 2

echo "test_clause_ho_container_occurrences: ok"
