## Explicit-index clause spelling (#581 Gate 3 remainder):
## `Pi(n: Nat, Tree[n] -> Nat)` with wildcard/variable patterns on
## the index binder lowers exactly like the implicit-index form
## `Pi({n: Nat}, Tree[n] -> Nat)` -- the data argument is the
## scrutinee, the index (and parameter) binders are an explicit
## prefix, and recursive calls carry the prefix arguments, which
## rewrite away at the induction hypothesis. Previously the index
## was taken as the scrutinee, the tree split inside its methods,
## and codegen rejected the resulting eliminator over-application.
## A wrong-index node produced by a higher-order field rejects at
## the typed and direct boundaries, as through the implicit form.
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

# Higher-order occurrences, explicit index.
eponymBlock:
  import "fixtures/runtime_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(treeSize, Pi(n: Nat, Tree[n] -> Nat)):
    clause([_, tLeaf], suc(zero))
    clause([_, tFun(m, k)], suc(treeSize(m, k(zero))))
    clause([_, tDep(k)], suc(treeSize(zero, k(zero))))
    clause([_, tBool(b, k)], suc(treeSize(zero, k(true))))
  # Renamed prefix variable pattern aliases the index binder.
  def(treeIndex, Pi(n: Nat, Tree[n] -> Nat)):
    clause([q, tLeaf], q)
    clause([q, tFun(m, k)], q)
    clause([q, tDep(k)], q)
    clause([q, tBool(b, k)], q)
  # Identity prefix pattern plus a rest argument.
  def(treeDepth, Pi(n: Nat, Tree[n] -> Nat -> Nat)):
    clause([n, tLeaf, acc], suc(acc))
    clause([n, tFun(m, k), acc], treeDepth(m, k(zero), suc(acc)))
    clause([n, tDep(k), acc], treeDepth(zero, k(zero), suc(acc)))
    clause([n, tBool(b, k), acc], treeDepth(zero, k(true), suc(acc)))
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkTree(n: Nat, k: Nat -> Tree[n]): Tree[suc(n)] = tFun(n, k)
  proc mkDep(k: Pi(m: Nat, Tree[m])): Tree[zero] = tDep(k)

let goodTree = mkTree(0, proc(x: int): auto = mkLeaf())
doAssert treeSize(1, goodTree) == 2
doAssert eponymCompiledRepr_treeSize(1, goodTree) == 2
doAssert treeSize(0, mkDep(proc(m: int): auto = mkLeaf())) == 2
doAssert treeIndex(1, goodTree) == 1
doAssert treeIndex(0, mkLeaf()) == 0
doAssert treeDepth(1, goodTree, 10) == 12
doAssert eponymCompiledRepr_treeDepth(1, goodTree, 10) == 12

# Wrong-index produced node rejects through typed and direct entries.
let badTree = mkTree(0, proc(x: int): auto =
  mkTree(0, proc(y: int): auto = mkLeaf()))
expectReject("wrong-index produced node (typed)",
  proc() = discard treeSize(1, badTree))
expectReject("wrong-index produced node (direct)",
  proc() = discard eponymCompiledRepr_treeSize(1, badTree))

# Explicit parameter and index prefix (standalone .ep def,
# imported and run through the boundary).
eponymBlock:
  import "fixtures/clause_explicit_param.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(PTree)
  requireCompiled()
  proc mkPLeaf(): PTree[Nat, zero] = pLeaf[Nat]
  proc pSize(n: Nat, t: PTree[Nat, n]): Nat = pTreeSize(Nat, n, t)
  proc mkPTree(n: Nat, x: Nat,
               k: Nat -> PTree[Nat, n]): PTree[Nat, suc(n)] =
    pFun[Nat](n, x, k)

let goodP = mkPTree(0, 7, proc(x: int): auto = mkPLeaf())
doAssert pSize(1, goodP) == 2
doAssert eponymCompiledRepr_pSize(1, goodP) == 2

# Joint mutual clause defs with explicit indices: cross-family
# recursive calls carry the target def's index prefix.
eponymBlock:
  import "fixtures/runtime_mutual_ho_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(hoExprSize, Pi(n: Nat, Expr[n] -> Nat)):
      clause([_, eLeaf], suc(zero))
      clause([_, eFun(m, k)], suc(hoPatternSize(m, k(zero))))
      clause([_, eDep(k)], suc(hoPatternSize(zero, k(zero))))
    def(hoPatternSize, Pi(n: Nat, Pattern[n] -> Nat)):
      clause([_, pExpr(m, e)], suc(hoExprSize(m, e)))
  proc mkHoLeaf(): Expr[zero] = eLeaf
  proc mkHoPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkHoFun(n: Nat, k: Nat -> Pattern[n]): Expr[n] = eFun(n, k)

let goodHo = mkHoFun(0, proc(x: int): auto = mkHoPat(0, mkHoLeaf()))
doAssert hoExprSize(0, goodHo) == 3
doAssert eponymCompiledRepr_hoExprSize(0, goodHo) == 3
doAssert hoPatternSize(0, mkHoPat(0, mkHoLeaf())) == 2

# Standalone .ep explicit-index clause def, imported and run
# through the boundary.
eponymBlock:
  import "fixtures/clause_explicit_index.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamily(ETree)
  requireCompiled()
  proc mkELeaf(): ETree[zero] = eLeaf
  proc mkETree(n: Nat, k: Nat -> ETree[n]): ETree[suc(n)] = eFun(n, k)
  proc eSize(n: Nat, t: ETree[n]): Nat = eTreeSize(n, t)

let goodE = mkETree(0, proc(x: int): auto = mkELeaf())
doAssert eSize(1, goodE) == 2
doAssert eponymCompiledRepr_eSize(1, goodE) == 2

echo "test_clause_explicit_index: ok"
