## Higher-order recursive occurrences in mutual groups and single
## families (#581 Gate 3 missing plumbing): a constructor field
## `Pi tele. Target index` with Nat/Bool telescope domains admits
## at elaboration (parity with the single-family form) and at
## runtime. The node layout stores a type-erased closure; the
## method field and the induction hypothesis wrap it, validating
## the produced node's family and index per invocation, so a
## wrong-index or wrong-family produced node rejects when checked
## code consumes it through either the typed or the direct entry.
## Nested container occurrences (Option/List/Sigma of a member)
## and negative higher-order occurrences stay rejected by name.
import std/strutils
import eponym_mac
import eponym_embed
import ../src/eponym/elab

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

eponymBlock:
  import "fixtures/runtime_mutual_ho_occurrences.ep"
  import "fixtures/runtime_ho_tree.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Expr[zero] = eLeaf
  proc mkPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkFun(n: Nat, k: Nat -> Pattern[n]): Expr[n] = eFun(n, k)
  proc mkDep(k: Pi(m: Nat, Pattern[m])): Expr[zero] = eDep(k)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc count(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
             lam(i: Nat) => lam(v: Pattern[i]) => Nat,
             zero,
             lam(n: Nat) => lam(k: Nat -> Pattern[n]) =>
               lam(ih: Nat -> Nat) => suc(ih(zero)),
             lam(k: Pi(m: Nat, Pattern[m])) =>
               lam(ih: Pi(m: Nat, Nat)) => suc(ih(zero)),
             lam(n: Nat) => lam(e: Expr[n]) => lam(ih: Nat) => suc(ih),
             n, e)
  proc countViaField(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
             lam(i: Nat) => lam(v: Pattern[i]) => Nat,
             zero,
             lam(n: Nat) => lam(k: Nat -> Pattern[n]) =>
               lam(ih: Nat -> Nat) =>
                 patternElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
                   lam(i: Nat) => lam(v: Pattern[i]) => Nat,
                   zero,
                   lam(n: Nat) => lam(k: Nat -> Pattern[n]) =>
                     lam(ih: Nat -> Nat) => suc(ih(zero)),
                   lam(k: Pi(m: Nat, Pattern[m])) =>
                     lam(ih: Pi(m: Nat, Nat)) => suc(ih(zero)),
                   lam(n: Nat) => lam(e: Expr[n]) =>
                     lam(ih: Nat) => suc(ih),
                   n, k(zero)),
             lam(k: Pi(m: Nat, Pattern[m])) =>
               lam(ih: Pi(m: Nat, Nat)) => suc(ih(zero)),
             lam(n: Nat) => lam(e: Expr[n]) => lam(ih: Nat) => suc(ih),
             n, e)
  proc mkTreeLeaf(): Tree[zero] = tLeaf
  proc mkTree(n: Nat, k: Nat -> Tree[n]): Tree[suc(n)] = tFun(n, k)
  proc mkTreeDep(k: Pi(m: Nat, Tree[m])): Tree[zero] = tDep(k)
  proc treeCount(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat, zero,
      lam(n: Nat) => lam(k: Nat -> Tree[n]) =>
        lam(ih: Nat -> Nat) => suc(ih(zero)),
      lam(k: Pi(m: Nat, Tree[m])) =>
        lam(ih: Pi(m: Nat, Nat)) => suc(ih(zero)),
      lam(b: Bool) => lam(k: Bool -> Tree[zero]) =>
        lam(ih: Bool -> Nat) => suc(ih(true)),
      n, t)

eponymBlock:
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc mkGALeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkGAFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)
  proc gaCount(a: GA[Nat, zero]): Nat =
    gAElim[Nat, lam(i: Nat) => lam(v: GA[Nat, i]) => Nat,
           lam(i: Nat) => lam(v: GB[Nat, i]) => Nat,
           zero,
           lam(n: Nat) => lam(x: Nat) => lam(k: Nat -> GB[Nat, n]) =>
             lam(ih: Nat -> Nat) => suc(ih(zero)),
           lam(n: Nat) => lam(a: GA[Nat, n]) => lam(ih: Nat) => suc(ih),
           zero, a]

let good = mkFun(0, proc(x: int): auto = mkPat(0, mkLeaf()))
doAssert count(0, good) == 2
doAssert count(0, passExpr(0, good)) == 2
doAssert countViaField(0, good) == 1
doAssert eponymCompiledRepr_count(0, good) == 2
doAssert count(0, mkDep(proc(m: int): auto = mkPat(0, mkLeaf()))) == 2
doAssert treeCount(1, mkTree(0, proc(x: int): auto = mkTreeLeaf())) == 1
doAssert treeCount(0, mkTreeDep(proc(m: int): auto = mkTreeLeaf())) == 1
doAssert gaCount(mkGAFun(7, proc(x: int): auto =
  mkGB(0, mkGAFun(1, proc(y: int): auto =
    mkGB(0, mkGALeaf()))))) >= 1

# Wrong-index produced node rejects through typed and direct entries.
let badIndex = mkFun(0, proc(x: int): auto =
  mkPat(1, mkFun(1, proc(y: int): auto = mkPat(1, mkLeaf()))))
expectReject("wrong-index produced node (typed)",
  proc() = discard count(0, badIndex))
expectReject("wrong-index produced node (field)",
  proc() = discard countViaField(0, badIndex))
expectReject("wrong-index produced node (direct)",
  proc() = discard eponymCompiledRepr_count(0, badIndex))
expectReject("wrong-index produced node (pass then count)",
  proc() = discard count(0, passExpr(0, badIndex)))

# Wrong-family produced node rejects: mutate the produced node's
# family tag, then consume it through the IH.
let produced = mkPat(0, mkLeaf())
produced.testSetRuntimeIndexedFamilyFamilyTag(0)
let badFamily = mkFun(0, proc(x: int): auto = produced)
expectReject("wrong-family produced node",
  proc() = discard count(0, badFamily))
produced.testSetRuntimeIndexedFamilyFamilyTag(1)

# Elaborator: nested container and negative occurrences stay rejected.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Option, Univ -> Univ) where
| none (A : Univ) : Option A
| some (A : Univ) (x : A) : Option A
data(List, Univ -> Univ) where
| nil (A : Univ) : List A
| cons (A : Univ) (x : A) (xs : List A) : List A
"""
proc rejects(src, fragment: string): bool =
  try:
    discard elabCheck(prelude & src)
    false
  except ElabError as e:
    fragment in e.msg

doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eOpt (n : Nat) (p : Option (Pattern n)) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "nested, higher-order, or unsupported family occurrence")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eList (n : Nat) (ps : List (Pattern n)) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "nested, higher-order, or unsupported family occurrence")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| ePair (n : Nat) (p : Sig(m: Nat, Pattern m)) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "nested, higher-order, or unsupported family occurrence")
doAssert rejects("""
mutual
data(Expr, Nat -> Univ) where
| eBad (n : Nat) (k : Pattern n -> Expr n) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
""", "not strictly positive")

echo "test_indexed_family_mutual_ho_occurrences: passed"
