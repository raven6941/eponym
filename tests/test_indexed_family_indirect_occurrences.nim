## Indirect (alias) occurrences of indexed family members
## (#581 Gate 3 remainder): a constructor field headed by a
## defined type alias -- parameterized (`OptOf (Tree n)`),
## higher-order (`FromNat (Tree n)` = `Nat -> Tree n`),
## identity (`IdOf (Tree n)`), chained (`WrapOpt` unfolding
## through `OptOf`), nested inside a container
## (`Option (ListOf (Tree n))`), or imported from another
## file -- unfolds at data-declaration time to the direct /
## container / higher-order occurrence it denotes, for single
## families and mutual groups alike. A negative alias
## (`NegOf A = A -> Nat`) unfolds to a Pi domain mentioning
## the family and rejects as not strictly positive; a user
## datatype wrapping the member (`Wrap (Tree n)`, nested
## inductive) admits as a positive uniform-parameter
## wrapper (test_indexed_family_nested_inductive_occurrences.nim). A container of a
## higher-order occurrence (`Option (Nat -> Tree n)`) admits
## (test_indexed_family_container_ho_occurrences.nim).
## Wrong-index leaves reject at the typed and direct
## boundaries exactly as for the unfolded spelling.
import std/options
import std/strutils
import ../src/eponym/elab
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
  import "fixtures/runtime_indirect_occurrences.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkOpt(n: Nat, p: Option[Tree[n]]): Tree[suc(n)] = tOpt(n, p)
  proc mkChain(n: Nat, p: Option[Tree[n]]): Tree[suc(n)] =
    tChain(n, p)
  proc mkNested(n: Nat, p: Option[List[Tree[n]]]): Tree[suc(n)] =
    tNested(n, p)
  proc mkFun(n: Nat, k: Nat -> Tree[n]): Tree[suc(n)] = tFun(n, k)
  proc mkId(n: Nat, p: Tree[n]): Tree[suc(n)] = tId(n, p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
             suc(zero),
             lam(n: Nat) => lam(p: Option (Tree n)) =>
               lam(ih: Option (Sig(q: Tree n, Nat))) =>
                 optionElim[Sig(q: Tree n, Nat),
                   lam(x: Option (Sig(q: Tree n, Nat))) => Nat,
                   suc(zero),
                   lam(q: Sig(q: Tree n, Nat)) => suc(snd(q)),
                   ih],
             lam(n: Nat) => lam(p: Option (Tree n)) =>
               lam(ih: Option (Sig(q: Tree n, Nat))) =>
                 optionElim[Sig(q: Tree n, Nat),
                   lam(x: Option (Sig(q: Tree n, Nat))) => Nat,
                   suc(zero),
                   lam(q: Sig(q: Tree n, Nat)) => suc(snd(q)),
                   ih],
             lam(n: Nat) => lam(p: Option (List (Tree n))) =>
               lam(ih: Option (Sig(xs: List (Tree n),
                     List (Sig(q: Tree n, Nat))))) =>
                 optionElim[Sig(xs: List (Tree n),
                       List (Sig(q: Tree n, Nat))),
                   lam(x: Option (Sig(xs: List (Tree n),
                         List (Sig(q: Tree n, Nat))))) => Nat,
                   suc(zero),
                   lam(pkg: Sig(xs: List (Tree n),
                         List (Sig(q: Tree n, Nat)))) =>
                     listElim[Sig(q: Tree n, Nat),
                       lam(ys: List (Sig(q: Tree n, Nat))) =>
                         Nat](
                       suc(zero),
                       lam(q: Sig(q: Tree n, Nat)) =>
                         lam(tail: List (Sig(q: Tree n, Nat))) =>
                         lam(acc: Nat) => add(snd(q), acc),
                       snd(pkg)),
                   ih],
             lam(n: Nat) => lam(k: Nat -> Tree n) =>
               lam(ih: Nat -> Nat) => suc(ih(zero)),
             lam(n: Nat) => lam(p: Tree n) =>
               lam(ih: Nat) => suc(ih),
             n, t)
  proc mkExprLeaf(): Expr[zero] = eLeaf
  proc mkPatLeaf(): Pattern[zero] = pLeaf
  proc mkExprOpt(n: Nat, p: Option[Pattern[n]]): Expr[suc(n)] =
    eOpt(n, p)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e

let leaf = mkLeaf()
doAssert count(1, mkOpt(0, some(leaf))) == 2
doAssert count(1, mkOpt(0, none(typeof(leaf)))) == 1
doAssert count(1, mkChain(0, some(leaf))) == 2
doAssert count(1, mkNested(0, some(@[leaf, leaf]))) == 3
doAssert count(1, mkFun(0, proc(x: int): typeof(leaf) = leaf)) == 2
doAssert count(1, mkId(0, leaf)) == 2
doAssert count(2, passTree(2, mkOpt(1, some(mkId(0, leaf))))) == 3
doAssert eponymCompiledRepr_count(1, mkChain(0, some(leaf))) == 2

let patLeaf = mkPatLeaf()
discard passExpr(1, mkExprOpt(0, some(patLeaf)))
discard eponymCompiledRepr_passExpr(mkExprOpt(0, some(patLeaf)))

# Wrong-index leaf inside an alias field rejects at both
# boundaries: built at index 2, outer node re-indexed to 1.
let wrong = mkOpt(1, some(mkId(0, leaf)))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index alias leaf (typed pass)",
  proc() = discard passTree(1, wrong))
expectReject("wrong-index alias leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrong))
expectReject("wrong-index alias leaf (typed fold)",
  proc() = discard count(1, wrong))
expectReject("wrong-index alias leaf (direct fold)",
  proc() = discard eponymCompiledRepr_count(1, wrong))

# Elaborator: alias forms, container-of-higher-order, and
# nested user datatype admit; negative alias rejects by name.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Option, [A: Univ], Univ) where
| none : Option A
| some (value : A) : Option A
data(List, [A: Univ], Univ) where
| nil : List A
| cons (x : A) (xs : List A) : List A
proc OptOf (A : Univ) : Univ = Option A
proc FromNat (A : Univ) : Univ = Nat -> A
proc NegOf (A : Univ) : Univ = A -> Nat
"""
proc accepts(src: string): bool =
  try:
    discard elabCheck(prelude & src)
    true
  except ElabError:
    false
proc rejects(src, fragment: string): bool =
  try:
    discard elabCheck(prelude & src)
    false
  except ElabError as e:
    fragment in e.msg

doAssert accepts("""
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tOpt (n : Nat) (p : OptOf (Tree n)) : Tree (suc n)
| tFun (n : Nat) (k : FromNat (Tree n)) : Tree (suc n)
""")
doAssert accepts("""
mutual
data(Expr, Nat -> Univ) where
| eLeaf : Expr zero
| eOpt (n : Nat) (p : OptOf (Pattern n)) : Expr (suc n)
data(Pattern, Nat -> Univ) where
| pLeaf : Pattern zero
| pExpr (n : Nat) (e : Expr n) : Pattern (suc n)
""")
doAssert rejects("""
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (k : NegOf (Tree n)) : Tree (suc n)
""", "not strictly positive")
doAssert accepts("""
data(Wrap, [A: Univ], Univ) where
| wrap (x : A) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""")
doAssert accepts("""
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tOptFun (n : Nat) (p : Option (Nat -> Tree n)) : Tree (suc n)
""")

echo "indirect occurrences ok"
