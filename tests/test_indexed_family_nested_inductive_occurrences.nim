## Nested-inductive user datatype occurrences (#581 Gate 3
## remainder): a constructor field `Wrap (Tree n)` where
## `Wrap` is a previously declared positive uniform-parameter
## datatype with one Univ parameter -- member fields (the
## parameter itself), uniform recursive fields (`Wrap A`),
## and scalar payload fields -- admits for single families
## and mutual groups, as the outermost layer, under a
## container (`Option (Wrap (Tree n))`), and over a container
## (`Wrap (Option (Tree n))`). The descriptor recurses
## through the wrapper constructors, boundary validation
## walks the wrapped member at the descriptor expected
## index, and the induction hypothesis maps the wrapper over
## existential packages. A wrapper parameter in a Pi codomain
## (`Nat -> A`) admits; under a container-of-higher-order
## occurrence or non-uniformly it stays rejected by name. Wrong-index wrapped leaves reject
## at the typed and direct boundaries.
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
  import "fixtures/runtime_nested_inductive_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkWSome(n: Nat, x: Tree[n]): Wrap[Tree[n]] = wSome[Tree[n]](x)
  proc mkWPair(n: Nat, x: Tree[n], y: Tree[n]): Wrap[Tree[n]] =
    wPair[Tree[n]](x, y)
  proc mkWNest(n: Nat, w: Wrap[Tree[n]]): Wrap[Tree[n]] = wNest[Tree[n]](w)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] = tWrap(n, p)
  proc mkOptWrap(n: Nat, p: Option[Wrap[Tree[n]]]): Tree[suc(n)] =
    tOptWrap(n, p)
  proc mkWrapOpt(n: Nat, p: Wrap[Option[Tree[n]]]): Tree[suc(n)] =
    tWrapOpt(n, p)
  proc mkWrapOptSome(n: Nat, x: Tree[n]):
      Wrap[Option[Tree[n]]] = wSome[Option[Tree[n]]](some[Tree[n]](x))
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc mkExprLeaf(): Expr[zero] = eLeaf
  proc mkPatLeaf(): Pattern[zero] = pLeaf
  proc mkExprWrap(n: Nat, p: Wrap[Pattern[n]]): Expr[suc(n)] =
    eWrap(n, p)
  proc mkPatWSome(n: Nat, x: Pattern[n]): Wrap[Pattern[n]] =
    wSome[Pattern[n]](x)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e

let leaf = mkLeaf()
discard passTree(1, mkWrap(0, mkWPair(0, leaf, leaf)))
discard passTree(1, mkWrap(0, mkWNest(0, mkWSome(0, leaf))))
discard passTree(1, mkOptWrap(0, some(mkWSome(0, leaf))))
discard passTree(1, mkOptWrap(0, none(typeof(mkWSome(0, leaf)))))
discard passTree(1, mkWrapOpt(0, mkWrapOptSome(0, leaf)))
discard passTree(2,
  mkWrap(1, mkWSome(1, mkWrap(0, mkWSome(0, leaf)))))

let patLeaf = mkPatLeaf()
discard passExpr(1, mkExprWrap(0, mkPatWSome(0, patLeaf)))
discard eponymCompiledRepr_passExpr(
  mkExprWrap(0, mkPatWSome(0, patLeaf)))

# Wrong-index wrapped leaf rejects at both boundaries: built
# at index 2, outer node re-indexed to 1, so the wrapped
# member sits at index 1 where index 0 is expected.
let wrong = mkWrap(1, mkWSome(1, mkWrap(0, mkWSome(0, leaf))))
wrong.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index wrapped leaf (typed pass)",
  proc() = discard passTree(1, wrong))
expectReject("wrong-index wrapped leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrong))


# Elaborator: positive uniform wrapper admits (single and
# mutual), including the parameter under a container and in
# a Pi codomain; a parameter in a Pi domain or under a
# container-of-higher-order occurrence inside the wrapper
# rejects by name.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Option, [A: Univ], Univ) where
| none : Option A
| some (value : A) : Option A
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
data(Wrap, [A: Univ], Univ) where
| wEmpty : Wrap A
| wSome (x : A) : Wrap A
| wNest (w : Wrap A) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
| tOptWrap (n : Nat) (p : Option (Wrap (Tree n))) : Tree (suc n)
""")
doAssert accepts("""
data(Wrap, [A: Univ], Univ) where
| wSome (x : A) : Wrap A
mutual
data(Expr, Nat -> Univ) where
| eLeaf : Expr zero
| eWrap (n : Nat) (p : Wrap (Pattern n)) : Expr (suc n)
data(Pattern, Nat -> Univ) where
| pLeaf : Pattern zero
| pExpr (n : Nat) (e : Expr n) : Pattern (suc n)
""")
doAssert accepts("""
data(Wrap, [A: Univ], Univ) where
| wOpt (x : Option A) : Wrap A
| wRec (x : Option (Wrap A)) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""")
doAssert accepts("""
data(Wrap, [A: Univ], Univ) where
| wFun (f : Nat -> A) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""")
doAssert rejects("""
data(Wrap, [A: Univ], Univ) where
| wFun (f : Option (Nat -> A)) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""", "indirect occurrences are not supported")
doAssert rejects("""
data(Wrap, [A: Univ], Univ) where
| wFun (f : A -> Nat) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""", "indirect occurrences are not supported")
# Multi-parameter wrapper: exactly one member parameter
# admits (runtime evidence in
# test_indexed_family_nested_inductive_wrapper_multi_param).
doAssert accepts("""
data(Wrap, [A: Univ, B: Univ], Univ) where
| wSome (x : A) : Wrap A B
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n) Nat) : Tree (suc n)
""")

echo "nested inductive occurrences ok"
