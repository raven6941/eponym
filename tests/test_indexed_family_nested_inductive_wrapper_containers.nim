## Wrapper parameter positions (#581 Gate 3 remainder): the
## parameter under Option/List/Sigma container layers inside
## a nested-inductive wrapper (`Option A`, `List A`,
## `Sig(m: Nat, A)`, deep `Option (List A)`) and a uniform
## recursive occurrence under those layers (`Option (Wrap
## A)`, `List (Wrap A)`) admit for single families and
## mutual groups. Boundary validation walks member-container
## leaves at the descriptor expected index and recursive-
## container wrapper nodes recursively; the induction
## hypothesis maps member elements to packages and recursive
## containers through the wrapper map. A parameter in a Pi
## domain inside the wrapper still rejects by name; in a Pi
## codomain (`Nat -> A`) it admits. Wrong-index leaves reject at typed and direct
## boundaries.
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
  import "fixtures/runtime_nested_inductive_wrapper_containers.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(WrapC)
  runtimeIndexedFamily(TreeC)
  requireCompiled()
  proc mkLeaf(): TreeC[zero] = tcLeaf
  proc mkWOpt(n: Nat, x: Option[TreeC[n]]): WrapC[TreeC[n]] =
    wcOpt[TreeC[n]](x)
  proc mkWList(n: Nat, xs: List[TreeC[n]]): WrapC[TreeC[n]] =
    wcList[TreeC[n]](xs)
  proc mkWSig(n: Nat, p: Sig(m: Nat, TreeC[n])): WrapC[TreeC[n]] =
    wcSig[TreeC[n]](p)
  proc mkWDeep(n: Nat, x: Option[List[TreeC[n]]]): WrapC[TreeC[n]] =
    wcDeep[TreeC[n]](x)
  proc mkWSome(n: Nat, x: TreeC[n]): WrapC[TreeC[n]] =
    wcSome[TreeC[n]](x)
  proc mkWRecOpt(n: Nat, x: Option[WrapC[TreeC[n]]]):
      WrapC[TreeC[n]] = wcRecOpt[TreeC[n]](x)
  proc mkWRecList(n: Nat, xs: List[WrapC[TreeC[n]]]):
      WrapC[TreeC[n]] = wcRecList[TreeC[n]](xs)
  proc mkWrap(n: Nat, p: WrapC[TreeC[n]]): TreeC[suc(n)] =
    tcWrap(n, p)
  proc passTree(n: Nat, t: TreeC[n]): TreeC[n] = t

let leaf = mkLeaf()
discard passTree(1, mkWrap(0, mkWOpt(0, some(leaf))))
discard passTree(1, mkWrap(0, mkWList(0, @[leaf, leaf])))
discard passTree(1, mkWrap(0, mkWSig(0, (3, leaf))))
discard passTree(1, mkWrap(0, mkWDeep(0, some(@[leaf]))))
discard passTree(1,
  mkWrap(0, mkWRecOpt(0, some(mkWSome(0, leaf)))))
discard passTree(1,
  mkWrap(0, mkWRecList(0, @[mkWSome(0, leaf)])))
discard eponymCompiledRepr_passTree(
  mkWrap(0, mkWRecOpt(0, some(mkWSome(0, leaf)))))


# Wrong-index leaf inside a member container rejects at both
# boundaries: built at index 2, outer node re-indexed to 1.
let wrongMember = mkWrap(1,
  mkWOpt(1, some(mkWrap(0, mkWSome(0, leaf)))))
wrongMember.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index member-container leaf (typed pass)",
  proc() = discard passTree(1, wrongMember))
expectReject("wrong-index member-container leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrongMember))

# Wrong-index leaf inside a recursive container likewise.
let wrongRecursive = mkWrap(1, mkWRecOpt(1,
  some(mkWSome(1, mkWrap(0, mkWSome(0, leaf))))))
wrongRecursive.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index recursive-container leaf (typed pass)",
  proc() = discard passTree(1, wrongRecursive))
expectReject("wrong-index recursive-container leaf (direct pass)",
  proc() = discard eponymCompiledRepr_passTree(wrongRecursive))

# Elaborator: parameter/recursive under containers admits,
# as does a parameter in a Pi codomain; a parameter in a Pi
# domain inside the wrapper still rejects by name.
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
| wOpt (x : Option A) : Wrap A
| wRec (x : Option (Wrap A)) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""")
doAssert rejects("""
data(Wrap, [A: Univ], Univ) where
| wFun (f : A -> Nat) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""", "indirect occurrences are not supported")
doAssert accepts("""
data(Wrap, [A: Univ], Univ) where
| wFun (f : Nat -> A) : Wrap A
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap (Tree n)) : Tree (suc n)
""")

echo "wrapper container positions ok"
