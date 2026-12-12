## Codec-mapped positions enter the direct representation plan (#805
## remainder (d)).
##
## A `runtimeCodec` type used to have no direct-plan node at all: a
## definition whose body only transported the value fell to the Value
## tier (strict compilation rejected it), the boundary preview showed
## no plan facts for the position, and the `codec` trust class the
## classifier records was unreachable through admission. The codec
## carrier now enters the plan as an opaque host type -- checked code
## transports it without inspecting it, constructors/eliminators of
## the family stay outside the fragment -- with trust `codec` and
## conversion `adapting` recorded on the descriptor.
##
## The invocation-adapter decision for a callback carrying a codec
## leaf comes from the same plan fields: a codec leaf carries no
## validation obligation (checked code cannot observe the carrier),
## so a Tree -> Tree callback crosses unadapted, while a callback
## also mentioning a validating scalar (Nat) wraps for that scalar
## and the out-of-domain return rejects per invocation.
import codegen
import elab
import eponym_embed
import eponym_init
import eponym_mac
import std/[macros, os]

proc encTree(xs: seq[int], globals: Globals): Value =
  raise newException(ValueError, "encoder is Value-boundary only")
proc decTree(v: Value, globals: Globals): seq[int] =
  raise newException(ValueError, "decoder is Value-boundary only")

eponymBlock:
  import "../lib/list.ep"
  import "../lib/bool.ep"
  runtimeList(List)
  runtimeType(Bool, int)
  runtimeType(Nat, int)
  postulate(Int, Univ)
  data(Tree, Univ):
    proc treeEmpty(): Tree
    proc treeNode(value: Int, tail: Tree): Tree
  runtimeCodec(Tree, seq[int], encTree, decTree)
  proc idTree(t: Tree): Tree = t
  proc applyTreeCb(f: Tree -> Tree, t: Tree): Tree = f(t)
  proc idTreeList(xs: List[Tree]): List[Tree] = xs
  proc applyTreeNatCb(f: Tree -> Nat, t: Tree): Nat = f(t)
  proc treePair(p: Sig(n: Nat, Tree)): Sig(n: Nat, Tree) = p

# Data, callback, container, Vec, and Sigma positions transport the
# carrier through the direct entry; no codec runs.
doAssert idTree(@[1, 2]) == @[1, 2]
doAssert applyTreeCb(proc(t: seq[int]): seq[int] {.closure.} =
  t & @[3], @[1]) == @[1, 3]
doAssert idTreeList(@[@[1], @[2, 3]]) == @[@[1], @[2, 3]]
doAssert treePair((3, @[4])) == (3, @[4])
var rejected = false
# The mixed callback wraps for its Nat leaf: a negative return
# rejects at invocation, inside the definition.
doAssert applyTreeNatCb(proc(t: seq[int]): int {.closure.} =
  t.len, @[1]) == 1
rejected = false
try:
  discard applyTreeNatCb(proc(t: seq[int]): int {.closure.} =
    -1, @[1])
except ValueError:
  rejected = true
doAssert rejected

# Vec length validation still runs around the codec element (separate
# block: List and Vec both declare nil/cons).
eponymBlock:
  import "../lib/vec.ep"
  runtimeVector(Vec)
  runtimeType(Nat, int)
  postulate(Int, Univ)
  data(Tree, Univ):
    proc treeEmpty(): Tree
    proc treeNode(value: Int, tail: Tree): Tree
  runtimeCodec(Tree, seq[int], encTree, decTree)
  proc idTreePack(p: Sig(n: Nat, Vec[Tree, n])): Sig(n: Nat, Vec[Tree, n]) = p

doAssert idTreePack((2, @[@[1], @[2]])) == (2, @[@[1], @[2]])
rejected = false
try:
  discard idTreePack((3, @[@[1], @[2]]))
except ValueError:
  rejected = true
doAssert rejected

static:
  # Plan facts: codec trust/conversion recorded, predicate decision
  # derived from the recorded capabilities.
  let repoRoot = currentSourcePath().parentDir.parentDir
  let source = """
import "bool.ep"
import "list.ep"
postulate(Int, Univ)
data(Tree, Univ) where
| treeEmpty : Tree
| treeNode (value: Int) (tail: Tree) : Tree
proc idTree (t: Tree): Tree = t
proc applyTreeCb (f: Tree -> Tree) (t: Tree): Tree = f(t)
proc applyTreeNatCb (f: Tree -> Nat) (t: Tree): Nat = f(t)
proc idTreeList (xs: List[Tree]): List[Tree] = xs
"""
  let checked = elabCheckDirStateAll(source, repoRoot / "lib")
  let ctx = buildCodegenCtx(checked.globals, repoRoot / "lib", source,
    @[HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
      HostRuntimeType(eponymName: "Bool", nimType: ident"int"),
      HostRuntimeType(eponymName: "List", isRuntimeList: true),
      HostRuntimeType(eponymName: "Tree",
        nimType: newTree(nnkBracketExpr, ident"seq", ident"int"),
        isRuntimeCodec: true)],
    checked.allDefs)
  proc defType(name: string): Term =
    for definition in checked.defs:
      if definition.name == name:
        return definition.tyTm
    raise newException(ValueError, "missing checked definition " & name)
  let idSig = ctx.reprSigOfType(defType("idTree"))
  doAssert idSig[0].kind == repOpaque
  doAssert idSig[0].identityName == "Tree"
  doAssert idSig[0].trustClass == rtcCodec
  doAssert idSig[0].conversion == rconvAdapting
  doAssert idSig[0].capabilities == {rcapTransport}
  doAssert reprPlanSummary(idSig[0]) ==
    "arg0 Tree: trust=codec conversion=adapting capabilities=transport"
  # Codec-only callback: adapting, invoke, no validation obligation,
  # so the shared predicate leaves it unadapted.
  let cbSig = ctx.reprSigOfType(defType("applyTreeCb"))
  doAssert cbSig[0].trustClass == rtcCodec
  doAssert cbSig[0].conversion == rconvAdapting
  doAssert rcapInvoke in cbSig[0].capabilities
  doAssert rcapValidate notin cbSig[0].capabilities
  doAssert not reprPlanNeedsInvocationAdapter(cbSig[0])
  # Mixed callback: the Nat leaf's validation obligation aggregates
  # through the codec position and the predicate wraps.
  let mixedSig = ctx.reprSigOfType(defType("applyTreeNatCb"))
  doAssert mixedSig[0].trustClass == rtcCodec
  doAssert rcapValidate in mixedSig[0].capabilities
  doAssert reprPlanNeedsInvocationAdapter(mixedSig[0])
  # Container aggregation: List[Tree] is codec/adapting, inspectable
  # as a list, element transport-only.
  let listSig = ctx.reprSigOfType(defType("idTreeList"))
  doAssert listSig[0].trustClass == rtcCodec
  doAssert listSig[0].conversion == rconvAdapting
  doAssert rcapInspect in listSig[0].capabilities
  doAssert listSig[0].elem[].trustClass == rtcCodec
  doAssert listSig[0].elem[].sourcePath == "arg0.elem"

echo "test_codec_plan_position: codec positions in plan, predicate from plan fields"
