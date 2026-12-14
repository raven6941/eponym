# Mixed indexed/unindexed mutual groups and family payloads,
# embedded (#867).
#
# A mutual group may mix an indexed member with an unindexed one:
# here `Term[n]` (a depth-indexed term) and `Decl` (an unindexed
# declaration holding a term) refer to each other. The unindexed
# member's node stores the fixed index 0 and its eliminator and
# motive bind no index. A parameterized unindexed family may also
# appear as another family's constructor payload, concretely
# instantiated: `Wrap` carries a `Tree[Nat]`, and the payload node
# is validated at the boundary like any other node.
#
# Two-layer shape: the eponymBlock below is checked at compile
# time; the running layer is plain Nim calling the generated
# wrappers.

import eponym_mac
import eponym_embed

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"

  runtimeType(Nat, int)
  runtimeType(Bool, bool)

  data(Tree, [A: Univ], Univ):
    proc trLeaf(): Tree[A]
    proc trNode(x: A, child: Tree[A]): Tree[A]

  data(Wrap, Nat -> Univ):
    proc wLeaf(): Wrap[zero]
    proc wNode(n: Nat, t: Tree[Nat], child: Wrap[n]): Wrap[suc(n)]

  mutual:
    data(Term, Nat -> Univ):
      proc tLeaf(): Term[zero]
      proc tNode(n: Nat, x: Nat, child: Decl): Term[suc(n)]
    data(Decl, Univ):
      proc dLeaf(): Decl
      proc dNode(n: Nat, child: Term[n]): Decl

  runtimeIndexedFamilyGroup(Term, Decl)
  runtimeIndexedFamily(Tree)
  runtimeIndexedFamily(Wrap)
  requireCompiled()

  proc mkDecl(): Decl = dNode(1, tNode(0, 7, dLeaf))
  proc declScore(v: Decl): Nat =
    # Motives follow sorted member-name order (Decl, then Term).
    declElim[lam(v: Decl) => Nat,
             lam(i: Nat) => lam(v: Term[i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: Decl) => lam(ih: Nat) =>
        suc(add(x, ih)),
      zero,
      lam(n: Nat) => lam(child: Term[n]) => lam(ih: Nat) => suc(ih),
      v)
  proc mkWrap(x: Nat): Wrap[1] =
    wNode(0, trNode[Nat](x, trLeaf[Nat]), wLeaf)
  proc passWrap(v: Wrap[1]): Wrap[1] = v

doAssert declScore(mkDecl()) == 9
doAssert runtimeIndexedFamilyIndex(passWrap(mkWrap(3))) == 1
echo "mutual unindexed group example ok"
