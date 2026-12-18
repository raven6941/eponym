## Multi-parameter nested-inductive wrappers (#581 Gate 3
## remainder): a wrapper datatype with several Univ
## parameters admits when exactly one parameter position is
## instantiated by the member occurrence and the others by
## structural payload types (Nat/Bool/List/...). The chain
## encoding records the member position and the other
## parameter instantiations, so boundary validation walks
## member fields at the descriptor expected index and
## payload-parameter fields against their instantiation.
## Wrong-index leaves and forged payload-parameter values
## reject at typed and direct boundaries; a wrapper with
## two member parameters still rejects by name.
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
  import "fixtures/runtime_nested_inductive_wrapper_multi_param.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(WrapM)
  runtimeIndexedFamily(TreeM)
  runtimeIndexedFamily(TreeS)
  runtimeIndexedFamily(Wrap3)
  runtimeIndexedFamily(Tree3)
  requireCompiled()
  proc mkLeafM(): TreeM[zero] = tmLeaf
  proc mkPairM(n: Nat, x: TreeM[n], y: Nat): WrapM[TreeM[n], Nat] =
    wmPair[TreeM[n], Nat](x, y)
  proc mkOptM(n: Nat, x: Option[TreeM[n]], ys: List[Nat]):
      WrapM[TreeM[n], Nat] = wmOpt[TreeM[n], Nat](x, ys)
  proc mkRecM(n: Nat, x: WrapM[TreeM[n], Nat]):
      WrapM[TreeM[n], Nat] = wmRec[TreeM[n], Nat](x)
  proc mkRecOptM(n: Nat, x: Option[WrapM[TreeM[n], Nat]]):
      WrapM[TreeM[n], Nat] = wmRecOpt[TreeM[n], Nat](x)
  proc mkWrapM(n: Nat, p: WrapM[TreeM[n], Nat]): TreeM[suc(n)] =
    tmWrap(n, p)
  proc passM(n: Nat, t: TreeM[n]): TreeM[n] = t
  proc sizeM(n: Nat, t: TreeM[n]): Nat =
    treeMElim(lam(i: Nat) => lam(v: TreeM[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: WrapM (TreeM n) Nat) =>
        lam(ih: WrapM (Sig(q: TreeM n, Nat)) Nat) =>
          wrapMElim[Sig(q: TreeM n, Nat), Nat,
            lam(w: WrapM (Sig(q: TreeM n, Nat)) Nat) => Nat,
            lam(q: Sig(q: TreeM n, Nat)) => lam(y: Nat) =>
              add(suc(snd(q)), y),
            lam(q: Option[Sig(q: TreeM n, Nat)]) =>
              lam(ys: List[Nat]) => suc(zero),
            lam(q: WrapM (Sig(q: TreeM n, Nat)) Nat) =>
              lam(acc: Nat) => suc(acc),
            lam(q: Option[WrapM[Sig(q: TreeM n, Nat), Nat]]) =>
              lam(acc: Option[Sig(w: WrapM[Sig(q: TreeM n, Nat),
                  Nat], Nat)]) => suc(zero),
            ih],
      n, t)
  proc mkLeafS(): TreeS[zero] = tsLeaf
  proc mkPairS(n: Nat, x: Bool, y: TreeS[n]):
      WrapM[Bool, TreeS[n]] = wmPair[Bool, TreeS[n]](x, y)
  proc mkOptS(n: Nat, x: Option[Bool], ys: List[TreeS[n]]):
      WrapM[Bool, TreeS[n]] = wmOpt[Bool, TreeS[n]](x, ys)
  proc mkWrapS(n: Nat, p: WrapM[Bool, TreeS[n]]): TreeS[suc(n)] =
    tsWrap(n, p)
  proc passS(n: Nat, t: TreeS[n]): TreeS[n] = t
  proc mkLeaf3(): Tree3[zero] = t3Leaf
  proc mkOne3(n: Nat, x: Bool, y: Tree3[n], z: List[Nat]):
      Wrap3[Bool, Tree3[n], List[Nat]] =
    w3One[Bool, Tree3[n], List[Nat]](x, y, z)
  proc mkWrap3(n: Nat, p: Wrap3[Bool, Tree3[n], List[Nat]]):
      Tree3[suc(n)] = t3Wrap(n, p)
  proc pass3(n: Nat, t: Tree3[n]): Tree3[n] = t

let leafM = mkLeafM()
discard passM(1, mkWrapM(0, mkPairM(0, leafM, 7)))
discard passM(1, mkWrapM(0, mkOptM(0, some(leafM), @[1, 2])))
discard passM(1, mkWrapM(0, mkRecM(0, mkPairM(0, leafM, 1))))
discard passM(1,
  mkWrapM(0, mkRecOptM(0, some(mkPairM(0, leafM, 1)))))
discard eponymCompiledRepr_passM(
  mkWrapM(0, mkRecM(0, mkPairM(0, leafM, 1))))
doAssert sizeM(1, mkWrapM(0, mkPairM(0, leafM, 7))) == 9
doAssert eponymCompiledRepr_sizeM(1,
  mkWrapM(0, mkPairM(0, leafM, 7))) == 9

let leafS = mkLeafS()
discard passS(1, mkWrapS(0, mkPairS(0, true, leafS)))
discard passS(1, mkWrapS(0, mkOptS(0, some(false), @[leafS])))
discard eponymCompiledRepr_passS(
  mkWrapS(0, mkOptS(0, some(false), @[leafS])))

let leaf3 = mkLeaf3()
discard pass3(1, mkWrap3(0, mkOne3(0, true, leaf3, @[3, 4])))
discard eponymCompiledRepr_pass3(
  mkWrap3(0, mkOne3(0, true, leaf3, @[3, 4])))

# Wrong-index leaf inside a multi-parameter wrapper rejects
# at both boundaries, member first and second.
let wrongM = mkWrapM(1,
  mkPairM(1, mkWrapM(0, mkPairM(0, leafM, 1)), 1))
wrongM.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index leaf, member first (typed pass)",
  proc() = discard passM(1, wrongM))
expectReject("wrong-index leaf, member first (direct pass)",
  proc() = discard eponymCompiledRepr_passM(wrongM))
expectReject("wrong-index leaf, member first (fold)",
  proc() = discard sizeM(1, wrongM))

let wrongS = mkWrapS(1,
  mkPairS(1, true, mkWrapS(0, mkPairS(0, true, leafS))))
wrongS.testSetRuntimeIndexedFamilyIndex(1)
expectReject("wrong-index leaf, member second (typed pass)",
  proc() = discard passS(1, wrongS))
expectReject("wrong-index leaf, member second (direct pass)",
  proc() = discard eponymCompiledRepr_passS(wrongS))

# Forged payload-parameter value (negative Nat in the B
# field) rejects at both boundaries.
let forgedWrap = mkPairM(0, leafM, 7)
let forged = mkWrapM(0, forgedWrap)
var forgedPayload = runtimeIndexedFamilyPayload(forgedWrap)
forgedPayload.a.field1 = -3
testSetRuntimeIndexedFamilyPayload(forgedWrap, forgedPayload)
expectReject("forged payload parameter (typed pass)",
  proc() = discard passM(1, forged))
expectReject("forged payload parameter (direct pass)",
  proc() = discard eponymCompiledRepr_passM(forged))

# Elaborator: two member parameters and a non-uniform
# recursive occurrence still reject by name.
let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
data(Bool, Univ) where
| false : Bool
| true : Bool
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
data(Wrap2, [A: Univ, B: Univ], Univ) where
| wPair (x : A) (y : B) : Wrap2 A B
| wRec (x : Wrap2 A B) : Wrap2 A B
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tWrap (n : Nat) (p : Wrap2 (Tree n) Bool) : Tree (suc n)
| tWrap2 (n : Nat) (p : Wrap2 Bool (Tree n)) : Tree (suc n)
""")
doAssert rejects("""
data(Wrap2, [A: Univ, B: Univ], Univ) where
| wPair (x : A) (y : B) : Wrap2 A B
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (p : Wrap2 (Tree n) (Tree n)) : Tree (suc n)
""", "indirect occurrences are not supported")
doAssert rejects("""
data(Wrap2, [A: Univ, B: Univ], Univ) where
| wBad (x : Wrap2 A Bool) : Wrap2 A B
data(Tree, Nat -> Univ) where
| tLeaf : Tree zero
| tBad (n : Nat) (p : Wrap2 (Tree n) Nat) : Tree (suc n)
""", "does not match expected type")

echo "wrapper multi-parameter ok"
