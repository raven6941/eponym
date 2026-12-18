## Clause form over a wrapper with higher-order payload
## fields (#581): pattern matching `tWrap(_, wFun(k))` binds
## the member closure and its packaged hypothesis, and
## `tWrap(_, wHo(h, x))` binds the scalar closure; a forged
## wrong-index member closure rejects when the clause
## invokes it.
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

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_ho_payloads.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkWFun(n: Nat, k: Pi(x: Nat, Tree[n])): Wrap[Tree[n]] =
    wFun[Tree[n]](k)
  proc mkWHo(n: Nat, h: Pi(x: Nat, Nat), x: Tree[n]):
      Wrap[Tree[n]] = wHo[Tree[n]](h, x)
  proc mkWOne(n: Nat, x: Tree[n]): Wrap[Tree[n]] =
    wOne[Tree[n]](x)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(_, p)
  def(cntClause, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tWrap(_, wFun(k))],
      treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
        suc(suc(zero)),
        lam(m: Nat) => lam(p: Wrap (Tree m)) =>
          lam(ih: Wrap (Sig(q: Tree m, Nat))) => zero,
        _, k(zero)))
    clause([tWrap(_, wHo(h, x))], add(h(suc(zero)), suc(zero)))
    clause([tWrap(_, wBool(h, x))], suc(zero))
    clause([tWrap(_, wExtHo(g, x))], suc(zero))
    clause([tWrap(_, wOne(x))], suc(suc(zero)))
    clause([tWrap(_, wNest(w))], suc(zero))
    clause([tWrap(_, wOptNest(o))], suc(zero))

let leaf = mkLeaf()
doAssert cntClause(1, mkWrap(0, mkWFun(0,
  proc(x: int): typeof(leaf) = leaf))) == 2
doAssert cntClause(1, mkWrap(0, mkWHo(0,
  proc(x: int): int = x + 10, leaf))) == 12

let inner = mkWrap(0, mkWOne(0, leaf))
let forgedWrap = mkWFun(1, proc(x: int): typeof(inner) = inner)
let forged = mkWrap(1, forgedWrap)
var payload = runtimeIndexedFamilyPayload(forgedWrap)
payload.a.field0 =
  proc(x: int): typeof(inner) = cast[typeof(inner)](leaf)
testSetRuntimeIndexedFamilyPayload(forgedWrap, payload)
expectReject("wrong-index member closure (clause)",
  proc() = discard cntClause(2, forged))

echo "clause wrapper higher-order payloads ok"
