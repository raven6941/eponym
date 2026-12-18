## Higher-order payload fields inside a nested-inductive
## wrapper (#581): `wFun (k : Nat -> A)`, `wHo (h : Nat ->
## Nat) (x : A)`, `wBool (h : Nat -> Bool) (x : A)`, and
## `wExtHo (g : Nat -> Fam (suc zero)) (x : A)` admit at
## `Tree tWrap (n) (p : Wrap (Tree n))`, including under
## recursive and recursive-container wrapper fields. The
## fold presents each stored closure as a validating
## closure: the member closure's produced node checks its
## family/index per invocation both through the induction
## hypothesis package and through direct application in the
## method, the scalar closure's argument/result check their
## canonical domains (including when it escapes), and the
## external closure's produced node checks family/index. A
## nil stored closure rejects at the typed and direct
## boundaries; a forged wrong-index member closure rejects
## at the typed and direct fold entries. Before this slice
## the declaration rejected by name ("higher-order payload
## field, which does not admit yet" / indirect occurrence).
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
  proc mkFam0(): Fam[zero] = fLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkWFun(n: Nat, k: Pi(x: Nat, Tree[n])): Wrap[Tree[n]] =
    wFun[Tree[n]](k)
  proc mkWHo(n: Nat, h: Pi(x: Nat, Nat), x: Tree[n]):
      Wrap[Tree[n]] = wHo[Tree[n]](h, x)
  proc mkWBool(n: Nat, h: Pi(x: Nat, Bool), x: Tree[n]):
      Wrap[Tree[n]] = wBool[Tree[n]](h, x)
  proc mkWExtHo(n: Nat, g: Pi(x: Nat, Fam[suc(zero)]),
      x: Tree[n]): Wrap[Tree[n]] = wExtHo[Tree[n]](g, x)
  proc mkWOne(n: Nat, x: Tree[n]): Wrap[Tree[n]] =
    wOne[Tree[n]](x)
  proc mkWNest(n: Nat, w: Wrap[Tree[n]]): Wrap[Tree[n]] =
    wNest[Tree[n]](w)
  proc mkWOptNest(n: Nat, o: Option[Wrap[Tree[n]]]):
      Wrap[Tree[n]] = wOptNest[Tree[n]](o)
  proc mkWrap(n: Nat, p: Wrap[Tree[n]]): Tree[suc(n)] =
    tWrap(n, p)
  proc passTree(n: Nat, t: Tree[n]): Tree[n] = t
  proc count(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: Wrap (Tree n)) =>
        lam(ih: Wrap (Sig(q: Tree n, Nat))) =>
          wrapElim[Sig(q: Tree n, Nat),
            lam(w: Wrap (Sig(q: Tree n, Nat))) => Nat,
            lam(k: Pi(x: Nat, Sig(q: Tree n, Nat))) =>
              add(suc(zero), snd(k(zero))),
            lam(h: Nat -> Nat) =>
              lam(q: Sig(q: Tree n, Nat)) =>
                add(h(suc(suc(zero))), snd(q)),
            lam(h: Nat -> Bool) =>
              lam(q: Sig(q: Tree n, Nat)) =>
                add(boolElim(lam(b: Bool) => Nat, suc(zero),
                  zero, h(suc(zero))), snd(q)),
            lam(g: Nat -> Fam (suc zero)) =>
              lam(q: Sig(q: Tree n, Nat)) =>
                add(famElim(lam(i: Nat) => lam(v: Fam[i]) => Nat,
                  zero,
                  lam(m: Nat) => lam(c: Fam m) =>
                    lam(acc: Nat) => suc(acc),
                  suc(zero), g(zero)), snd(q)),
            lam(q: Sig(q: Tree n, Nat)) => add(suc(zero), snd(q)),
            lam(w: Wrap (Sig(q: Tree n, Nat))) =>
              lam(acc: Nat) => add(suc(zero), acc),
            lam(o: Option (Wrap (Sig(q: Tree n, Nat)))) =>
              lam(acc: Option (Sig(w: Wrap (Sig(q: Tree n, Nat)),
                Nat))) =>
                optionElim[Sig(w: Wrap (Sig(q: Tree n, Nat)), Nat),
                  lam(v: Option (Sig(w: Wrap (Sig(q: Tree n, Nat)),
                    Nat))) => Nat,
                  suc(zero),
                  lam(s: Sig(w: Wrap (Sig(q: Tree n, Nat)), Nat)) =>
                    add(suc(suc(zero)), snd(s)),
                  acc],
            ih],
      n, t)
  proc directK(n: Nat, t: Tree[n]): Nat =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: Wrap (Tree n)) =>
        lam(ih: Wrap (Sig(q: Tree n, Nat))) =>
          wrapElim[Tree n,
            lam(w: Wrap (Tree n)) => Nat,
            lam(k: Pi(x: Nat, Tree n)) =>
              treeElim(lam(i: Nat) => lam(v: Tree[i]) => Nat,
                suc(suc(zero)),
                lam(m: Nat) => lam(p2: Wrap (Tree m)) =>
                  lam(ih2: Wrap (Sig(q: Tree m, Nat))) => zero,
                n, k(zero)),
            lam(h: Nat -> Nat) => lam(x: Tree n) => h(zero),
            lam(h: Nat -> Bool) => lam(x: Tree n) => zero,
            lam(g: Nat -> Fam (suc zero)) =>
              lam(x: Tree n) => zero,
            lam(x: Tree n) => suc(zero),
            lam(w: Wrap (Tree n)) => lam(acc: Nat) => acc,
            lam(o: Option (Wrap (Tree n))) =>
              lam(acc: Option (Sig(w: Wrap (Tree n), Nat))) =>
                zero,
            p],
      n, t)
  proc getH(n: Nat, t: Tree[n]): Pi(x: Nat, Nat) =
    treeElim(lam(i: Nat) => lam(v: Tree[i]) => Pi(y: Nat, Nat),
      lam(y: Nat) => y,
      lam(n: Nat) => lam(p: Wrap (Tree n)) =>
        lam(ih: Wrap (Sig(q: Tree n, Pi(y: Nat, Nat)))) =>
          wrapElim[Tree n,
            lam(w: Wrap (Tree n)) => Pi(y: Nat, Nat),
            lam(k: Pi(x: Nat, Tree n)) => lam(y: Nat) => y,
            lam(h: Nat -> Nat) => lam(x: Tree n) => h,
            lam(h: Nat -> Bool) => lam(x: Tree n) =>
              lam(y: Nat) => y,
            lam(g: Nat -> Fam (suc zero)) =>
              lam(x: Tree n) => lam(y: Nat) => y,
            lam(x: Tree n) => lam(y: Nat) => y,
            lam(w: Wrap (Tree n)) =>
              lam(acc: Pi(y: Nat, Nat)) => acc,
            lam(o: Option (Wrap (Tree n))) =>
              lam(acc: Option (Sig(w: Wrap (Tree n),
                Pi(y: Nat, Nat)))) => lam(y: Nat) => y,
            p],
      n, t)

let leaf = mkLeaf()
let fam1 = mkFam1()
let funNode = mkWrap(0, mkWFun(0,
  proc(x: int): typeof(leaf) = leaf))
doAssert count(1, funNode) == 2
doAssert eponymCompiledRepr_count(1, funNode) == 2
doAssert directK(1, funNode) == 2
discard passTree(1, funNode)
let hoNode = mkWrap(0, mkWHo(0, proc(x: int): int = x + 10,
  leaf))
doAssert count(1, hoNode) == 13
doAssert directK(1, hoNode) == 10
let boolNode = mkWrap(0, mkWBool(0,
  proc(x: int): bool = x == 1, leaf))
doAssert count(1, boolNode) == 2
let extNode = mkWrap(0, mkWExtHo(0,
  proc(x: int): typeof(fam1) = fam1, leaf))
doAssert count(1, extNode) == 2
doAssert eponymCompiledRepr_count(1, extNode) == 2
# Recursive and recursive-container wrapper fields wrap the
# inner higher-order closures too.
let nestNode = mkWrap(0, mkWNest(0, mkWFun(0,
  proc(x: int): typeof(leaf) = leaf)))
doAssert count(1, nestNode) == 3
let optNestNode = mkWrap(0, mkWOptNest(0, some(mkWFun(0,
  proc(x: int): typeof(leaf) = leaf))))
doAssert count(1, optNestNode) == 4
let optHoNode = mkWrap(0, mkWOptNest(0, some(mkWHo(0,
  proc(x: int): int = x + 1, leaf))))
doAssert count(1, optHoNode) == 6

# Escaping scalar closure stays validating.
let escaped = getH(1, hoNode)
doAssert escaped(5) == 15
expectReject("escaping wrapper scalar closure negative argument",
  proc() = discard escaped(-1))

# Forged wrong-index member closure: identity pass-through
# does not invoke it; both fold entries reject per
# invocation, through the IH package and direct application.
let inner = mkWrap(0, mkWOne(0, leaf))
let forgedFunWrap = mkWFun(1,
  proc(x: int): typeof(inner) = inner)
let forgedFun = mkWrap(1, forgedFunWrap)
var funPayload = runtimeIndexedFamilyPayload(forgedFunWrap)
funPayload.a.field0 =
  proc(x: int): typeof(inner) = cast[typeof(inner)](leaf)
testSetRuntimeIndexedFamilyPayload(forgedFunWrap, funPayload)
discard passTree(2, forgedFun)
expectReject("wrong-index member closure (typed fold, IH)",
  proc() = discard count(2, forgedFun))
expectReject("wrong-index member closure (direct fold, IH)",
  proc() = discard eponymCompiledRepr_count(2, forgedFun))
expectReject("wrong-index member closure (typed fold, direct k)",
  proc() = discard directK(2, forgedFun))
expectReject("wrong-index member closure (direct fold, direct k)",
  proc() = discard eponymCompiledRepr_directK(2, forgedFun))

# Forged negative scalar result rejects at fold read and
# through the escaping closure.
let forgedHoWrap = mkWHo(0, proc(x: int): int = x, leaf)
let forgedHo = mkWrap(0, forgedHoWrap)
var hoPayload = runtimeIndexedFamilyPayload(forgedHoWrap)
hoPayload.b.a.field0 = proc(x: int): int = -1
testSetRuntimeIndexedFamilyPayload(forgedHoWrap, hoPayload)
expectReject("negative wrapper scalar result (typed fold)",
  proc() = discard count(1, forgedHo))
expectReject("negative wrapper scalar result (direct fold)",
  proc() = discard eponymCompiledRepr_count(1, forgedHo))
let escapedForged = getH(1, forgedHo)
expectReject("negative wrapper scalar result (escaping)",
  proc() = discard escapedForged(0))

# Forged wrong-index external closure rejects at fold read.
let forgedExtWrap = mkWExtHo(0,
  proc(x: int): typeof(fam1) = fam1, leaf)
let forgedExt = mkWrap(0, forgedExtWrap)
var extPayload = runtimeIndexedFamilyPayload(forgedExtWrap)
extPayload.b.b.b.a.field0 =
  proc(x: int): RootRef = cast[RootRef](cast[typeof(fam1)](
    mkFam0()))
testSetRuntimeIndexedFamilyPayload(forgedExtWrap, extPayload)
expectReject("wrong-index wrapper external result (typed fold)",
  proc() = discard count(1, forgedExt))
expectReject("wrong-index wrapper external result (direct fold)",
  proc() = discard eponymCompiledRepr_count(1, forgedExt))

# Nil stored closures reject at both boundaries and fold.
let nilFunWrap = mkWFun(0, proc(x: int): typeof(leaf) = leaf)
let nilFun = mkWrap(0, nilFunWrap)
var nilPayload = runtimeIndexedFamilyPayload(nilFunWrap)
var nilClosure: proc(x: int): typeof(leaf)
nilPayload.a.field0 = nilClosure
testSetRuntimeIndexedFamilyPayload(nilFunWrap, nilPayload)
expectReject("nil member closure (typed)",
  proc() = discard passTree(1, nilFun))
expectReject("nil member closure (direct)",
  proc() = discard eponymCompiledRepr_passTree(nilFun))
expectReject("nil member closure (fold)",
  proc() = discard count(1, nilFun))

let nilHoWrap = mkWHo(0, proc(x: int): int = x, leaf)
let nilHo = mkWrap(0, nilHoWrap)
var nilHoPayload = runtimeIndexedFamilyPayload(nilHoWrap)
var nilHoClosure: proc(x: int): int
nilHoPayload.b.a.field0 = nilHoClosure
testSetRuntimeIndexedFamilyPayload(nilHoWrap, nilHoPayload)
expectReject("nil wrapper scalar closure (typed)",
  proc() = discard passTree(1, nilHo))
expectReject("nil wrapper scalar closure (direct)",
  proc() = discard eponymCompiledRepr_passTree(nilHo))

echo "nested inductive wrapper higher-order payloads ok"
