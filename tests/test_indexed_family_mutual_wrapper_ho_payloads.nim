## A wrapper with higher-order payload fields over a mutual
## group member (#581): `Wrap (Pattern n)` inside `Expr`
## admits through the shared chain walk; the group fold
## presents the member closure validating per invocation
## through the IH package. (A parameter/scalar/external
## higher-order field in a group constructor itself stays
## rejected by name; see the error fixtures.)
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
  import "fixtures/runtime_mutual_wrapper_ho_payloads.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Wrap)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkPLeaf(): Pattern[zero] = pLeaf
  proc mkWFun(n: Nat, k: Pi(x: Nat, Pattern[n])):
      Wrap[Pattern[n]] = wFun[Pattern[n]](k)
  proc mkWHo(n: Nat, h: Pi(x: Nat, Nat), x: Pattern[n]):
      Wrap[Pattern[n]] = wHo[Pattern[n]](h, x)
  proc mkEWrap(n: Nat, p: Wrap[Pattern[n]]): Expr[suc(n)] =
    eWrap(n, p)
  proc passExpr(n: Nat, e: Expr[n]): Expr[n] = e
  proc countE(n: Nat, e: Expr[n]): Nat =
    exprElim(lam(i: Nat) => lam(v: Expr[i]) => Nat,
      lam(i: Nat) => lam(v: Pattern[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(p: Wrap (Pattern n)) =>
        lam(ih: Wrap (Sig(q: Pattern n, Nat))) =>
          wrapElim[Sig(q: Pattern n, Nat),
            lam(w: Wrap (Sig(q: Pattern n, Nat))) => Nat,
            lam(k: Pi(x: Nat, Sig(q: Pattern n, Nat))) =>
              add(suc(zero), snd(k(zero))),
            lam(h: Nat -> Nat) =>
              lam(q: Sig(q: Pattern n, Nat)) =>
                add(h(suc(zero)), snd(q)),
            lam(q: Sig(q: Pattern n, Nat)) =>
              add(suc(zero), snd(q)),
            ih],
      suc(zero),
      lam(n: Nat) => lam(e: Expr n) => lam(ih: Nat) =>
        add(suc(zero), ih),
      n, e)

let pleaf = mkPLeaf()
let funNode = mkEWrap(0, mkWFun(0,
  proc(x: int): typeof(pleaf) = pleaf))
doAssert countE(1, funNode) == 2
discard passExpr(1, funNode)
let hoNode = mkEWrap(0, mkWHo(0, proc(x: int): int = x + 10,
  pleaf))
doAssert countE(1, hoNode) == 12

# Forged wrong-index member closure rejects at the group
# fold; nil rejects at the boundary.
let innerWrap = mkWFun(1, proc(x: int): auto =
  cast[typeof(pleaf)](pleaf))
let forged = mkEWrap(1, innerWrap)
var payload = runtimeIndexedFamilyPayload(innerWrap)
var nilClosure: proc(x: int): typeof(pleaf)
payload.a.field0 = nilClosure
testSetRuntimeIndexedFamilyPayload(innerWrap, payload)
expectReject("nil member closure over group member (typed)",
  proc() = discard passExpr(2, forged))
expectReject("nil member closure over group member (fold)",
  proc() = discard countE(2, forged))

echo "mutual wrapper higher-order payloads ok"
