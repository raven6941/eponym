## Higher-order scalar/external payload fields in a plain
## family (#581): `h : Nat -> Nat`, `h : Nat -> Bool`, and
## `g : Nat -> Fam (suc zero)` constructor fields admit with a
## scalar telescope. The fold presents each field as a
## validating closure -- canonical telescope arguments and
## produced value (nonnegative Nat, canonical Bool, external
## family/index) check per invocation, including when the
## closure escapes the method -- and a nil stored closure
## rejects at the typed and direct boundaries. Before this
## slice the declaration rejected by name ("higher-order
## payload target ... is not this family").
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
  import "fixtures/runtime_ho_scalar_external_payloads.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(Plain)
  requireCompiled()
  proc mkLeaf(): Plain[zero] = pLeaf
  proc mkFam0(): Fam[zero] = fLeaf
  proc mkFam1(): Fam[suc(zero)] = fSuc(zero, fLeaf)
  proc mkHo(n: Nat, h: Pi(x: Nat, Nat), c: Plain[n]):
      Plain[suc(n)] = pHo(n, h, c)
  proc mkBool(h: Pi(x: Nat, Bool)): Plain[zero] = pBool(h)
  proc mkExt(g: Pi(x: Nat, Fam[suc(zero)])):
      Plain[suc(zero)] = pExt(g)
  proc mkCurry(h: Pi(x: Nat, Pi(y: Nat, Nat))):
      Plain[zero] = pCurry(h)
  proc passPlain(n: Nat, p: Plain[n]): Plain[n] = p
  proc eval(n: Nat, p: Plain[n]): Nat =
    plainElim(lam(i: Nat) => lam(v: Plain[i]) => Nat,
      suc(zero),
      lam(n: Nat) => lam(h: Nat -> Nat) =>
        lam(c: Plain n) => lam(ih: Nat) => add(h(suc(suc(zero))), ih),
      lam(h: Nat -> Bool) =>
        boolElim(lam(b: Bool) => Nat, suc(zero), zero, h(suc(zero))),
      lam(g: Nat -> Fam (suc zero)) =>
        famElim(lam(i: Nat) => lam(v: Fam[i]) => Nat, zero,
          lam(n: Nat) => lam(c: Fam n) => lam(ih: Nat) => suc(ih),
          suc(zero), g(zero)),
      lam(h: Nat -> Nat -> Nat) => h(suc(zero), suc(suc(zero))),
      n, p)
  proc getH(n: Nat, p: Plain[n]): Pi(x: Nat, Nat) =
    plainElim(lam(i: Nat) => lam(v: Plain[i]) => Pi(y: Nat, Nat),
      lam(x: Nat) => x,
      lam(n: Nat) => lam(h: Nat -> Nat) =>
        lam(c: Plain n) => lam(ih: Pi(x: Nat, Nat)) => h,
      lam(h: Nat -> Bool) => lam(x: Nat) => x,
      lam(g: Nat -> Fam (suc zero)) => lam(x: Nat) => x,
      lam(h: Nat -> Nat -> Nat) => lam(x: Nat) => h(x, x),
      n, p)

let leaf = mkLeaf()
let fam1 = mkFam1()
let hoNode = mkHo(0, proc(x: int): int = x + 10, leaf)
doAssert eval(1, hoNode) == 13
doAssert eponymCompiledRepr_eval(1, hoNode) == 13
discard passPlain(1, hoNode)
doAssert eval(0, mkBool(proc(x: int): bool = x == 1)) == 1
doAssert eval(0, mkBool(proc(x: int): bool = x != 1)) == 0
let extNode = mkExt(proc(x: int): typeof(fam1) = fam1)
doAssert eval(1, extNode) == 1
doAssert eval(0, mkCurry(proc(x, y: int): int = x + y)) == 3

# The escaping closure stays validating: canonical argument
# and produced value check per invocation.
let escaped = getH(1, hoNode)
doAssert escaped(5) == 15
expectReject("escaping scalar closure negative argument",
  proc() = discard escaped(-1))

# Forged negative-result closure: identity pass-through does
# not invoke it, but the fold read rejects per invocation.
let forgedNeg = mkHo(0, proc(x: int): int = x, leaf)
var negPayload = runtimeIndexedFamilyPayload(forgedNeg)
negPayload.b.a.field1 = proc(x: int): int = -1
testSetRuntimeIndexedFamilyPayload(forgedNeg, negPayload)
discard passPlain(1, forgedNeg)
expectReject("negative scalar result (typed fold)",
  proc() = discard eval(1, forgedNeg))
expectReject("negative scalar result (direct fold)",
  proc() = discard eponymCompiledRepr_eval(1, forgedNeg))
let escapedForged = getH(1, forgedNeg)
expectReject("negative scalar result (escaping)",
  proc() = discard escapedForged(0))

# Forged wrong-index external closure rejects at fold read.
let forgedExt = mkExt(proc(x: int): typeof(fam1) = fam1)
var extPayload = runtimeIndexedFamilyPayload(forgedExt)
let fam0 = cast[typeof(fam1)](mkFam0())
extPayload.b.b.b.a.field0 =
  proc(x: int): RootRef = cast[RootRef](fam0)
testSetRuntimeIndexedFamilyPayload(forgedExt, extPayload)
expectReject("wrong-index external result (typed fold)",
  proc() = discard eval(1, forgedExt))
expectReject("wrong-index external result (direct fold)",
  proc() = discard eponymCompiledRepr_eval(1, forgedExt))

# Nil stored closures reject at both boundaries.
let nilHo = mkHo(0, proc(x: int): int = x, leaf)
var nilPayload = runtimeIndexedFamilyPayload(nilHo)
var nilClosure: proc(x: int): int
nilPayload.b.a.field1 = nilClosure
testSetRuntimeIndexedFamilyPayload(nilHo, nilPayload)
expectReject("nil scalar closure (typed)",
  proc() = discard passPlain(1, nilHo))
expectReject("nil scalar closure (direct)",
  proc() = discard eponymCompiledRepr_passPlain(nilHo))
expectReject("nil scalar closure (fold)",
  proc() = discard eval(1, nilHo))

let nilExt = mkExt(proc(x: int): typeof(fam1) = fam1)
var nilExtPayload = runtimeIndexedFamilyPayload(nilExt)
var nilExtClosure: proc(x: int): RootRef
nilExtPayload.b.b.b.a.field0 = nilExtClosure
testSetRuntimeIndexedFamilyPayload(nilExt, nilExtPayload)
expectReject("nil external closure (typed)",
  proc() = discard passPlain(1, nilExt))
expectReject("nil external closure (direct)",
  proc() = discard eponymCompiledRepr_passPlain(nilExt))

echo "higher-order scalar/external payloads ok"
