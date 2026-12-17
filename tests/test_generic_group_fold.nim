## Generic group fold (#581 Gate 3 remainder): a generic
## Univ-parameter joint/mutual definition over a parameterized
## mutual group compiles standalone as one Nim generic proc per
## member -- clause form and eliminator form, a motive result
## mentioning the parameter (rest argument `A -> A`, dependent
## `Vec[A, n]`), container-of-higher-order fields, and imported
## generic joint definitions. A wrong-index node produced by a
## higher-order field rejects at the typed and direct boundaries.
## Before this slice the group fold rejected by name
## (`eliminator 'gAElim' is not compilable`) while the concrete
## instantiation admitted: `checkMethodBinderDoms` opened method
## telescopes with `substSpine`, double-shifting the generic
## parameter under Pi binders in method domains, the group motive
## classification lacked motive-binder type-variable slots, closure
## lambda domains classified against the unaligned definition
## telescope, and the higher-order IH closure was curried where
## the method ABI flattens a function-valued motive result.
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

# Generic joint clause definitions; instantiation at Nat and Bool
# payloads, typed and direct entries, wrong-index produced node.
eponymBlock:
  import "../lib/bool.ep"
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  mutual:
    def(gaSizeG, Pi({A: Univ}, Pi({n: Nat}, GA[A, n] -> Nat))):
      clause([gaLeaf], suc(zero))
      clause([gaFun(m, x, k)], suc(gbSizeG(k(zero))))
    def(gbSizeG, Pi({A: Univ}, Pi({n: Nat}, GB[A, n] -> Nat))):
      clause([gbA(m, a)], suc(gaSizeG(a)))
  proc mkGALeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkGAFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)
  proc mkBLeaf(): GA[Bool, zero] = gaLeaf[Bool]
  proc mkBFun(x: Bool, k: Nat -> GB[Bool, zero]): GA[Bool, zero] =
    gaFun[Bool](zero, x, k)
  proc mkBGB(n: Nat, a: GA[Bool, n]): GB[Bool, n] = gbA[Bool](n, a)

let goodG = mkGAFun(7, proc(x: int): auto = mkGB(0, mkGALeaf()))
doAssert gaSizeG(0, mkGALeaf()) == 1
doAssert gaSizeG(0, goodG) == 3
doAssert gbSizeG(0, mkGB(0, mkGALeaf())) == 2
doAssert eponymCompiledRepr_gaSizeG(0, goodG) == 3
doAssert eponymCompiledRepr_gbSizeG(0, mkGB(0, mkGALeaf())) == 2
doAssert gaSizeG(0, mkBFun(true,
  proc(x: int): auto = mkBGB(0, mkBLeaf()))) == 3

let badG = mkGAFun(0, proc(x: int): auto =
  mkGB(1, mkGAFun(1, proc(y: int): auto = mkGB(1, mkGALeaf()))))
expectReject("generic wrong-index produced node (typed)",
  proc() = discard gaSizeG(0, badG))
expectReject("generic wrong-index produced node (direct)",
  proc() = discard eponymCompiledRepr_gaSizeG(0, badG))

# Generic eliminator-form group fold.
eponymBlock:
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc gaSizeE[A: Univ](n: Nat, v: GA[A, n]): Nat =
    gAElim[A,
      lam(i: Nat) => lam(w: GA[A, i]) => Nat,
      lam(i: Nat) => lam(w: GB[A, i]) => Nat](
      suc(zero),
      lam(m: Nat) => lam(x: A) => lam(k: Nat -> GB[A, m]) =>
        lam(ih: Nat -> Nat) => suc(ih(zero)),
      lam(m: Nat) => lam(a: GA[A, m]) => lam(ih: Nat) => suc(ih),
      n, v)
  proc mkELeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkEFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkEGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)

doAssert gaSizeE(0, mkELeaf()) == 1
doAssert gaSizeE(0, mkEFun(7,
  proc(x: int): auto = mkEGB(0, mkELeaf()))) == 3
doAssert eponymCompiledRepr_gaSizeE(0, mkELeaf()) == 1

# Motive result mentioning the parameter: rest argument `A -> A`
# threading through the higher-order IH.
eponymBlock:
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  mutual:
    def(gaPick, Pi({A: Univ}, Pi({n: Nat}, GA[A, n] -> A -> A))):
      clause([gaLeaf, d], d)
      clause([gaFun(m, x, k), d], gbPick(k(zero), x))
    def(gbPick, Pi({A: Univ}, Pi({n: Nat}, GB[A, n] -> A -> A))):
      clause([gbA(m, a), d], gaPick(a, d))
  proc mkPLeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkPFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkPGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)

doAssert gaPick(0, mkPLeaf(), 42) == 42
doAssert gaPick(0, mkPFun(7,
  proc(x: int): auto = mkPGB(0, mkPLeaf())), 42) == 7
doAssert eponymCompiledRepr_gaPick(0, mkPLeaf(), 42) == 42
doAssert gbPick(0, mkPGB(0, mkPLeaf()), 42) == 42

# Dependent motive result mentioning the parameter and the index:
# `Vec[A, n]` per member, validated per node.
eponymBlock:
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc repA[A: Univ](k: Nat, x: A): Vec[A, k] = natElim (lam(i: Nat) => Vec A i) (vecnil[A]()) (lam(i: Nat) => lam(ih: Vec A i) => cons[A, i](x, ih)) k
  mutual:
    def(gaVec, Pi({A: Univ}, Pi({n: Nat}, GA[A, n] -> Vec[A, n]))):
      clause([gaLeaf], vecnil[A]())
      clause([gaFun(m, x, k)], repA[A](m, x))
    def(gbVec, Pi({A: Univ}, Pi({n: Nat}, GB[A, n] -> Vec[A, n]))):
      clause([gbA(m, a)], gaVec(a))
  proc mkVLeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkVFun(n: Nat, x: Nat, k: Nat -> GB[Nat, n]): GA[Nat, n] =
    gaFun[Nat](n, x, k)
  proc mkVGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)

doAssert gaVec(0, mkVLeaf()).len == 0
doAssert gaVec(2, mkVFun(2, 9,
  proc(x: int): auto = mkVGB(2, mkVLeaf()))) == @[9, 9]
doAssert gbVec(2, mkVGB(2, mkVFun(2, 9,
  proc(x: int): auto = mkVGB(2, mkVLeaf())))) == @[9, 9]
doAssert eponymCompiledRepr_gaVec(2, mkVFun(2, 9,
  proc(x: int): auto = mkVGB(2, mkVLeaf()))) == @[9, 9]

# Container-of-higher-order field under a generic joint def.
eponymBlock:
  import "fixtures/runtime_container_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  mutual:
    def(gaOptSize, Pi({A: Univ}, Pi({n: Nat}, GA[A, n] -> Nat))):
      clause([gaLeaf], suc(zero))
      clause([gaOptFun(m, x, o)], suc(suc(zero)))
    def(gbOptSize, Pi({A: Univ}, Pi({n: Nat}, GB[A, n] -> Nat))):
      clause([gbLeaf], suc(zero))
      clause([gbA(m, a)], suc(gaOptSize(a)))
  proc mkOLeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkOGBLeaf(): GB[Nat, zero] = gbLeaf[Nat]
  proc mkOFun(x: Nat, o: Option[Pi(m: Nat, GB[Nat, zero])]): GA[Nat, zero] =
    gaOptFun[Nat](zero, x, o)
  proc mkOGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)

doAssert gaOptSize(0, mkOLeaf()) == 1
let oLeaf = mkOGB(0, mkOLeaf())
let oFun = proc(m: int): auto {.closure.} = oLeaf
doAssert gaOptSize(0, mkOFun(7, some(oFun))) == 2
doAssert gaOptSize(0, mkOFun(7, none(typeof(oFun)))) == 2
doAssert gbOptSize(0, mkOGB(0, mkOLeaf())) == 2
doAssert eponymCompiledRepr_gaOptSize(0, mkOLeaf()) == 1

# Imported generic joint definitions run through the boundary.
eponymBlock:
  import "fixtures/clause_mutual_joint_generic.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  proc mkILeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkIFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkIGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)
  proc iSize(n: Nat, v: GA[Nat, n]): Nat = gaSizeI(v)

doAssert iSize(0, mkILeaf()) == 1
doAssert iSize(0, mkIFun(7,
  proc(x: int): auto = mkIGB(0, mkILeaf()))) == 3
doAssert eponymCompiledRepr_iSize(0,
  mkIFun(7, proc(x: int): auto = mkIGB(0, mkILeaf()))) == 3

echo "test_generic_group_fold: ok"
