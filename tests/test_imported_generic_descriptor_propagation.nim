## Imported generic descriptor propagation (#581): a
## `runtimeIndexedFamily` / `runtimeIndexedFamilyGroup` declaration
## for an import-origin family in one eponymBlock propagates to later
## blocks in the same module importing the same source. The later
## block re-derives the descriptor from its own checked globals and
## payload mappings -- construction, the eliminator fold, generic
## instantiation, and wrong-index rejection at typed and direct
## boundaries all compose without redeclaring the family. An explicit
## mapping in the later block wins over propagation.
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

# Declaring block: parameterized Nat- and Bool-indexed families.
eponymBlock:
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(PFam)
  runtimeIndexedFamily(PFlag)
  requireCompiled()
  proc mk0(): PFam[Nat, 0] = pEmpty[Nat]
  proc mk1(x: Nat): PFam[Nat, 1] = pNode[Nat](0, x, pEmpty[Nat])
  proc mkOff(): PFlag[Nat, false] = pfOff[Nat]

# Later block: same import, no family redeclaration.
eponymBlock:
  import "../lib/option.ep"
  import "fixtures/runtime_indexed_family_parameterized.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  requireCompiled()
  proc pass1(v: PFam[Nat, 1]): PFam[Nat, 1] = v
  proc mk1b(x: Nat): PFam[Nat, 1] = pNode[Nat](0, x, pEmpty[Nat])
  proc passOpt(v: Option[PFam[Nat, 1]]): Option[PFam[Nat, 1]] = v
  proc genericPass[A: Univ](v: PFam[A, 1]): PFam[A, 1] = v
  proc passFlag(v: PFlag[Nat, true]): PFlag[Nat, true] = v
  proc mkOn(x: Nat): PFlag[Nat, true] = pfOn[Nat](x)
  proc score(v: PFam[Nat, 1]): Nat =
    pFamElim[Nat, lam(i: Nat) => lam(v: PFam[Nat, i]) => Nat](
      zero,
      lam(n: Nat) => lam(x: Nat) => lam(child: PFam[Nat, n]) =>
        lam(ih: Nat) => suc(ih),
      lam(n: Nat) => lam(child: PFam[Nat, n]) => lam(ih: Nat) => ih,
      1, v)

doAssert runtimeIndexedFamilyIndex(pass1(mk1(3))) == 1
doAssert runtimeIndexedFamilyIndex(mk1b(4)) == 1
doAssert passOpt(some(mk1(1))).isSome
doAssert runtimeIndexedFamilyIndex(genericPass(mk1(9))) == 1
doAssert runtimeIndexedFamilyIndex(passFlag(mkOn(2))) == 1
doAssert score(mk1(5)) == 1
expectReject("propagated typed wrong index",
  proc() = discard pass1(mk0()))
expectReject("propagated direct wrong index",
  proc() = discard eponymCompiledRepr_pass1(mk0()))
expectReject("propagated Option wrong index",
  proc() = discard passOpt(some(mk0())))
expectReject("propagated Bool-indexed wrong index",
  proc() = discard passFlag(mkOff()))
expectReject("propagated Bool-indexed direct wrong index",
  proc() = discard eponymCompiledRepr_passFlag(mkOff()))

# Mutual group: declaration propagates as a group.
eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc mkLeaf(): Expr[0] = eLeaf
  proc mkVal(x: Nat): Expr[2] = eValue(2, x)

eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  requireCompiled()
  proc passExpr(v: Expr[2]): Expr[2] = v
  proc mkPat(v: Expr[2]): Pattern[2] = pExpr(2, v)
  proc passPat(v: Pattern[2]): Pattern[2] = v

doAssert runtimeIndexedFamilyIndex(passExpr(mkVal(7))) == 2
doAssert runtimeIndexedFamilyIndex(passPat(mkPat(mkVal(7)))) == 2
expectReject("propagated group typed wrong index",
  proc() = discard passExpr(mkLeaf()))
expectReject("propagated group direct wrong index",
  proc() = discard eponymCompiledRepr_passExpr(mkLeaf()))

echo "test_imported_generic_descriptor_propagation: " &
  "cross-block descriptor checks passed"
