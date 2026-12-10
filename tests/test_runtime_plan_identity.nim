## A direct representation records the checked Eponym type independently
## of its Nim carrier. Int, Nat, and Bool can all use int while retaining
## distinct boundary meaning (issue #805 / #802 R1).

import std/[macros, os, tables]
import eponym_init
import eponym_embed
import elab
import codegen

static:
  let repoRoot = currentSourcePath().parentDir.parentDir
  let source = """
import "nat_to_int.ep"
import "bool.ep"
import "list.ep"
proc idInt (x: Int): Int = x
proc idNat (x: Nat): Nat = x
proc idBool (x: Bool): Bool = x
proc idBoolList (xs: List[Bool]): List[Bool] = xs
"""
  let checked = elabCheckDirStateAll(source, repoRoot / "lib")
  let mappings = @[
    HostRuntimeType(eponymName: "Int", nimType: ident"int"),
    HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
    HostRuntimeType(eponymName: "Bool", nimType: ident"int"),
    HostRuntimeType(eponymName: "List", isRuntimeList: true)
  ]
  let ctx = buildCodegenCtx(checked.globals, repoRoot / "lib", source,
                            mappings, checked.allDefs)

  proc defType(name: string): Term =
    for definition in checked.defs:
      if definition.name == name:
        return definition.tyTm
    raise newException(ValueError, "missing checked definition " & name)

  let intSig = ctx.reprSigOfType(defType("idInt"))
  let natSig = ctx.reprSigOfType(defType("idNat"))
  let boolSig = ctx.reprSigOfType(defType("idBool"))
  let boolListSig = ctx.reprSigOfType(defType("idBoolList"))
  let intId = checked.globals["Int"].tm.refId
  let natId = checked.globals["Nat"].tm.refId
  let boolId = checked.globals["Bool"].tm.refId

  doAssert intSig.len == 2 and natSig.len == 2 and boolSig.len == 2
  doAssert intSig[0].kind == repInt and natSig[0].kind == repInt and
    boolSig[0].kind == repInt
  doAssert nimTypeName(nimReprType(intSig[0])) == "int"
  doAssert nimTypeName(nimReprType(natSig[0])) == "int"
  doAssert nimTypeName(nimReprType(boolSig[0])) == "int"
  doAssert intSig[0].checkedType.kind == tR and
    intSig[0].checkedType.refId == intId
  doAssert natSig[0].checkedType.kind == tR and
    natSig[0].checkedType.refId == natId
  doAssert boolSig[0].checkedType.kind == tR and
    boolSig[0].checkedType.refId == boolId
  doAssert intSig[1].checkedType.refId == intId
  doAssert natSig[1].checkedType.refId == natId
  doAssert boolSig[1].checkedType.refId == boolId
  doAssert boolListSig[0].checkedType.kind == tApp
  doAssert boolListSig[0].elem[].checkedType.kind == tR and
    boolListSig[0].elem[].checkedType.refId == boolId
  doAssert boolListSig[1].elem[].checkedType.refId == boolId
  doAssert sameReprSignature(intSig, intSig)
  doAssert not sameReprSignature(intSig, natSig)
  doAssert not sameReprSignature(intSig, boolSig)
  doAssert not sameReprSignature(natSig, boolSig)

echo "test_runtime_plan_identity: checked identities distinguish shared Nim layouts"
