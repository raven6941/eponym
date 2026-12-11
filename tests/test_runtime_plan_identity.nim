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
proc idSig (p: Sig(n: Nat, List[Bool])): Sig(n: Nat, List[Bool]) = p
proc applyCb (f: Nat -> Bool): Bool = f(0)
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

  # Nominal identity + source path (#805 item 3): the descriptor names
  # its checked head and its position in the rooted signature plan,
  # recursively, without re-walking the signature.
  doAssert intSig[0].identityName == "Int" and
    intSig[0].identityRef == intId and intSig[0].sourcePath == "arg0"
  doAssert natSig[0].identityName == "Nat" and
    natSig[0].identityRef == natId and natSig[1].sourcePath == "result"
  doAssert boolSig[0].identityName == "Bool" and
    boolSig[0].identityRef == boolId
  doAssert boolListSig[0].identityName == "List" and
    boolListSig[0].sourcePath == "arg0" and
    boolListSig[0].elem[].identityName == "Bool" and
    boolListSig[0].elem[].sourcePath == "arg0.elem" and
    boolListSig[1].elem[].sourcePath == "result.elem"
  let sigSig = ctx.reprSigOfType(defType("idSig"))
  doAssert sigSig[0].identityName == "Sig" and
    sigSig[0].identityRef == -1 and sigSig[0].sourcePath == "arg0"
  doAssert sigSig[0].sigmaFields[0].identityName == "Nat" and
    sigSig[0].sigmaFields[0].sourcePath == "arg0.sigma0"
  doAssert sigSig[0].sigmaFields[1].identityName == "List" and
    sigSig[0].sigmaFields[1].sourcePath == "arg0.sigma1" and
    sigSig[0].sigmaFields[1].elem[].sourcePath == "arg0.sigma1.elem"
  doAssert sigSig[1].sigmaFields[1].elem[].identityName == "Bool" and
    sigSig[1].sigmaFields[1].elem[].sourcePath == "result.sigma1.elem"
  let cbSig = ctx.reprSigOfType(defType("applyCb"))
  doAssert cbSig[0].identityName == "Pi" and
    cbSig[0].sourcePath == "arg0" and
    cbSig[0].funcDom[].identityName == "Nat" and
    cbSig[0].funcDom[].sourcePath == "arg0.dom" and
    cbSig[0].funcCod[].identityName == "Bool" and
    cbSig[0].funcCod[].sourcePath == "arg0.cod"
  # Identity distinguishes equal layouts at the plan level, not only
  # behaviorally: same kind + carrier, different nominal identity.
  doAssert intSig[0].kind == boolSig[0].kind and
    intSig[0].identityRef != boolSig[0].identityRef

echo "test_runtime_plan_identity: checked identities distinguish shared Nim layouts"
