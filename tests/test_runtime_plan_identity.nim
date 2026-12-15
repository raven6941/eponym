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
data(Colour, Univ) where
| crimson : Colour
| verdant : Colour
postulate(Box, Univ)
postulate(Mystery, Univ)
postulate(mysteryValue, Mystery)
proc idInt (x: Int): Int = x
proc idNat (x: Nat): Nat = x
proc idBool (x: Bool): Bool = x
proc idBoolList (xs: List[Bool]): List[Bool] = xs
proc idSig (p: Sig(n: Nat, List[Bool])): Sig(n: Nat, List[Bool]) = p
proc applyCb (f: Nat -> Bool): Bool = f(0)
proc applyIntCb (f: Int -> Int): Int = f(0)
proc applyCbList (fs: List[Nat -> Bool]): List[Nat -> Bool] = fs
proc idColour (c: Colour): Colour = c
proc idBox (b: Box): Box = b
proc consumeMystery (x: Mystery): Int = 0
proc returnMystery (x: Int): Mystery = mysteryValue
"""
  let checked = elabCheckDirStateAll(source, repoRoot / "lib")
  let mappings = @[
    HostRuntimeType(eponymName: "Int", nimType: ident"int"),
    HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
    HostRuntimeType(eponymName: "Bool", nimType: ident"int"),
    HostRuntimeType(eponymName: "List", isRuntimeList: true),
    HostRuntimeType(eponymName: "Colour", nimType: ident"ColourHost"),
    HostRuntimeType(eponymName: "Box", nimType: ident"BoxHost")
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

  # Unsupported signatures retain the exact runtime argument/result path
  # when representation planning fails, so callers can locate the shape
  # that needs a mapping.
  var argFailure = ""
  try:
    discard ctx.reprSigOfType(defType("consumeMystery"))
  except CgUnsupported as e:
    argFailure = e.msg
    doAssert e.path == "arg0" and not e.selfExplaining
  doAssert argFailure ==
    "non-atomic binder domain (arg0: type has no runtime representation mapping) [runtime path: arg0]"
  var resultFailure = ""
  try:
    discard ctx.reprSigOfType(defType("returnMystery"))
  except CgUnsupported as e:
    resultFailure = e.msg
    doAssert e.path == "result"
  doAssert resultFailure ==
    "result (type has no runtime representation mapping) [runtime path: result]"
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

  # Trust class / capabilities / conversion (#805 roadmap item 1):
  # queryable plan fields, aggregated over children.
  doAssert intSig[0].trustClass == rtcChecked and
    intSig[0].conversion == rconvIdentity and
    intSig[0].capabilities == {rcapTransport, rcapInspect}
  doAssert natSig[0].trustClass == rtcChecked and
    natSig[0].conversion == rconvValidating and
    rcapValidate in natSig[0].capabilities
  doAssert boolSig[0].conversion == rconvValidating
  # Aggregation: List[Bool-as-int] validates elements at the boundary.
  doAssert boolListSig[0].trustClass == rtcChecked and
    boolListSig[0].conversion == rconvValidating and
    boolListSig[0].capabilities ==
      {rcapTransport, rcapInspect, rcapValidate}
  doAssert boolListSig[0].elem[].conversion == rconvValidating
  # Sigma aggregates its components.
  doAssert sigSig[0].conversion == rconvValidating and
    sigSig[0].sigmaFields[0].conversion == rconvValidating
  # A callback over validating scalars crosses through an invocation
  # adapter: conversion adapts, capability invokes.
  doAssert cbSig[0].trustClass == rtcChecked and
    cbSig[0].conversion == rconvAdapting and
    rcapInvoke in cbSig[0].capabilities and
    rcapValidate in cbSig[0].capabilities
  # Shared invocation-adapter predicate (#805 adapter unification):
  # derived from plan fields, consulted by both boundaries.
  doAssert reprPlanNeedsInvocationAdapter(cbSig[0])
  let intCbSig = ctx.reprSigOfType(defType("applyIntCb"))
  doAssert intCbSig[0].conversion == rconvIdentity and
    rcapValidate notin intCbSig[0].capabilities and
    not reprPlanNeedsInvocationAdapter(intCbSig[0])
  let cbListSig = ctx.reprSigOfType(defType("applyCbList"))
  doAssert reprPlanNeedsInvocationAdapter(cbListSig[0])
  # Data positions validate without an invocation adapter.
  doAssert not reprPlanNeedsInvocationAdapter(natSig[0])
  doAssert not reprPlanNeedsInvocationAdapter(boolListSig[0])
  # Opaque host mapping of a checked data type: transport only.
  let colourSig = ctx.reprSigOfType(defType("idColour"))
  doAssert colourSig[0].trustClass == rtcOpaqueHost and
    colourSig[0].conversion == rconvIdentity and
    colourSig[0].capabilities == {rcapTransport}
  # Postulate-declared type: only host code produces its values.
  let boxSig = ctx.reprSigOfType(defType("idBox"))
  doAssert boxSig[0].trustClass == rtcPostulateBound and
    boxSig[0].conversion == rconvIdentity and
    boxSig[0].capabilities == {rcapTransport}
  # Vec length + element validation aggregate at the position.
  # (Separate source: Vec and List both declare `nil`/`cons`.)
  let vecSource = """
import "bool.ep"
import "vec.ep"
proc idVec (n: Nat) (xs: Vec[Bool, n]): Vec[Bool, n] = xs
proc pairVec (n: Nat) (xs: Vec[Bool, n]): Sig(n: Nat, Vec[Bool, n]) =
  (n, xs)
proc wrapVec (n: Nat) (p: Sig(Nat, Vec[Bool, n])):
    Sig(n: Nat, Sig(Nat, Vec[Bool, n])) = (n, p)
proc applyVecCb (f: Pi(k: Nat, xs: Vec[Bool, k], Vec[Bool, k]))
    (n: Nat) (xs: Vec[Bool, n]): Vec[Bool, n] = f(n, xs)
"""
  let vecChecked = elabCheckDirStateAll(vecSource, repoRoot / "lib")
  let vecCtx = buildCodegenCtx(vecChecked.globals, repoRoot / "lib",
    vecSource, @[
      HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
      HostRuntimeType(eponymName: "Bool", nimType: ident"int"),
      HostRuntimeType(eponymName: "Vec", isRuntimeVector: true)],
    vecChecked.allDefs)
  var vecTy: Term
  for definition in vecChecked.defs:
    if definition.name == "idVec": vecTy = definition.tyTm
  let vecSig = vecCtx.reprSigOfType(vecTy)
  doAssert vecSig[1].trustClass == rtcChecked and
    vecSig[1].conversion == rconvValidating and
    rcapValidate in vecSig[1].capabilities and
    rcapInspect in vecSig[1].capabilities
  # The direct plan records shape validation separately from scalar
  # validation. A runtime-length Vec inside a dependent Sigma carries this
  # obligation recursively, so consumers need not rewalk the descriptor.
  var vecLines = initTable[string, int]()
  for definition in vecChecked.defs: vecLines[definition.name] = 1
  let vecMappings = @[
    HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
    HostRuntimeType(eponymName: "Bool", nimType: ident"int"),
    HostRuntimeType(eponymName: "Vec", isRuntimeVector: true)]
  let vecCompiled = compileBlockProcs(vecChecked.defs, vecChecked.globals,
    repoRoot / "lib", vecSource, currentSourcePath(), vecLines,
    vecMappings, allDefs = vecChecked.allDefs)
  let pairPlan = vecCompiled.reprTypes["pairVec"]
  doAssert pairPlan.len == 3 and pairPlan[0].kind == repInt and
    pairPlan[1].kind == repSeq and pairPlan[1].isVector and
    rcapValidateShape in pairPlan[1].capabilities and
    pairPlan[2].kind == repSigma,
    reprSigSummary(pairPlan)
  doAssert rcapValidateShape in pairPlan[2].capabilities and
    rcapValidateShape in pairPlan[2].sigmaFields[1].capabilities
  let wrappedPlan = vecCompiled.reprTypes["wrapVec"]
  doAssert wrappedPlan.len == 3 and wrappedPlan[1].kind == repSigma and
    wrappedPlan[1].sigmaFields[1].kind == repSeq and
    wrappedPlan[1].sigmaFields[1].isVector and
    rcapValidateShape in wrappedPlan[1].capabilities,
    reprSigSummary(wrappedPlan)
  var callbackTy: Term
  for definition in vecChecked.defs:
    if definition.name == "applyVecCb": callbackTy = definition.tyTm
  let callbackPlan = vecCtx.reprSigOfType(callbackTy)
  # General dependent callable (#868): no exact-telescope flag; the
  # plan carries the shape-validation obligation the invocation
  # adapter discharges per call.
  doAssert not callbackPlan[0].checkedDependentVecCallback and
    rcapValidateShape in callbackPlan[0].capabilities
  # The summary rendering is what boundary preview prints.
  doAssert reprPlanSummary(natSig[0]) ==
    "arg0 Nat: trust=checked conversion=validating " &
    "capabilities=transport,inspect,validate"
  doAssert reprPlanSummary(boxSig[0]) ==
    "arg0 Box: trust=postulate-bound conversion=identity " &
    "capabilities=transport"

  # Structured fallback reasons (#805 row 8): operation-lowering and
  # boundary-check planning failures carry the plan path in the report
  # entry, not only in prose. The erased length binder leaves the
  # Option payload as arg0, whose boundary check cannot be planned.
  let erasedSource = """
import "nat.ep"
import "option.ep"
import "vec.ep"
proc keepOptionalVector (n: Nat) (value: Option[Vec[Nat, n]]):
    Option[Vec[Nat, n]] = value
"""
  let erasedChecked = elabCheckDirStateAll(erasedSource, repoRoot / "lib")
  var erasedLines = initTable[string, int]()
  for definition in erasedChecked.defs:
    erasedLines[definition.name] = 1
  let erasedCompiled = compileBlockProcs(erasedChecked.defs,
    erasedChecked.globals, repoRoot / "lib", erasedSource,
    currentSourcePath(), erasedLines, @[
      HostRuntimeType(eponymName: "Nat", nimType: ident"int"),
      HostRuntimeType(eponymName: "Option", isRuntimeOption: true),
      HostRuntimeType(eponymName: "Vec", isRuntimeVector: true)],
    allDefs = erasedChecked.allDefs)
  let erasedEntry = erasedCompiled.report["keepOptionalVector"]
  doAssert erasedEntry.tier == cgtValue, erasedEntry.reason
  doAssert erasedEntry.reasonPath == "arg0", erasedEntry.reason
  doAssert erasedEntry.reason ==
    "Phase 2 unavailable: Vec length index mentions an erased binder; " &
    "denote the length at runtime (compute with the binder in the " &
    "body) or use a literal or static length [runtime path: arg0]",
    erasedEntry.reason
  # Value-tier fallback reasons are structured the same way: a body
  # operation failure blames the body position.
  var valueCtx = vecCtx
  var valueReason = ""
  var valuePath = ""
  var valueSelfExplaining = true
  let noBody = ElabDef(name: "noBody")
  doAssert compileDefProcWithReason(noBody, valueCtx, "", 1,
    valueReason, valuePath, valueSelfExplaining).isNil
  doAssert valuePath == "body" and not valueSelfExplaining
  doAssert valueReason ==
    "definition has no checked body [runtime path: body]", valueReason

echo "test_runtime_plan_identity: checked identities distinguish shared Nim layouts"
