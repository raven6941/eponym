## Experiment 2: the `ett` macro -- compile-time elaboration and checking.
##
## Deliberately thin (see decisions.org on Nimony/Nim 3): the parser and
## elaborator are plain Nim code in parse_surf and elab; the macro only feeds
## them a string literal and turns failures into compiler errors. No NimNode
## inspection, no hygiene tricks -- nothing that ties us to Nim 2's macro API.

import macros
import std/tables
import elab
import eponym_embed  # runtime wrapper helpers and adapter-shape validation
import eponym_init # opaque Value conversion helpers
import codegen     # issue #329: naive Value-level backend
import preterm
import parse_surf
import derive_repr  # issue #402: runtimeDerive block form
import staged_inject  # issue #499: evaluator-free runtime type residuals
import sheds       # issue #478: shed rewriting, sidecar, semantic state
import usage_check # issue #478: hasUnresolvedMetas, checkUsage
import unify       # issue #478: zonk, unify for macro-time draft filling
import os  # issue #131: parentDir of the eponymBlock call site
import strutils
import sequtils
import sets
import std/algorithm
import std/options

template rawValue* {.pragma.}

type LegacyCallInfo = object
  explicitCount: int
  termCount: int
  applicationParamTypes: seq[string]
  termParamNames: seq[string]
  termParamDefaults: seq[NimNode]
  firstExplicitNat: bool
  requiresBrackets: bool
  familyParamCount: int  # constructor family parameters (pattern
                         # bracket args to drop; see patToEponym)

var legacyCallInfo {.compileTime.} = initTable[string, LegacyCallInfo]()
var legacyTypeFamilies {.compileTime.} = initHashSet[string]()
var legacyTypeNames {.compileTime.} = initHashSet[string]()
var scopedLegacyTypeNames {.compileTime.} = initHashSet[string]()
var legacyNatConstructors {.compileTime.} = initHashSet[string]()
var legacyNatFunctions {.compileTime.} = initHashSet[string]()
var scopedNatNames {.compileTime.} = initHashSet[string]()

# Issue #408: cross-block export registry. Maps `loc.source & "\x00" & name`
# to the procs an earlier eponymBlock in this compilation emitted for an
# import-origin definition, so later blocks reuse them via direct calls
# instead of re-emitting (which would be a redefinition error, since
# emitted proc names are deterministic in the definition name). Compile-time
# state, like the legacy* tables above: it lives for one Nim module's
# compilation, and macro expansions run in source order.
var crossBlockExports {.compileTime.} = initTable[string, CrossBlockExport]()

# Issue #581: imported generic descriptor propagation. Maps
# `normalizedPath(definingSource) & "#" & familyName` to the member
# names of the `runtimeIndexedFamily` / `runtimeIndexedFamilyGroup`
# declaration an earlier eponymBlock in this compilation made for an
# import-origin family. A later block importing the same source
# re-derives the descriptor from its own checked globals and payload
# mappings instead of rejecting the family as unmapped, so the
# declaration is written once per module. Only the declaration form
# propagates -- the layout is rebuilt per block, so a differing
# payload mapping in the later block spells its own carrier. An
# explicit mapping for the family in the later block (structural or
# opaque) wins and suppresses propagation. Compile-time state, same
# lifetime as crossBlockExports.
var crossBlockFamilyDescriptors {.compileTime.} =
  initTable[string, tuple[members: seq[string],
    triggers: seq[string]]]()

# Issue #805: defined helpers with a compiled representation proc in
# the block currently being expanded, name -> repr proc name. The
# typed wrapper's index lowering consults it so a Vec length index
# computed by a defined function (`Vec[Nat, double(n)]`) denotes the
# same host computation the direct boundary compiles, instead of
# rejecting a shape the direct entry admits. Populated from
# `compileBlockProcs` results before wrapper generation and reset per
# block; a helper absent here (uncompiled, generic-inline, or from an
# earlier block without reuse) keeps the fail-closed diagnostic.
var indexHelperReprProcs {.compileTime.} = initTable[string, string]()

# Issue #867: Nat/Bool kinds of those helpers whose binders and
# result are all Nat or Bool, so a Bool defined-function index
# (`BFlag[negB(b)]`, `NFam[toNat(b)]`) lowers each argument in its
# own language -- a Bool binder through `ord` to the canonical
# carrier the repr proc takes, a Nat binder as checked arithmetic.
var indexHelperKinds {.compileTime.} = initTable[string,
  tuple[argIsBool: seq[bool], resultIsBool: bool,
    spineKinds: seq[int]]]()
var indexHelperNativeBool {.compileTime.} = false

proc hasNativeBoolMapping(mappings: seq[HostRuntimeType]): bool =
  ## The block maps Bool to native Nim `bool` (repr procs take and
  ## return `bool`); otherwise Bool's repr carrier is canonical int.
  for mapping in mappings:
    if mapping.eponymName == "Bool" and not mapping.isRuntimeVector and
        not mapping.isRuntimeList and not mapping.isRuntimeOption and
        not mapping.isRuntimeVariant and
        not mapping.isRuntimeIndexedNat and not mapping.isRuntimeCodec and
        mapping.nimType.kind in {nnkIdent, nnkSym} and
        $mapping.nimType == "bool":
      return true
  false

# Issue #522: postulate forwarder emission log. Maps a postulate name to
# one entry per eponymBlock in this compilation that emitted a
# representation-tier forwarder for it: the block sequence number, the
# `repr` of the bound host implementation, and the forwarder proc name
# used. A forwarder bakes its block's host implementation, so unlike
# definition procs it is never shared cross-block: the first emitting
# block keeps `eponymCompiledRepr_<name>`, later blocks get a
# block-disambiguated name (no redefinition error), and a differing host
# implementation triggers the #522 warning explaining the reuse
# restriction. Compile-time state, same lifetime as crossBlockExports.
var postulateForwarderBlocks {.compileTime.} =
  initTable[string, seq[tuple[blockSeq: int, hostRepr: string,
                              forwarderName: string]]]()

# Issue #522: `eponymCompiledRepr_<name>` proc names an earlier eponymBlock
# in this compilation emitted for an import-origin definition but withheld
# from the cross-block registry (the definition's transitive closure
# references a postulate bound in that block, so the compiled code cannot
# be shared). A later block compiling the same definition locally
# disambiguates instead of colliding on the deterministic name.
# Compile-time state, same lifetime as crossBlockExports.
var withheldReprNames522 {.compileTime.} = initHashSet[string]()

proc postulateForwarderName522(postulateName: string,
                               blockSeq: int): string =
  ## Issue #522: forwarder proc name for this block's binding of
  ## `postulateName`. The first block in a compilation to emit a forwarder
  ## for the postulate keeps the plain `eponymCompiledRepr_<name>`; once
  ## that name is taken, later blocks disambiguate with their block
  ## sequence number.
  let base = "eponymCompiledRepr_" & postulateName
  if postulateName in postulateForwarderBlocks: base & "_" & $blockSeq
  else: base

proc isLegacyTypeName(n: NimNode): bool =
  n.kind in {nnkIdent, nnkSym} and
    ($n in legacyTypeNames or $n in scopedLegacyTypeNames)

proc isLegacyNatExpr(n: NimNode): bool

proc isLegacyNatBranch(n: NimNode): bool =
  if n.kind == nnkStmtList:
    n.len == 1 and isLegacyNatExpr(n[0])
  else:
    isLegacyNatExpr(n)

proc isLegacyNatExpr(n: NimNode): bool =
  case n.kind
  of nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit:
    result = n.intVal >= 0
  of nnkIdent, nnkSym:
    result = $n in scopedNatNames
  of nnkPar:
    result = n.len == 1 and isLegacyNatExpr(n[0])
  of nnkIfExpr, nnkIfStmt:
    var hasCondition = false
    var hasElse = false
    result = true
    for branch in n:
      case branch.kind
      of nnkElifExpr, nnkElifBranch:
        hasCondition = true
        if branch.len != 2 or not isLegacyNatBranch(branch[1]):
          result = false
      of nnkElseExpr, nnkElse:
        hasElse = true
        if branch.len != 1 or not isLegacyNatBranch(branch[0]):
          result = false
      else:
        result = false
    result = result and hasCondition and hasElse
  of nnkCall, nnkCommand:
    result = n.len > 0 and n[0].kind in {nnkIdent, nnkSym} and
      ($n[0] in legacyNatConstructors or $n[0] in legacyNatFunctions)
  else:
    result = false

# --- eponymBlock: Nim-block syntax (no """) ---------------------------------
# Converts a block of (valid Nim) AST to Eponym source, elaborates it,
# and generates wrapper procs. Uses call syntax:
#   proc add42(n: Int): Int = addInt(n, 42)
#   postulate(Int, Univ)
#   data(Nat, Univ):
#     proc zero(): Nat
#     proc suc(n: Nat): Nat

proc callerDir(body: NimNode): string =
  ## Directory of the Nim file containing the macro call (Issue #131).
  ## instantiationInfo() is unreliable inside macros, so parse it out of
  ## lineInfo, which has the form /abs/path/file.nim(line, col).
  let li = lineInfo(body)
  let p = li.rfind('(')
  if p < 0:
    error("eponymBlock: cannot determine calling file", body)
  parentDir(li[0 ..< p])

proc binderName(n: NimNode): string =
  ## Param/binder name, unwrapping a quantity pragma: `ch {.linear.}` -> "ch".
  if n.kind == nnkPragmaExpr: $n[0]
  else: $n

proc warnCallStyleExplicitArgs(n: NimNode) =
  ## Reject legacy eponymBlock calls that put explicit type/index parameters
  ## in the same parentheses as value arguments.
  if n.kind != nnkCall or n.len < 2 or n[0].kind notin {nnkIdent, nnkSym}:
    return
  let head = $n[0]
  if head notin legacyCallInfo: return
  let info = legacyCallInfo[head]
  let supplied = n.len - 1
  if info.explicitCount == 0: return
  let beginsWithTypeName = isLegacyTypeName(n[1])
  let beginsWithNatIndex = info.firstExplicitNat and isLegacyNatExpr(n[1])
  if not info.requiresBrackets and supplied <= info.termCount and
      not beginsWithTypeName and not beginsWithNatIndex: return
  error("eponymBlock: call-style explicit parameters have been removed; " &
    "use square brackets for Eponym type/index arguments", n)

proc warnCallStyleTypeArgs(n: NimNode) =
  if n.kind == nnkCall and n.len > 1 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] in legacyTypeFamilies:
    error("eponymBlock: call-style explicit type/index arguments have been " &
      "removed; use square brackets", n)

proc nimFormalArgCount(formal: NimNode): int =
  if formal.kind != nnkFormalParams: return 0
  for i in 1 ..< formal.len:
    let param = formal[i]
    if param.kind == nnkIdentDefs:
      result += param.len - 2

proc nimFormalArgNames(formal: NimNode): seq[string] =
  if formal.kind != nnkFormalParams: return
  for i in 1 ..< formal.len:
    let param = formal[i]
    if param.kind != nnkIdentDefs: continue
    for j in 0 ..< param.len - 2:
      let name = if param[j].kind == nnkPragmaExpr: param[j][0] else: param[j]
      result.add(binderName(name))

proc nimFormalArgDefaults(formal: NimNode): seq[NimNode] =
  if formal.kind != nnkFormalParams: return
  for i in 1 ..< formal.len:
    let param = formal[i]
    if param.kind != nnkIdentDefs: continue
    for _ in 0 ..< param.len - 2:
      result.add(if param[^1].kind == nnkEmpty: nil
                 else: copyNimTree(param[^1]))

proc namedArgumentName(arg: NimNode): string =
  if arg.kind == nnkExprEqExpr and arg.len == 2 and
      arg[0].kind in {nnkIdent, nnkSym}:
    result = $arg[0]

proc orderCallArguments(args: seq[NimNode], names: seq[string],
    defaults: seq[NimNode], call: NimNode): seq[NimNode] =
  let hasNamed = args.anyIt(namedArgumentName(it).len > 0)
  if names.len == 0:
    if hasNamed:
      error("eponymBlock: named arguments need a known callable signature", call)
    return args
  if not hasNamed:
    result = args
    while result.len < names.len:
      let i = result.len
      if i >= defaults.len or defaults[i].isNil:
        error("eponymBlock: missing required argument for '" & names[i] & "'",
          call)
      result.add(copyNimTree(defaults[i]))
    return
  var ordered = newSeq[NimNode](names.len)
  var nextPositional = 0
  for arg in args:
    let name = namedArgumentName(arg)
    var index = -1
    if name.len > 0:
      for i, paramName in names:
        if paramName == name:
          index = i
          break
      if index < 0:
        error("eponymBlock: unknown named argument '" & name & "'", arg)
    else:
      while nextPositional < ordered.len and not ordered[nextPositional].isNil:
        inc nextPositional
      if nextPositional >= ordered.len:
        error("eponymBlock: too many arguments", call)
      index = nextPositional
      inc nextPositional
    if not ordered[index].isNil:
      error("eponymBlock: duplicate argument for '" & names[index] & "'", arg)
    ordered[index] = if name.len > 0: arg[1] else: arg
  for i, value in ordered:
    if value.isNil:
      if i < defaults.len and not defaults[i].isNil:
        result.add(copyNimTree(defaults[i]))
      else:
        error("eponymBlock: missing required argument for '" & names[i] & "'",
          call)
    else:
      result.add(value)

proc nimGenericParamCount(params: NimNode): int =
  if params.kind == nnkGenericParams:
    for param in params:
      if param.kind == nnkIdentDefs:
        result += param.len - 2

proc arrowOperands(n: NimNode): seq[NimNode] =
  ## Operands of an unparenthesized arrow chain, left to right. Nim parses
  ## `A -> B -> C` left-associatively, while Eponym's arrow is
  ## right-associative (the surface rendering `A -> B -> C` is re-parsed
  ## that way), so the chain is a curried telescope: flatten its left
  ## spine. A parenthesized operand such as `(A -> B) -> C` stays a single
  ## higher-order operand; callers unwrap a parenthesized codomain
  ## `A -> (B -> C)` to continue the same telescope. Every helper that
  ## walks a surface arrow type must go through this flattening (#805);
  ## walking `n[2]` directly reads the chain as `(A -> B) -> C`.
  if n.kind == nnkInfix and n.len == 3 and $n[0] == "->":
    result = arrowOperands(n[1])
    result.add(n[2])
  else:
    result = @[n]

proc nimIndexArity(kind: NimNode): int =
  var current = kind
  while true:
    if current.kind == nnkPar and current.len == 1:
      current = current[0]
    elif current.kind == nnkInfix and current.len == 3 and
        $current[0] == "->":
      let operands = arrowOperands(current)
      result += operands.len - 1
      current = operands[^1]
    else:
      break

proc registerLegacyInfo(name: string, explicitCount, termCount: int,
                        firstExplicitNat = false,
                        requiresBrackets = false,
                        applicationParamTypes: seq[string] = @[],
                        familyParamCount = 0) =
  legacyCallInfo[name] = LegacyCallInfo(explicitCount: explicitCount,
    termCount: termCount, firstExplicitNat: firstExplicitNat,
    requiresBrackets: requiresBrackets,
    applicationParamTypes: applicationParamTypes,
    familyParamCount: familyParamCount)

proc surfaceApplicationParamTypes(
    tele: seq[tuple[name: string, ty: PreTerm, impl: bool,
                    erased: bool, qty: Qty]]): seq[string] =
  ## Record the complete Eponym application telescope. Bracket application
  ## supplies a prefix of it, so literal disambiguation needs the domain type
  ## at each prefix position, including explicit data-index binders.
  for binder in tele:
    result.add($binder.ty)

proc firstSurfaceExplicitIsNat(tele: seq[tuple[name: string, ty: PreTerm,
    impl: bool, erased: bool, qty: Qty]]): bool =
  for binder in tele:
    if binder.impl or binder.ty.kind in {pkUniv, pkUnivN}:
      return binder.ty.kind == pkVar and binder.ty.name == "Nat"
    return false

proc surfaceExplicitCount(tele: seq[tuple[name: string, ty: PreTerm,
    impl: bool, erased: bool, qty: Qty]]): int =
  for binder in tele:
    if binder.impl or binder.ty.kind in {pkUniv, pkUnivN}:
      inc result

proc surfaceRequiresBrackets(tele: seq[tuple[name: string, ty: PreTerm,
    impl: bool, erased: bool, qty: Qty]]): bool =
  for binder in tele:
    if binder.impl: continue
    if binder.ty.kind in {pkUniv, pkUnivN}: return true

proc surfaceIndexArity(ty: PreTerm): int =
  var current = ty
  while not current.isNil and current.kind == pkPi:
    inc result
    current = current.c2

proc registerSurfaceLegacyInfo(source: string, path: string,
    seen: var HashSet[string]) =
  let normalized = normalizedPath(path)
  if normalized in seen or not fileExists(normalized): return
  seen.incl(normalized)
  let declarations = parseProgram(source)
  for declaration in declarations:
    case declaration.kind
    of dkDef:
      let explicitCount = surfaceExplicitCount(declaration.def.tele)
      registerLegacyInfo(declaration.def.name, explicitCount,
        declaration.def.tele.len - explicitCount,
        firstSurfaceExplicitIsNat(declaration.def.tele),
        surfaceRequiresBrackets(declaration.def.tele),
        surfaceApplicationParamTypes(declaration.def.tele))
      for binder in declaration.def.tele:
        if not binder.impl and binder.ty.kind notin {pkUniv, pkUnivN}:
          legacyCallInfo[declaration.def.name].termParamNames.add(binder.name)
          legacyCallInfo[declaration.def.name].termParamDefaults.add(nil)
      if declaration.def.retTy.kind == pkVar and
          declaration.def.retTy.name == "Nat":
        legacyNatFunctions.incl(declaration.def.name)
    of dkData:
      let familyParams = declaration.params.len
      legacyTypeNames.incl(declaration.dname)
      if declaration.dname == "Nat":
        for constructor in declaration.ctors:
          legacyNatConstructors.incl(constructor.name)
      if familyParams + surfaceIndexArity(declaration.indexTy) > 0:
        legacyTypeFamilies.incl(declaration.dname)
      for constructor in declaration.ctors:
        let extraImplicit = surfaceExplicitCount(constructor.tele)
        var applicationParamTypes: seq[string] = @[]
        for parameter in declaration.params:
          applicationParamTypes.add($parameter.ty)
        for binder in constructor.tele:
          applicationParamTypes.add($binder.ty)
        registerLegacyInfo(constructor.name, familyParams + extraImplicit,
          constructor.tele.len - extraImplicit,
          firstSurfaceExplicitIsNat(constructor.tele),
          familyParams > 0 or surfaceRequiresBrackets(constructor.tele),
          applicationParamTypes, familyParams)
        for binder in constructor.tele:
          if not binder.impl and binder.ty.kind notin {pkUniv, pkUnivN}:
            legacyCallInfo[constructor.name].termParamNames.add(binder.name)
            legacyCallInfo[constructor.name].termParamDefaults.add(nil)
        if constructor.name == "nil":
          registerLegacyInfo("vecnil", familyParams + extraImplicit,
            constructor.tele.len - extraImplicit,
            applicationParamTypes = applicationParamTypes,
            familyParamCount = familyParams)
    of dkImport:
      let importedPath = resolveImportTarget(declaration.ipath,
        normalized.parentDir)
      if importedPath.len > 0:
        registerSurfaceLegacyInfo(readFile(importedPath), importedPath, seen)
    else:
      discard

proc registerNimLegacyInfo(body: NimNode, sourceDir: string) =
  legacyCallInfo.clear()
  legacyTypeFamilies.clear()
  legacyTypeNames.clear()
  scopedLegacyTypeNames.clear()
  legacyNatConstructors.clear()
  legacyNatFunctions.clear()
  scopedNatNames.clear()
  var seen = initHashSet[string]()
  for statement in body:
    case statement.kind
    of nnkProcDef:
      let genericCount = nimGenericParamCount(statement[2])
      let firstGenericIsNat = statement[2].kind == nnkGenericParams and
        statement[2].len > 0 and statement[2][0].kind == nnkIdentDefs and
        statement[2][0][^2].kind in {nnkIdent, nnkSym} and
        $statement[2][0][^2] == "Nat"
      var applicationParamTypes: seq[string] = @[]
      if statement[2].kind == nnkGenericParams:
        for genericParam in statement[2]:
          if genericParam.kind == nnkIdentDefs:
            for _ in 0 ..< genericParam.len - 2:
              applicationParamTypes.add(genericParam[^2].repr)
      if statement[3].kind == nnkFormalParams:
        for i in 1 ..< statement[3].len:
          let param = statement[3][i]
          if param.kind == nnkIdentDefs:
            for _ in 0 ..< param.len - 2:
              applicationParamTypes.add(param[^2].repr)
      registerLegacyInfo($statement[0], genericCount,
        nimFormalArgCount(statement[3]), firstGenericIsNat,
        genericCount > 0, applicationParamTypes)
      if $statement[0] in legacyCallInfo:
        legacyCallInfo[$statement[0]].termParamNames =
          nimFormalArgNames(statement[3])
        legacyCallInfo[$statement[0]].termParamDefaults =
          nimFormalArgDefaults(statement[3])
      if statement[3].kind == nnkFormalParams and statement[3].len > 0 and
          statement[3][0].kind in {nnkIdent, nnkSym} and
          $statement[3][0] == "Nat":
        legacyNatFunctions.incl($statement[0])
    of nnkCall:
      if statement.len > 0 and statement[0].kind == nnkIdent and
          $statement[0] == "data" and statement.len >= 4:
        var params: NimNode = nil
        var kind: NimNode
        var constructors: NimNode
        if statement[2].kind == nnkBracket:
          params = statement[2]
          kind = statement[3]
          if statement.len > 4: constructors = statement[4]
        else:
          kind = statement[2]
          if statement.len > 3: constructors = statement[3]
        let paramCount = if params.isNil: 0 else: params.len
        var familyParamTypes: seq[string] = @[]
        if not params.isNil:
          for param in params:
            if param.kind == nnkExprColonExpr and param.len == 2:
              familyParamTypes.add(param[1].repr)
            elif param.kind == nnkIdentDefs and param.len >= 3:
              for _ in 0 ..< param.len - 2:
                familyParamTypes.add(param[^2].repr)
        legacyTypeNames.incl($statement[1])
        if paramCount + nimIndexArity(kind) > 0:
          legacyTypeFamilies.incl($statement[1])
        if not constructors.isNil and constructors.kind == nnkStmtList:
          for constructor in constructors:
            if constructor.kind == nnkProcDef:
              let termCount = nimFormalArgCount(constructor[3])
              var applicationParamTypes = familyParamTypes
              if constructor[2].kind == nnkGenericParams:
                for genericParam in constructor[2]:
                  if genericParam.kind == nnkIdentDefs:
                    for _ in 0 ..< genericParam.len - 2:
                      applicationParamTypes.add(genericParam[^2].repr)
              if constructor[3].kind == nnkFormalParams:
                for i in 1 ..< constructor[3].len:
                  let param = constructor[3][i]
                  if param.kind == nnkIdentDefs:
                    for _ in 0 ..< param.len - 2:
                      applicationParamTypes.add(param[^2].repr)
              registerLegacyInfo($constructor[0], paramCount, termCount,
                requiresBrackets = paramCount > 0,
                applicationParamTypes = applicationParamTypes,
                familyParamCount = paramCount)
              if $constructor[0] in legacyCallInfo:
                legacyCallInfo[$constructor[0]].termParamNames =
                  nimFormalArgNames(constructor[3])
                legacyCallInfo[$constructor[0]].termParamDefaults =
                  nimFormalArgDefaults(constructor[3])
              if $statement[1] == "Nat":
                legacyNatConstructors.incl($constructor[0])
    of nnkImportStmt:
      for imported in statement:
        if imported.kind != nnkStrLit: continue
        let importedPath = resolveImportTarget(imported.strVal, sourceDir)
        if importedPath.len > 0:
          registerSurfaceLegacyInfo(readFile(importedPath), importedPath, seen)
    else:
      discard

proc qtyPrefix(n: NimNode): string =
  ## Eponym quantity prefix from a Nim param pragma:
  ## `ch {.linear.}` -> "1 ", `ch {.erased.}` -> "0 ",
  ## `ch {.unrestricted.}` -> "2 ", and `ch {.qvar(q).}` -> "q "
  ## (quantity *variable* binder, issue #151/#66).
  if n.kind == nnkPragmaExpr and n.len == 2 and n[1].kind == nnkPragma:
    for pr in n[1]:
      case pr.kind
      of nnkIdent:
        case $pr
        of "linear": return "1 "
        of "erased": return "0 "
        of "unrestricted": return "2 "
        else: error("eponymBlock: unknown quantity pragma: " & $pr &
                    " (want linear/erased/unrestricted or qvar(q))", pr)
      of nnkCall:
        if pr[0].kind == nnkIdent and $pr[0] == "qvar" and pr.len == 2 and
           pr[1].kind == nnkIdent:
          return $pr[1] & " "
        error("eponymBlock: unsupported param pragma (want linear/erased/unrestricted or qvar(q))", pr)
      else:
        error("eponymBlock: unsupported param pragma", pr)
    return ""
  return ""

proc nimExprToEponym(n: NimNode, strict = true): string
proc nimTypeToEponym(n: NimNode): string
proc isNilLiteralExpr(n: NimNode): bool
proc nilConstructorForType(typeNode: NimNode): string

proc lambdaBinderToEponym(n: NimNode): string =
  ## Convert one lambda binder from the Nim AST into the common surface form.
  var binder = n
  while binder.kind in {nnkPar, nnkTupleConstr} and binder.len == 1:
    binder = binder[0]
  if binder.kind == nnkExprColonExpr and binder.len == 2:
    let name = binder[0]
    return qtyPrefix(name) & binderName(name) & ": " &
           nimTypeToEponym(binder[1])
  if binder.kind in {nnkIdent, nnkSym, nnkPragmaExpr}:
    return qtyPrefix(binder) & binderName(binder)
  error("eponymBlock: lambda binders must be names, optionally annotated " &
        "with a type", binder)

proc isLambdaArrow(n: NimNode): bool =
  var node = n
  while node.kind in {nnkPar, nnkStmtListExpr} and node.len == 1:
    node = node[0]
  node.kind == nnkInfix and node.len == 3 and $node[0] == "=>"

proc nimLambdaArrowToEponym(lhs, body: NimNode): string =
  ## Nim's `=>` is left-associative. Flatten its AST back into the common
  ## right-associative lambda form before serializing the term.
  proc appendGroup(group: NimNode, specs: var seq[string]) =
    if group.kind notin {nnkCall, nnkObjConstr} or group.len == 0 or
       group[0].kind != nnkIdent or $group[0] != "lam":
      error("eponymBlock: `=>` is only supported after a lam binder group",
            group)
    if group.len == 1:
      error("eponymBlock: lambda needs at least one binder", group)
    for i in 1 ..< group.len:
      let binder = group[i]
      if binder.kind == nnkTableConstr:
        var implicitSpecs: seq[string] = @[]
        for pair in binder:
          if pair.kind != nnkExprColonExpr or pair.len != 2:
            error("eponymBlock: implicit lambda binders need names and types",
                  pair)
          implicitSpecs.add(binderName(pair[0]) & ": " &
                            nimTypeToEponym(pair[1]))
        if implicitSpecs.len == 0:
          error("eponymBlock: implicit lambda needs at least one binder",
                binder)
        specs.add("{" & implicitSpecs.join(", ") & "}")
      else:
        specs.add(lambdaBinderToEponym(binder))
  proc collectChain(node: NimNode, specs: var seq[string]) =
    if node.kind == nnkInfix and $node[0] == "=>":
      collectChain(node[1], specs)
      appendGroup(node[2], specs)
    else:
      appendGroup(node, specs)
  var specs: seq[string] = @[]
  collectChain(lhs, specs)
  "lam(" & specs.join(", ") & ") => " & nimExprToEponym(body)

proc ifExprToEponym(n: NimNode): string =
  var branches: seq[(NimNode, NimNode)] = @[]
  var elseBranch: NimNode = nil
  for branch in n:
    case branch.kind
    of nnkElifExpr, nnkElifBranch:
      if branch.len != 2:
        error("eponymBlock: if branch must have one condition and body", branch)
      branches.add((branch[0], branch[1]))
    of nnkElseExpr, nnkElse:
      if branch.len != 1:
        error("eponymBlock: else branch must have one body", branch)
      elseBranch = branch[0]
    else:
      error("eponymBlock: unsupported if branch " & $branch.kind, branch)
  if branches.len == 0 or elseBranch.isNil:
    error("eponymBlock: pure if expression requires a condition and an else branch", n)
  proc branchExpr(branch: NimNode): NimNode =
    if branch.kind == nnkStmtList:
      if branch.len != 1:
        error("eponymBlock: if branch must be one expression", branch)
      return branch[0]
    branch
  if elseBranch.kind == nnkStmtList:
    if elseBranch.len != 1:
      error("eponymBlock: else branch must be one expression", elseBranch)
    elseBranch = elseBranch[0]
  # Eponym applications are strict, while Nim conditionals evaluate only the
  # selected branch. Pass each branch as a unit thunk so a postulate (or any
  # other runtime-bound operation) in the unselected branch is not evaluated.
  var fallback = "(lam(_: unitTy) => " & nimExprToEponym(elseBranch) & ")"
  for i in countdown(branches.high, 0):
    let (condition, body) = branches[i]
    let yesBranch = "(lam(_: unitTy) => " &
      nimExprToEponym(branchExpr(body)) & ")"
    fallback = "ifThenElse (" & nimExprToEponym(condition) & ") " &
      yesBranch & " (" & fallback & ")"
  "(" & fallback & ") unitv"

template convFail(msg: string, n: NimNode, strict: bool) =
  ## Issue #478: converter failure. Strict (proc bodies, the default):
  ## abort the block like a parse error. Lenient (shed drafts):
  ## raise ValueError so the filling loop can gate the def instead of
  ## failing the whole block — a scratch draft may contain anything,
  ## including operators the converter does not know.
  if strict:
    error(msg, n)
  else:
    raise newException(ValueError, msg)

proc noMutationDiagnostic(n: NimNode): string =
  ## Issue #513: the phase-boundary surprise — a Nim programmer reaches for
  ## `var` or assignment, but the block body is translated to an Eponym
  ## term, and Eponym terms have no mutable variables: every binding is
  ## single-assignment. Say what was attempted and what replaces it, in one
  ## diagnostic.
  let what = if n.kind == nnkVarSection: "a `var` declaration"
             else: "an assignment"
  var name = ""
  if n.kind == nnkVarSection and n.len > 0 and n[0].len > 0 and
     n[0][0].kind in {nnkIdent, nnkSym}:
    name = " (`" & $n[0][0] & "`)"
  "eponymBlock: " & what & name &
    " has no meaning inside the block — the block body is translated to an " &
    "Eponym term, and Eponym terms have no mutable variables: every binding " &
    "is single-assignment. Use `let x = ... in ...` instead (an update step " &
    "becomes a new let-rebinding of x), express an updating loop as an " &
    "explicit recursive helper, or move the stateful code outside the block " &
    "and expose its result through a bound postulate"

proc nimCommandLamToEponym(n: NimNode, strict = true): string =
  ## Convert Nim's command-form lambda (`lam x. body`) to Eponym arrow
  ## syntax. Nim represents a nested chain such as `lam x. lam y. body`
  ## as `Command(lam, Command(DotExpr(x, lam), DotExpr(y, body)))`.
  if n.kind != nnkCommand or n.len != 2 or
     n[0].kind != nnkIdent or $n[0] != "lam":
    convFail("eponymBlock: unsupported command-form lambda", n, strict)
  let arg = n[1]
  if arg.kind == nnkDotExpr and arg.len == 2:
    return "lam(" & lambdaBinderToEponym(arg[0]) & ") => " &
           nimExprToEponym(arg[1], strict)
  if arg.kind == nnkCommand and arg.len == 2 and
     arg[0].kind == nnkDotExpr and arg[0].len == 2 and
     arg[0][1].kind == nnkIdent and $arg[0][1] == "lam":
    var nested = newNimNode(nnkCommand)
    nested.add(ident("lam"))
    nested.add(arg[1])
    # A command-form typed binder such as `(n : Nat)` is represented as a
    # tuple/colon AST, not an identifier. Reuse the expression converter so
    # typed binders survive in nested command lambdas.
    return "lam(" & lambdaBinderToEponym(arg[0][0]) & ") => " &
           nimCommandLamToEponym(nested, strict)
  convFail("eponymBlock: unsupported command-form lambda", n, strict)

proc nimCommandToEponym(n: NimNode, strict = true): string =
  ## Nim's command-call syntax (`suc n`) is also nnkCommand. Treat ordinary
  ## commands as applications and reserve the special parser for `lam`.
  ## Nim nests whitespace-separated command arguments in child Command
  ## nodes; flatten those arguments instead of grouping them as one term.
  if n.len == 0: convFail("eponymBlock: empty command expression", n, strict)
  if n[0].kind == nnkIdent and $n[0] == "lam":
    return nimCommandLamToEponym(n, strict)
  var args: seq[string] = @[]
  proc appendArg(a: NimNode) =
    if a.kind == nnkCommand and a.len > 0 and
       not (a[0].kind == nnkIdent and $a[0] == "lam"):
      appendArg(a[0])
      for j in 1 ..< a.len:
        appendArg(a[j])
    elif a.kind == nnkCommand:
      args.add("(" & nimCommandLamToEponym(a, strict) & ")")
    elif a.kind == nnkPar and a.len == 1 and
         (a[0].kind in {nnkCall, nnkCommand, nnkObjConstr} or
          (a[0].kind == nnkInfix and $a[0][0] == "=>")):
      # A parenthesized application used as an argument must KEEP its
      # parens: Eponym juxtaposition is left-associative, so stripping
      # them turns `f (g x)` into `f g x` = `(f g) x` (pre-existing
      # bug, surfaced by #478 draft filling).
      args.add("(" & nimExprToEponym(a[0], strict) & ")")
    elif a.kind in {nnkCall, nnkObjConstr} or
         (a.kind == nnkInfix and $a[0] == "=>"):
      args.add("(" & nimExprToEponym(a, strict) & ")")
    else:
      args.add(nimExprToEponym(a, strict))
  for i in 1 ..< n.len:
    appendArg(n[i])
  nimExprToEponym(n[0], strict) & " " & args.join(" ")

proc legacyCallInfoFromNimType(ty: NimNode): LegacyCallInfo

proc nimExprToEponym(n: NimNode, strict = true): string =
  ## Convert a Nim expression AST to Eponym source string.
  ## `strict=false` (shed drafts only) turns converter failures into
  ## catchable ValueErrors instead of aborting the block.
  case n.kind
  of nnkIdent:
    # Single syntax: Nim-safe names pass through verbatim — the parser
    # accepts `vecnil`, `unitv`, `unitTy`, `emptyTy`, `Univ`, and `_`
    # (hole) directly, so no translation is needed (issue #467/#469).
    $n
  of nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit:
    # In eponymBlock, integer literals are passed through verbatim and
    # overloaded by the elaborator (checkTm pkInt: Nat when the expected
    # type is Nat, primitive Int when it is Int) -- the same semantics
    # as string syntax. This also resolves Issue #8: nested literals in
    # eponymBlock bodies (e.g. cons(Int, 2, a, ...), eConst 3) now elaborate
    # per their expected type instead of always becoming Nat suc-chains.
    # Single syntax: `1` is the integer literal one.
    let v = n.intVal
    if v < 0: convFail("negative integer literal", n, strict)
    $v
  of nnkStmtList:
    # Proc body: convert let-statements to nested let...in, final expr is body
    if n.len == 0: convFail("eponymBlock: empty proc body", n, strict)
    # Collect lets and final expression
    var lets: seq[(string, string, string)] = @[]  # (name, type-or-"", value)
    var finalExpr = newEmptyNode()
    for stmt in n:
      if stmt.kind == nnkLetSection:
        for def in stmt:
          # nnkIdentDefs: [name, type, value]; the type may be Empty
          # (issue #151: typed lets keep their annotation)
          let name = $def[0]
          var tyAnn = ""
          var isNatBinding = false
          if def[1].kind != nnkEmpty:
            let declaredType = nimTypeToEponym(def[1])
            tyAnn = " : " & declaredType
            isNatBinding = declaredType == "Nat"
          let val = if isNilLiteralExpr(def[2]):
            if def[1].kind == nnkEmpty:
              convFail("eponymBlock: `nil` in a let binding needs an explicit " &
                "List[...] or Vec[...] type", def[2], strict)
            nilConstructorForType(def[1])
            else: nimExprToEponym(def[2], strict)
          let callInfoSource = if def[2].kind in {nnkIdent, nnkSym}:
            $def[2] else: ""
          if callInfoSource in legacyCallInfo and
              legacyCallInfo[callInfoSource].termCount > 0:
            legacyCallInfo[name] = legacyCallInfo[callInfoSource]
          elif def[1].kind == nnkProcTy:
            let callInfo = legacyCallInfoFromNimType(def[1])
            if callInfo.termCount > 0:
              legacyCallInfo[name] = callInfo
          if isNatBinding or isLegacyNatExpr(def[2]):
            scopedNatNames.incl(name)
          lets.add((name, tyAnn, val))
      elif stmt.kind in {nnkVarSection, nnkAsgn}:
        # Issue #513: `var` and assignment are the phase-boundary surprise —
        # name the conceptual mistake directly rather than falling through
        # to "proc body must be lets followed by single expr".
        convFail(noMutationDiagnostic(stmt), stmt, strict)
      else:
        # Final expression (or single expression)
        if finalExpr.kind != nnkEmpty:
          convFail("eponymBlock: proc body must be lets followed by single expr", n, strict)
        finalExpr = stmt
    if finalExpr.kind == nnkEmpty:
      convFail("eponymBlock: proc body must end with expression", n, strict)
    var res = nimExprToEponym(finalExpr, strict)
    # Wrap in let...in (innermost first, so reverse)
    for i in countdown(lets.len - 1, 0):
      let (nm, ty, vl) = lets[i]
      res = "let " & nm & ty & " = " & vl & " in " & res
    res
  of nnkObjConstr:
    # Pi(...)/Sig(...) type expressions in body position: Nim parses
    # them as object constructors, not calls. They are types, so route
    # through the type converter.
    nimTypeToEponym(n)
  of nnkCall:
    # byTac(refl) stays byTac(refl) (single syntax; issue #467/#469).
    if n[0].kind == nnkIdent and $n[0] == "byTac":
      if n.len != 2:
        convFail("byTac expects (tacticName)", n, strict)
      let t = n[1]
      if t.kind == nnkIdent: return "byTac(" & $t & ")"
      elif t.kind == nnkStrLit: return "byTac(\"" & t.strVal & "\")"
      else: convFail("byTac expects a tactic name (ident or string)", n, strict)
    # Pi/Sig in expression position, positional form Sig(name, Dom, Body):
    # Nim parses it as a call, not an obj-constr. Route to the type converter.
    if n[0].kind == nnkIdent and $n[0] in ["Pi", "Sig"]:
      return nimTypeToEponym(n)
    if n[0].kind == nnkIdent and $n[0] == "lam":
      convFail("eponymBlock: lambda call forms were removed; use " &
            "`lam(x: T) => body`", n, strict)
    warnCallStyleExplicitArgs(n)
    # f(a, b) -> f a b (with parens for nested calls to preserve grouping)
    var callArgs: seq[NimNode] = @[]
    for i in 1 ..< n.len: callArgs.add(n[i])
    let headName = if n[0].kind in {nnkIdent, nnkSym}: $n[0] else: ""
    if callArgs.anyIt(namedArgumentName(it).len > 0):
      if headName.len == 0 or headName notin legacyCallInfo:
        convFail("eponymBlock: named arguments need a known callable signature", n, strict)
      callArgs = orderCallArguments(callArgs,
        legacyCallInfo[headName].termParamNames,
        legacyCallInfo[headName].termParamDefaults, n)
    elif headName.len > 0 and headName in legacyCallInfo:
      callArgs = orderCallArguments(callArgs,
        legacyCallInfo[headName].termParamNames,
        legacyCallInfo[headName].termParamDefaults, n)
    var head = nimExprToEponym(n[0], strict)
    if isLambdaArrow(n[0]): head = "(" & head & ")"
    var args: seq[string] = @[]
    for a in callArgs:
      var unwrapped = a
      while unwrapped.kind in {nnkPar, nnkStmtListExpr} and
          unwrapped.len == 1:
        unwrapped = unwrapped[0]
      if unwrapped.kind == nnkTupleConstr and unwrapped.len >= 2:
        # Issue #467 (Nim call rule): a tuple argument needs double
        # parens — `f ((a, b))` — since `f (a, b)` is now the
        # two-argument call, not `f` applied to the pair.
        args.add("(" & nimExprToEponym(a, strict) & ")")
      elif a.kind == nnkPar and a.len == 1 and
           (a[0].kind in {nnkCall, nnkCommand, nnkObjConstr,
                          nnkBracketExpr} or
            (a[0].kind == nnkInfix and $a[0][0] == "=>")):
        # Same paren-preservation as the command path below: stripping
        # turns `f (g x)` into `f g x` = `(f g) x`.
        args.add("(" & nimExprToEponym(a[0], strict) & ")")
      elif a.kind in {nnkCall, nnkObjConstr, nnkCommand, nnkBracketExpr} or
           (a.kind == nnkInfix and $a[0] == "=>"):
        # Issue #869: a bracket application argument (`f(map[Nat, Nat])`)
        # converts to a juxtaposition (`map Nat Nat`), so it needs the
        # same grouping as a call argument; unparenthesized it splices
        # into the outer application (`f map Nat Nat`). Command form is
        # exempt: `Vec Float[i]` is a command whose bracket binds to the
        # last argument, and splicing is its meaning.
        # Parenthesize if arg is a call or obj-constr (Pi/Sig type args
        # parse as nnkObjConstr in expression position and need grouping too)
        args.add("(" & nimExprToEponym(a, strict) & ")")
      else:
        args.add(nimExprToEponym(a, strict))
    if args.len == 0: head
    else: head & " " & args.join(" ")
  of nnkPar:
    # (x) -> x (parenthesized)
    if n.len == 1: nimExprToEponym(n[0], strict)
    else: "(" & n.mapIt(nimExprToEponym(it, strict)).join(", ") & ")"
  of nnkCommand:
    nimCommandToEponym(n, strict)
  of nnkBracketExpr:
    if n.len < 2:
      convFail("eponymBlock: bracket application needs explicit arguments", n, strict)
    var parts = @[nimExprToEponym(n[0], strict)]
    for i in 1 ..< n.len:
      let arg = n[i]
      var value: string
      value = nimExprToEponym(arg, strict)
      var unwrappedArg = arg
      while unwrappedArg.kind in {nnkPar, nnkStmtListExpr} and
          unwrappedArg.len == 1:
        unwrappedArg = unwrappedArg[0]
      if unwrappedArg.kind == nnkTupleConstr and unwrappedArg.len >= 2:
        # Issue #467 (Nim call rule): a tuple bracket argument needs
        # double parens, like a tuple call argument.
        parts.add("(" & value & ")")
      elif arg.kind in {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr,
                        nnkInfix, nnkPrefix}:
        parts.add("(" & value & ")")
      else:
        parts.add(value)
    parts.join(" ")
  of nnkInfix:
    if $n[0] == "=>":
      return nimLambdaArrowToEponym(n[1], n[2])
    if $n[0] in ["and", "or"]:
      # Nim's Boolean operators short-circuit. Eponym application is strict,
      # so lower the right operand as a thunk under the checked Bool case
      # split instead of passing it to the strict `and`/`or` definitions.
      let left = nimExprToEponym(n[1], strict)
      let right = nimExprToEponym(n[2], strict)
      if $n[0] == "and":
        return "ifThenElse (" & left & ") " &
          "(lam(_: unitTy) => " & right & ") " &
          "(lam(_: unitTy) => false) unitv"
      return "ifThenElse (" & left & ") " &
        "(lam(_: unitTy) => true) " &
        "(lam(_: unitTy) => " & right & ") unitv"
    if $n[0] == "!=":
      return "not (boolEq (" & nimExprToEponym(n[1], strict) & ") (" &
        nimExprToEponym(n[2], strict) & "))"
    let prim = case $n[0]
      of "+": "addInt"
      of "-": "subInt"
      of "*": "mulInt"
      of "==": "boolEq"
      else: convFail("eponymBlock: unsupported pure operator '" & $n[0] & "'",
                  n[0], strict)
    prim & " (" & nimExprToEponym(n[1], strict) & ") (" &
      nimExprToEponym(n[2], strict) & ")"
  of nnkPrefix:
    if $n[0] == "-":
      "subInt 0 (" & nimExprToEponym(n[1], strict) & ")"
    elif $n[0] == "not":
      "not (" & nimExprToEponym(n[1], strict) & ")"
    else:
      convFail("eponymBlock: unsupported pure prefix operator '" & $n[0] & "'",
            n[0], strict)
  of nnkIfExpr, nnkIfStmt:
    ifExprToEponym(n)
  of nnkStmtListExpr:
    if n.len == 1: nimExprToEponym(n[0], strict)
    else: convFail("eponymBlock: expected one expression in type index", n, strict)
  of nnkDotExpr:
    # p.x -> (p).x (record projection, issue #37; the surface parser
    # resolves it against the record table at elaboration time).
    # The LHS is parenthesized: in `mkPt(x, y).x` the dot must not
    # rebind to `y`.
    "(" & nimExprToEponym(n[0], strict) & ")." & nimExprToEponym(n[1], strict)
  of nnkTupleConstr:
    # (t : T) ascription (Nim parses it as a 1-tuple of ExprColonExpr);
    # (a, b) -> (a, b) [Eponym pair syntax]
    if n.len == 1 and n[0].kind == nnkExprColonExpr and n[0].len == 2:
      "(" & nimExprToEponym(n[0][0], strict) & " : " & nimTypeToEponym(n[0][1]) & ")"
    else:
      "(" & n.mapIt(nimExprToEponym(it, strict)).join(", ") & ")"
  of nnkVarSection, nnkAsgn:
    # Issue #513: `var` / assignment in expression or top-level block
    # position (the proc-body statement list intercepts these earlier for
    # precise line info) — same conceptual diagnostic.
    convFail(noMutationDiagnostic(n), n, strict)
  of nnkStrLit, nnkTripleStrLit:
    # Issue #512: the classic surprise — a Nim programmer writes `"hello"`
    # expecting a string value, but Eponym has no string literal syntax.
    # `String` (lib/text.ep) is an opaque host type: its values are
    # constructed in Nim and cross the boundary through the runtime mapping,
    # and string operations are host-bound postulates. Say what the literal
    # is (a Nim string literal) and the two ways to get the value in.
    let lit = n.strVal
    let shown = if lit.len <= 24: lit
                else: lit[0 ..< 21] & "..."
    convFail("eponymBlock: string literal '\"" & shown &
      "\"' is not an Eponym `String` value. This is a Nim string literal, " &
      "but Eponym has no string literal syntax: `String` (from lib/text.ep) " &
      "is an opaque host type — string values are constructed in Nim and " &
      "cross the boundary through the runtime mapping " &
      "(`runtimeType(String, string)`), and string operations are host-bound " &
      "postulates. Move the literal outside the block and expose it through " &
      "a bound postulate, or pass it as a `string` argument of the checked " &
      "wrapper and work with it as `String` inside the block", n, strict)
  else:
    convFail("eponymBlock: unsupported Nim expression shape '" & $n.kind &
      "'; express the operation in supported Eponym syntax, or move the Nim " &
      "expression outside the block and expose it through a bound postulate",
      n, strict)

proc piSigToEponym(n: NimNode): string
  ## Convert Pi(...)/Sig(...) (nnkCall or nnkObjConstr) to Eponym.
  ## Pi(x: A, y {.linear.}: B, C) -> Pi(x: A, Pi(1 y: B, C))
  ## Sig(x: A, B) -> Sig(x: A, B) ; Sig(A, B) -> Sig(A, B)
  ## Note: Nim parses `Pi(x: A, ...)` with named binders as nnkObjConstr,
  ## not nnkCall, so both shapes must be handled.

proc nimTypeToEponym(n: NimNode): string =
  ## Convert a Nim type AST to Eponym type string.
  case n.kind
  of nnkIdent:
    # Single syntax: pass through verbatim (see nimExprToEponym).
    $n
  of nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit:
    # Integer literal in type position: passed through verbatim; the
    # elaborator overloads it against the expected type (Nat or Int),
    # exactly as in string syntax (Issues #8, #115).
    # Single syntax: `1` is the integer literal one.
    let v = n.intVal
    if v < 0: error("negative integer literal in type", n)
    $v
  of nnkBracketExpr:
    if n.len < 2:
      error("eponymBlock: bracket type application needs explicit arguments", n)
    let head = nimTypeToEponym(n[0])
    var args: seq[string] = @[]
    for i in 1 ..< n.len:
      let a = n[i]
      if (a.kind == nnkCall and
          (a.len > 1 or a[0].kind == nnkBracketExpr)) or a.kind in
          {nnkObjConstr, nnkBracketExpr, nnkIfExpr, nnkIfStmt,
           nnkStmtListExpr} or
          a.kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
                     nnkInt64Lit} or isLambdaArrow(a):
        args.add("(" & nimTypeToEponym(a) & ")")
      else:
        args.add(nimTypeToEponym(a))
    head & " " & args.join(" ")
  of nnkProcTy:
    if n.len != 2 or n[0].kind != nnkFormalParams or n[0].len < 2:
      error("runtime proc types require at least one named argument", n)
    var resultType = nimTypeToEponym(n[0][0])
    var params: seq[(string, NimNode)] = @[]
    for i in 1 ..< n[0].len:
      let p = n[0][i]
      if p.kind != nnkIdentDefs or p.len < 3:
        error("runtime proc types require ordinary named arguments", p)
      for j in 0 ..< p.len - 2:
        let name = if p[j].kind == nnkEmpty: "callbackArg" & $params.len
                   else: $p[j]
        params.add((name, p[^2]))
    for i in countdown(params.high, 0):
      resultType = "Pi(" & params[i][0] & ": " &
        nimTypeToEponym(params[i][1]) & ", " & resultType & ")" 
    resultType
  of nnkCall:
    # Tactic term in type position (issue #151): byTac(refl) passes through.
    if n[0].kind == nnkIdent and $n[0] == "byTac":
      return nimExprToEponym(n)
    # Vec(Int, three) -> Vec Int three (paren nested calls)
    # For zero-arg calls like zero(), just return head (no parens needed)
    if n[0].kind == nnkIdent and $n[0] in ["Pi", "Sig"]:
      return piSigToEponym(n)
    if n[0].kind == nnkIdent and $n[0] == "lam":
      error("eponymBlock: lambda calls are not type expressions; use " &
            "`lam(x: T) => body` in term position", n)
    warnCallStyleTypeArgs(n)
    let head = nimTypeToEponym(n[0])
    if n.len == 1:
      head
    else:
      var args: seq[string] = @[]
      for i in 1 ..< n.len:
        let a = n[i]
        # Paren if arg is a call with args, an obj-constr (Pi/Sig type args
        # parse as nnkObjConstr and need grouping too), or an int literal
        # (suc chain needs grouping)
        if (a.kind == nnkCall and
            (a.len > 1 or a[0].kind == nnkBracketExpr)) or
            a.kind == nnkObjConstr or a.kind in
            {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit} or
            isLambdaArrow(a):
          args.add("(" & nimTypeToEponym(a) & ")")
        else:
          args.add(nimTypeToEponym(a))
      head & " " & args.join(" ")
  of nnkObjConstr:
    # Nim parses `Pi(x: A, y {.linear.}: B, C)` (named binders) as an object
    # constructor, not a call. Only Pi/Sig are meaningful here.
    if n[0].kind == nnkIdent and $n[0] in ["Pi", "Sig"]:
      return piSigToEponym(n)
    error("eponymBlock: unsupported object construction in type: " & $n[0], n)
  of nnkInfix:
    # A -> B -> A -> B (right associative, as in Eponym)
    if $n[0] == "->" and n.len == 3:
      nimTypeToEponym(n[1]) & " -> " & nimTypeToEponym(n[2])
    elif $n[0] == "=>" and n.len == 3:
      # Lambda terms can appear inside type-level indices, e.g. a predicate
      # argument `All[Nat, lam(x: Nat) => Nat, ...]`.
      nimExprToEponym(n)
    else:
      error("eponymBlock: unsupported infix in type: " & $n[0], n)
  of nnkPar:
    # Preserve explicit grouping: (A -> B) -> C must not flatten to
    # A -> B -> C, and (Pi (n : Nat). ...) -> ... must not let the Pi body
    # swallow the rest of the arrow chain (issue #151: the natElim motive
    # method needs those parens).
    if n.len == 1: "(" & nimTypeToEponym(n[0]) & ")"
    else: error("eponymBlock: unexpected parenthesized form in type", n)
  else:
    nimExprToEponym(n)

proc piSigToEponym(n: NimNode): string =
  let isPi = $n[0] == "Pi"
  if n.len < 3: error($n[0] & " expects binders and a body", n)
  # Sig in Call form (positional args, no colons): Sig(name, Dom, Body).
  if not isPi and n.kind == nnkCall:
    if n.len == 4 and n[1].kind == nnkIdent:
      return "Sig(" & $n[1] & ", " & nimTypeToEponym(n[2]) & ", " & nimTypeToEponym(n[3]) & ")"
    elif n.len == 3:
      return "Sig(" & nimTypeToEponym(n[1]) & ", " & nimTypeToEponym(n[2]) & ")"
    else:
      error("Sig expects (binder, dom, body) or (dom, body)", n)
  # Single syntax: nested call forms, innermost first. A table-constr
  # binder group becomes one Pi{...} wrapper; a named binder becomes
  # one Pi(...)/Sig(...) wrapper. Quantity prefixes pass through.
  var acc = nimTypeToEponym(n[^1])
  for i in countdown(n.len - 2, 1):
    let b = n[i]
    if b.kind == nnkTableConstr:
      # {A : T, ...} -> implicit binders (Pi only). Each pair: name : type.
      if not isPi: error("implicit binders only meaningful in Pi", b)
      var pairs: seq[string] = @[]
      for pair in b:
        if pair.kind != nnkExprColonExpr or pair.len != 2 or pair[0].kind != nnkIdent:
          error("implicit binder must have form {name : type}", b)
        pairs.add($pair[0] & ": " & nimTypeToEponym(pair[1]))
      acc = "Pi{" & pairs.join(", ") & ", " & acc & "}"
    elif b.kind == nnkExprColonExpr and b.len == 2:
      let q = qtyPrefix(b[0])
      let nm = binderName(b[0])
      let dom = nimTypeToEponym(b[1])
      if isPi:
        acc = "Pi(" & q & nm & ": " & dom & ", " & acc & ")"
      else:
        acc = "Sig(" & q & nm & ": " & dom & ", " & acc & ")"
    elif not isPi:
      # Sig(A, B): anonymous binder.
      acc = "Sig(" & nimTypeToEponym(b) & ", " & acc & ")"
    else:
      error("Pi binder must have form name: type", b)
  acc

proc patToEponym(n: NimNode): string =
  ## Clause patterns are surface *atoms*; constructor applications need
  ## parens in surface syntax (`(suc m)`), so wrap calls (issue #151).
  ## Pattern arguments are the constructor telescope only: family
  ## parameters are implicit in a pattern, so a nested container
  ## pattern is `some(t)` / `cons(t, ts)` / `nil` exactly as in `.ep`
  ## source (#581), and bracket family-parameter arguments
  ## (`some[Tree[m]](t)`) drop out. Bracket arguments past the family
  ## parameters are telescope binders (e.g. an explicit `Univ`
  ## argument) and stay as pattern arguments. The term-position
  ## call-style check does not apply inside a pattern.
  case n.kind
  of nnkIdent, nnkSym:
    $n
  of nnkNilLit:
    "nil"
  of nnkCall:
    var head = ""
    var bracketArgs: seq[NimNode] = @[]
    if n[0].kind in {nnkIdent, nnkSym}:
      head = $n[0]
    elif n[0].kind == nnkNilLit:
      head = "nil"
    elif n[0].kind == nnkBracketExpr and n[0].len >= 1:
      if n[0][0].kind in {nnkIdent, nnkSym}:
        head = $n[0][0]
      elif n[0][0].kind == nnkNilLit:
        head = "nil"
      for i in 1 ..< n[0].len: bracketArgs.add(n[0][i])
    if head.len == 0:
      let s = nimExprToEponym(n)
      if n.len > 1: "(" & s & ")" else: s
    else:
      let drop = if head in legacyCallInfo:
                   legacyCallInfo[head].familyParamCount
                 else: 0
      var args: seq[string] = @[]
      for i in drop ..< bracketArgs.len:
        args.add(patToEponym(bracketArgs[i]))
      for i in 1 ..< n.len:
        args.add(patToEponym(n[i]))
      if args.len == 0: head
      else: "(" & head & " " & args.join(" ") & ")"
  of nnkBracketExpr:
    if n.len >= 1 and n[0].kind in {nnkIdent, nnkSym}:
      let head = $n[0]
      let drop = if head in legacyCallInfo:
                   legacyCallInfo[head].familyParamCount
                 else: 0
      var args: seq[string] = @[]
      for i in 1 + drop ..< n.len:
        args.add(patToEponym(n[i]))
      if args.len == 0: head
      else: "(" & head & " " & args.join(" ") & ")"
    elif n.len >= 1 and n[0].kind == nnkNilLit:
      "nil"
    else:
      nimExprToEponym(n)
  of nnkPar:
    if n.len == 1: patToEponym(n[0])
    else: nimExprToEponym(n)
  else:
    nimExprToEponym(n)

proc legacyCallInfoFromNimType(ty: NimNode): LegacyCallInfo =
  if ty.kind == nnkProcTy and ty.len == 2 and
      ty[0].kind == nnkFormalParams:
    result.termParamNames = nimFormalArgNames(ty[0])
    result.termParamDefaults = nimFormalArgDefaults(ty[0])
  let declarations = parseProgram("postulate(__legacyCallable, " &
    nimTypeToEponym(ty) & ")")
  for declaration in declarations:
    if declaration.kind != dkPostulate: continue
    var current = declaration.ty
    while not current.isNil and current.kind == pkPi:
      result.applicationParamTypes.add($current.c1)
      let isType = current.c1.kind in {pkUniv, pkUnivN}
      if current.impl or isType:
        inc result.explicitCount
        if result.explicitCount == 1:
          result.firstExplicitNat = current.c1.kind == pkVar and
            current.c1.name == "Nat"
          result.requiresBrackets = not current.impl and isType
      else:
        inc result.termCount
      current = current.c2
    break

proc isNilLiteralExpr(n: NimNode): bool =
  if n.kind == nnkNilLit: return true
  if n.kind in {nnkPar, nnkStmtList} and n.len == 1:
    return isNilLiteralExpr(n[0])
  false

proc nilConstructorForType(typeNode: NimNode): string =
  # The Eponym List/Vec constructors are polymorphic functions, so Nim's
  # expected type must supply their element type argument.
  if typeNode.kind != nnkBracketExpr or typeNode.len < 2 or
      $typeNode[0] notin ["List", "Vec"]:
    error("eponymBlock: `nil` expression needs a List[...] or Vec[...] " &
      "type", typeNode)
  let elementType = nimTypeToEponym(typeNode[1])
  "vecnil (" & elementType & ")"

proc procDefToEponym(n: NimNode): string =
  ## Convert nnkProcDef to "proc name (generic binders) (params) : ret = body".
  # n[0] = name, n[1] = empty (pragma?), n[2] = generic params,
  # n[3] = formal params, n[4] = empty, n[5] = empty, n[6] = body
  let name = $n[0]
  let params = n[3]  # nnkFormalParams: [returnType, param1, param2, ...]
  let priorScopedTypeNames = toSeq(scopedLegacyTypeNames)
  let priorNatNames = toSeq(scopedNatNames)
  scopedLegacyTypeNames.clear()
  scopedNatNames.clear()
  var genericBinders: seq[string] = @[]
  if n[2].kind != nnkEmpty:
    for genericParam in n[2]:
      if genericParam.kind != nnkIdentDefs or
          genericParam[^2].kind == nnkEmpty:
        error("eponymBlock: explicit generic parameters need Eponym type annotations", genericParam)
      let ty = nimTypeToEponym(genericParam[^2])
      for i in 0 ..< genericParam.len - 2:
        genericBinders.add("(" & binderName(genericParam[i]) & " : " & ty & ")")
        if ty == "Univ": scopedLegacyTypeNames.incl(binderName(genericParam[i]))
        if ty == "Nat": scopedNatNames.incl(binderName(genericParam[i]))
  var paramStrs: seq[string] = @[]
  var retTy = "Univ"
  if params.len > 0 and params[0].kind != nnkEmpty:
    retTy = nimTypeToEponym(params[0])
  for i in 1 ..< params.len:
    let p = params[i]  # nnkIdentDefs: [name1, name2, ..., type, default]
    let ty = nimTypeToEponym(p[^2])
    for j in 0 ..< p.len - 2:
      let q = qtyPrefix(p[j])
      paramStrs.add("(" & q & binderName(p[j]) & " : " & ty & ")")
      if ty == "Univ": scopedLegacyTypeNames.incl(binderName(p[j]))
      if ty == "Nat": scopedNatNames.incl(binderName(p[j]))
  let priorCallableInfos = toSeq(legacyCallInfo.pairs)
  for i in 1 ..< params.len:
    let formal = params[i]
    if formal.kind != nnkIdentDefs: continue
    let callableInfo = legacyCallInfoFromNimType(formal[^2])
    if callableInfo.explicitCount == 0 and callableInfo.termCount == 0: continue
    for j in 0 ..< formal.len - 2:
      let nameNode = if formal[j].kind == nnkPragmaExpr:
        formal[j][0] else: formal[j]
      let name = $nameNode
      legacyCallInfo[name] = callableInfo
  var body: string
  if isNilLiteralExpr(n[6]):
    body = nilConstructorForType(params[0])
  else:
    body = nimExprToEponym(n[6])
  legacyCallInfo.clear()
  for (callName, callInfo) in priorCallableInfos:
    legacyCallInfo[callName] = callInfo
  scopedLegacyTypeNames.clear()
  for typeName in priorScopedTypeNames: scopedLegacyTypeNames.incl(typeName)
  scopedNatNames.clear()
  for natName in priorNatNames: scopedNatNames.incl(natName)
  let genericStr = if genericBinders.len == 0: ""
                   else: " " & genericBinders.join(" ")
  "proc " & name & genericStr & " " & paramStrs.join(" ") & " : " & retTy &
    " = " & body & "\n"

proc hasStagedTypePragma(n: NimNode): bool =
  ## `{.stagedType.}` is a host-side staging annotation (issue #524 renamed
  ## the #499 `{.runtimeType.}` pragma; the `runtimeType(EponymType, NimType)`
  ## representation-mapping call form is unchanged).  It must be read
  ## before procDefToEponym serializes the declaration because pragmas are not
  ## part of the Eponym surface grammar.
  if n.kind != nnkProcDef or n.len <= 4 or n[4].kind != nnkPragma:
    return false
  for pragma in n[4]:
    if pragma.kind in {nnkIdent, nnkSym} and $pragma == "stagedType":
      return true
  false

proc hasOldRuntimeTypePragma(n: NimNode): bool =
  ## Detect the pre-#524 `{.runtimeType.}` pragma spelling so users get a
  ## migration error instead of silently losing the staging marker.
  if n.kind != nnkProcDef or n.len <= 4 or n[4].kind != nnkPragma:
    return false
  for pragma in n[4]:
    if pragma.kind in {nnkIdent, nnkSym} and $pragma == "runtimeType":
      return true
  false

proc defCallToEponym(st: NimNode): string =
  ## def(isZero, Nat -> Bool):
  ##   clause([zero], true)
  ##   clause([suc(n)], false)
  ## -> def(isZero, Nat -> Bool): / clause([zero], true) / ...
  ## (issue #151: clause-style definitions embedded; issue #42: reused
  ## for defs inside a mutual block; single syntax: call-form def).
  if st.len < 4 or st[1].kind != nnkIdent:
    error("def expects (name, type) with a block of clause([pats], rhs)", st)
  result = "def(" & $st[1] & ", " & nimTypeToEponym(st[2]) & "):\n"
  let blk = st[st.len - 1]
  if blk.kind != nnkStmtList:
    error("def expects a block of clause([pats], rhs) statements", st)
  for c in blk:
    if c.kind != nnkCall or c[0].kind != nnkIdent or $c[0] != "clause":
      error("def block expects clause([pattern, ...], rhs) statements", c)
    if c.len != 3 or c[1].kind != nnkBracket:
      error("clause expects ([pattern, ...], rhs)", c)
    var pats: seq[string] = @[]
    for p in c[1]: pats.add(patToEponym(p))
    result.add("clause([" & pats.join(", ") & "], " & nimExprToEponym(c[2]) & ")\n")

proc dataCallToEponym(st: NimNode): string =
  ## Convert one Nim `data(...):` block to the canonical Eponym data syntax.
  if st.len < 3 or st[0].kind != nnkIdent or $st[0] != "data":
    error("data expects (name, type) with a constructor block", st)
  let name = $st[1]
  var paramStr = ""
  var tyNode: NimNode
  var blkIdx: int
  if st[2].kind == nnkBracket:
    if st.len < 5:
      error("data with params expects (name, [params], kind) with block", st)
    var pStrs: seq[string] = @[]
    for p in st[2]:
      if p.kind == nnkExprColonExpr:
        pStrs.add($p[0] & ": " & nimTypeToEponym(p[1]))
      else:
        error("data params must be [name: type]", p)
    paramStr = if pStrs.len == 0: ""
      else: ", [" & pStrs.join(", ") & "]"
    tyNode = st[3]
    blkIdx = 4
  else:
    tyNode = st[2]
    blkIdx = 3
  result = "data(" & name & paramStr & ", " & nimTypeToEponym(tyNode) &
    ") where\n"
  let blk = st[blkIdx]
  if blk.kind != nnkStmtList:
    error("data expects a block of constructors", st)
  for ctor in blk:
    if ctor.kind != nnkProcDef:
      error("data block expects proc constructors", ctor)
    let cparams = ctor[3]
    var cparamStrs: seq[string] = @[]
    var cretTy = "_"
    if cparams.len > 0 and cparams[0].kind != nnkEmpty:
      cretTy = nimTypeToEponym(cparams[0])
    for i in 1 ..< cparams.len:
      let p = cparams[i]
      let ty2 = nimTypeToEponym(p[^2])
      for j in 0 ..< p.len - 2:
        cparamStrs.add("(" & qtyPrefix(p[j]) & binderName(p[j]) & " : " &
          ty2 & ")")
    result.add("| " & $ctor[0] & " " & cparamStrs.join(" ") & " : " &
      cretTy & "\n")

type DiagnosticSourceLoc = tuple[filename: string, line, column: int]

proc checkedDefinitionSourceLoc(body: NimNode, name: string):
    tuple[line, col: int] =
  ## Find the Nim declaration that generated a local Eponym definition.
  ## Imported definitions have no source declaration in this macro body and
  ## are intentionally omitted from editor hover metadata.
  for st in body:
    if st.kind == nnkProcDef and $st[0] == name:
      let info = st[0].lineInfoObj
      if info.line > 0:
        return (info.line, max(1, info.column + 1))

proc checkedPostulateSourceLoc(body: NimNode, globals: Globals,
    name: string): string =
  ## Prefer the Nim AST location for a postulate declared in this block.
  ## Imported postulates retain their parser location on the global entry,
  ## so expose that file/line/column when available.
  for st in body:
    if st.kind == nnkCall and st.len >= 2 and $st[0] == "postulate" and
        $st[1] == name:
      let info = st.lineInfoObj
      if info.line > 0:
        return extractFilename(info.filename) & ":" & $info.line
  if name in globals:
    let loc = globals[name].loc
    if loc.line > 0 and loc.source.len > 0 and not loc.source.startsWith("<"):
      return loc.source & ":" & $loc.line & ":" & $loc.col

proc diagnosticSourceLoc(n: NimNode): DiagnosticSourceLoc =
  ## The string form puts each checked definition on one line. Prefer the
  ## source location of its final body expression so elaboration errors point
  ## to the user expression rather than the generated string line.
  if n.kind == nnkProcDef and n.len > 6:
    var body = n[6]
    while body.kind == nnkStmtList and body.len > 0:
      body = body[^1]
    if not body.isNil:
      let info = body.lineInfoObj
      return (info.filename, info.line, info.column)
  let info = n.lineInfoObj
  (info.filename, info.line, info.column)

proc blockToEponymInternal(body: NimNode, sourceDir: string,
    sourceLineMap: var seq[DiagnosticSourceLoc], captureSourceMap: bool): string =
  ## Convert a block of Nim AST to Eponym source program.
  let baseDir = if sourceDir.len > 0: sourceDir else: callerDir(body)
  registerNimLegacyInfo(body, baseDir)
  result = ""
  for st in body:
    let statementStart = result.len
    case st.kind
    of nnkProcDef:
      result.add(procDefToEponym(st))
    of nnkImportStmt:
      # Issue #131: import "../../lib/nat.ep" -> import "../../lib/nat.ep"
      # (Eponym source line). Paths resolve relative to the Nim file
      # containing the eponymBlock call (see the eponymBlock macro below).
      for p in st:
        if p.kind != nnkStrLit:
          error("eponymBlock: import expects a string path, e.g. import \"lib/nat.ep\"", p)
        result.add("import \"" & p.strVal & "\"\n")
    of nnkCall:
      let head = $st[0]
      if head == "postulate":
        # postulate(Int, Univ) stays postulate(Int, Univ) (single syntax).
        if st.len != 3: error("postulate expects (name, type)", st)
        result.add("postulate(" & $st[1] & ", " & nimTypeToEponym(st[2]) & ")\n")
      elif head == "elim":
        # elim(boolElim, Pi(C: Bool -> Univ, ...)) stays in call form.
        # (issue #151: smoke tests 07/08 embedded)
        if st.len != 3 or st[1].kind != nnkIdent:
          error("elim expects (name, type)", st)
        result.add("elim(" & $st[1] & ", " & nimTypeToEponym(st[2]) & ")\n")
      elif head == "red":
        # red(boolElim(C, t, f, true), t) stays in call form.
        # (issue #151: smoke tests 07/08 embedded)
        if st.len != 3:
          error("red expects (lhs, rhs)", st)
        result.add("red(" & nimExprToEponym(st[1]) & ", " &
                   nimExprToEponym(st[2]) & ")\n")
      elif head == "def":
        result.add(defCallToEponym(st))
      elif head == "mutual":
        # mutual:
        #   def(even, Nat -> Bool): clause([zero], true) ...
        #   def(odd, Nat -> Bool): ...
        # or mutual:
        #   data(Expr, Nat -> Univ): ...
        #   data(Pattern, Nat -> Univ): ...
        # (issues #42 and #724: grouped declarations embedded)
        if st.len != 2:
          error("mutual expects a block of def or data groups", st)
        let mblk = st[1]
        if mblk.kind != nnkStmtList:
          error("mutual expects a block of def or data groups", st)
        result.add("mutual\n")
        var ngroups = 0
        var groupKind = ""
        for d in mblk:
          if d.kind != nnkCall or d[0].kind != nnkIdent or
              ($d[0] != "def" and $d[0] != "data"):
            error("mutual block expects def or data groups", d)
          let kind = $d[0]
          if groupKind.len == 0: groupKind = kind
          elif groupKind != kind:
            error("mutual block cannot mix def and data groups", d)
          if kind == "def": result.add(defCallToEponym(d))
          else: result.add(dataCallToEponym(d))
          inc ngroups
        if ngroups == 0:
          error("mutual needs at least one group", st)
        if groupKind == "data" and ngroups < 2:
          error("mutual data needs at least two data groups", st)
      elif head == "data":
        # data(Nat, Univ): block stays data(Nat, Univ) where | ...
        # data(Vec, [A: Univ], Nat -> Univ): block stays in call form.
        if st.len < 3: error("data expects (name, type) with block", st)
        let name = $st[1]
        # Check if we have params: data(Vec, [A: Univ], kind)
        var paramStr = ""
        var tyNode: NimNode
        var blkIdx: int
        if st[2].kind == nnkBracket:
          # Parameterized: data(Name, [params], kind)
          if st.len < 5: error("data with params expects (name, [params], kind) with block", st)
          let params = st[2]
          var pStrs: seq[string] = @[]
          for p in params:
            # p is ExprColonExpr(A, Univ) or IdentDefs?
            if p.kind == nnkExprColonExpr:
              pStrs.add($p[0] & ": " & nimTypeToEponym(p[1]))
            else:
              error("data params must be [name: type]", p)
          # An empty parameter list means no parameters (e.g. the
          # `data(Session, [], Univ)` shape); emit the no-params form.
          paramStr = if pStrs.len == 0: "" else: ", [" & pStrs.join(", ") & "]"
          tyNode = st[3]
          blkIdx = 4
        else:
          # Simple: data(Name, kind)
          tyNode = st[2]
          blkIdx = 3
        let ty = nimTypeToEponym(tyNode)
        result.add("data(" & name & paramStr & ", " & ty & ") where\n")
        # The block is at blkIdx
        let blk = st[blkIdx]
        if blk.kind != nnkStmtList:
          error("data expects a block of constructors", st)
        for ctor in blk:
          if ctor.kind != nnkProcDef:
            error("data block expects proc constructors", ctor)
          var cname = $ctor[0]
          # Single syntax: `vecnil` is the surface spelling (the parser
          # maps it to the `nil` constructor); no translation here.
          let cparams = ctor[3]
          var cparamStrs: seq[string] = @[]
          var cretTy = "_"
          if cparams.len > 0 and cparams[0].kind != nnkEmpty:
            cretTy = nimTypeToEponym(cparams[0])
          for i in 1 ..< cparams.len:
            let p = cparams[i]
            let ty2 = nimTypeToEponym(p[^2])
            for j in 0 ..< p.len - 2:
              let q = qtyPrefix(p[j])
              cparamStrs.add("(" & q & binderName(p[j]) & " : " & ty2 & ")")
          result.add("| " & cname & " " & cparamStrs.join(" ") & " : " & cretTy & "\n")
      elif head == "record":
        # record(Point): block stays record(Point): | ...
        # block statements are field(name, Type) calls (issue #37)
        if st.len != 3 or st[1].kind != nnkIdent:
          error("record expects (name) with a block of field(name, type)", st)
        let name = $st[1]
        result.add("record(" & name & "):\n")
        let blk = st[2]
        if blk.kind != nnkStmtList:
          error("record expects a block of field(name, type) statements", st)
        for f in blk:
          if f.kind != nnkCall or f[0].kind != nnkIdent or $f[0] != "field":
            error("record block expects field(name, type) statements", f)
          if f.len != 3 or f[1].kind != nnkIdent:
            error("field expects (name, type)", f)
          result.add("| " & $f[1] & " : " & nimTypeToEponym(f[2]) & "\n")
      elif head == "bindPostulate":
        # Host binding is consumed by eponymBlock after checking its Eponym
        # contract; it is not part of the Eponym source text.
        if st.len < 3 or st[1].kind != nnkIdent:
          error("bindPostulate expects (postulateName, nimProcedure[, EponymType...])", st)
      elif head == "bindPostulateValue":
        # Deliberate raw runtime escape hatch; the Nim adapter owns codecs.
        if st.len != 3 or st[1].kind != nnkIdent:
          error("bindPostulateValue expects (postulateName, nimProcedure)", st)
      elif head == "bindPostulateMutable":
        # Explicit mutable-local adapter; host mutation is trusted and its
        # resulting value must be returned through the postulate result.
        if st.len < 4 or st[1].kind != nnkIdent:
          error("bindPostulateMutable expects (postulateName, nimProcedure, EponymArgument[, ...], EponymResult)", st)
        for i in 3 ..< st.len:
          if st[i].kind != nnkIdent:
            error("bindPostulateMutable Eponym types must be identifiers", st[i])
      elif head == "bindPostulatePair":
        # Typed adapter for A1 -> ... -> An -> Sig(B, C).
        if st.len notin {6, 7, 8} or st[1].kind != nnkIdent:
          error("bindPostulatePair expects (name, nimProc, Argument[, Argument...], First, Second)", st)
        for i in 3 ..< st.len:
          if st[i].kind != nnkIdent:
            error("bindPostulatePair Eponym types must be identifiers", st[i])
      elif head == "bindPostulatePairTrusted":
        # Same codec as bindPostulatePair, with a trusted dependent index.
        if st.len notin {6, 7, 8} or st[1].kind != nnkIdent:
          error("bindPostulatePairTrusted expects (name, nimProc, Argument[, Argument...], First, Second)", st)
        for i in 3 ..< st.len:
          if st[i].kind != nnkIdent:
            error("bindPostulatePairTrusted Eponym types must be identifiers", st[i])
      elif head == "runtimeType":
        # Explicit opaque Nim/Eponym representation mapping, consumed by the
        # wrapper generator and never interpreted as an Eponym declaration.
        if st.len != 3 or st[1].kind != nnkIdent:
          error("runtimeType expects (EponymType, NimType)", st)
      elif head == "runtimeTypeWitness":
        # Closed type/carrier correspondence used when a generic Univ
        # parameter is instantiated with a structural Nim type.
        if st.len != 3:
          error("runtimeTypeWitness expects (EponymType, NimType)", st)
      elif head == "runtimeCodec":
        # Typed host codec for any named Eponym type or family.
        if st.len != 5 or st[1].kind != nnkIdent or
            st[3].kind notin {nnkIdent, nnkSym} or
            st[4].kind notin {nnkIdent, nnkSym}:
          error("runtimeCodec expects (EponymType, NimType, encoder, decoder)",
            st)
      elif head == "runtimeVector":
        # Structural runtime codec for a Vec family with canonical nil/cons
        # constructor names.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeVector expects (VecFamily)", st)
      elif head == "runtimeList":
        # Structural runtime codec for a List family with canonical nil/cons.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeList expects (ListFamily)", st)
      elif head == "runtimeOption":
        # Structural runtime codec for a unary Option family.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeOption expects (OptionFamily)", st)
      elif head == "runtimeVariant":
        # Raw structural codec for payload-bearing data families.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeVariant expects (DataFamily)", st)
      elif head == "runtimeIndexedNat":
        # Direct host representation for the supported Nat-indexed family.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeIndexedNat expects (IndexedFamily)", st)
      elif head == "runtimeIndexedNatRecursive":
        # Opt-in typed representation for a same-index recursive family.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeIndexedNatRecursive expects (IndexedFamily)", st)
      elif head == "runtimeIndexedFamily":
        # Declaration-derived typed representation for indexed constructors.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeIndexedFamily expects (IndexedFamily)", st)
      elif head == "runtimeIndexedFamilyGroup":
        # Shared typed representation and codecs for a checked mutual group.
        if st.len < 3 or st[1 .. ^1].anyIt(it.kind != nnkIdent):
          error("runtimeIndexedFamilyGroup expects at least two family names",
            st)
      elif head == "runtimeCExpr" or head == "runtimeCExprLogSum":
        # Direct recursive CExpr wrapper over a typed indexed VExpr child.
        if st.len != 3 or st[1].kind != nnkIdent or st[2].kind != nnkIdent:
          error("runtimeCExpr expects (CExpr, IndexedVExpr)", st)
      elif head == "runtimeDerive":
        # Representation mapping derived from the checked type structure
        # (issue #402); consumed by the wrapper generator, never
        # interpreted as an Eponym declaration. The two-arg form declares
        # the host type for an opaque family whose host type derivation
        # cannot invent (slice 4).
        if st.len notin {2, 3} or st[1].kind != nnkIdent or
            (st.len == 3 and st[2].kind != nnkIdent):
          error("runtimeDerive expects (EponymType) or " &
            "(EponymType, HostType)", st)
      elif head == "runtimeValue":
        # Request a raw Eponym Value wrapper for a checked definition,
        # typically for a host interpreter of reified data.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeValue expects (checkedDefinition)", st)
      elif head == "runtimePairTrusted":
        # Explicitly trust the host correspondence for dependent Sigma indices
        # in one generated definition's typed runtime interface.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimePairTrusted expects (checkedDefinition)", st)
      elif head == "runtimeRecordTrusted":
        # Explicitly trust host values to satisfy dependent record indices;
        # codecs still enforce any structural constraints they represent.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("runtimeRecordTrusted expects (RecordType)", st)
      elif head == "compileTimeOnly":
        # Explicitly type-check a definition that has no runtime API. The
        # marker is consumed by eponymBlock; runtime callers are rejected.
        if st.len != 2 or st[1].kind != nnkIdent:
          error("compileTimeOnly expects (checkedDefinition)", st)
      elif head == "requireCompiled":
        # Opt in to compile-time failure if any checked definition falls back
        # to interpretation or calls a definition outside this block's
        # compiled fragment. The marker is consumed by eponymBlock.
        if st.len != 1:
          error("requireCompiled expects no arguments", st)
      else:
        error("eponymBlock: unsupported call: " & head, st)
    else:
      error("eponymBlock: unsupported statement: " & $st.kind, st)
    if captureSourceMap:
      let emittedLines = result[statementStart ..< result.len].count('\n')
      let sourceLoc = diagnosticSourceLoc(st)
      for _ in 0 ..< emittedLines:
        sourceLineMap.add(sourceLoc)

proc sourceMappedDiagnostic(message: string, loc: Loc,
    sourceLineMap: seq[DiagnosticSourceLoc]): string =
  if loc.line <= 0 or loc.line > sourceLineMap.len:
    return message
  let sourceLoc = sourceLineMap[loc.line - 1]
  if sourceLoc.filename.len == 0 or sourceLoc.line <= 0:
    return message
  let details = message.split(": ", 1)
  let explanation = if details.len > 1: details[1] else: message
  sourceLoc.filename & "(" & $sourceLoc.line & ", " &
    $sourceLoc.column & "): " & explanation

proc blockToEponym*(body: NimNode, sourceDir = ""): string =
  var ignoredSourceLineMap: seq[DiagnosticSourceLoc]
  blockToEponymInternal(body, sourceDir, ignoredSourceLineMap, false)

type HostPostulateBinding = object
  postulateName: string
  implementation: NimNode
  eponymTypes: seq[string]
  pairResultType: NimNode
  pairResultArgNames: seq[string]
  pairResult: bool
  pairArgCount: int
  trustedPairIndex: bool
  rawValue: bool
  mutableArgs: bool

proc isSyntheticGenericRuntimeType(mapping: HostRuntimeType): bool =
  not mapping.isRuntimeTypeWitness and not mapping.isRuntimeVector and
    not mapping.isRuntimeList and not mapping.isRuntimeOption and
    not mapping.isRuntimeVariant and not mapping.isRuntimeCodec and
    not mapping.isRuntimeIndexedNat and
    mapping.nimType.kind in {nnkIdent, nnkSym} and
    $mapping.nimType == mapping.eponymName

proc mentionsName(node: NimNode, name: string): bool
proc runtimeSigmaComponents(n: NimNode, allowDependent = false):
    tuple[first, second: NimNode, binder: string]
  ## Forward: defined below; nested container layout derivation
  ## splits a Sigma payload field through it (#581).
proc runtimeTermTypeAst(term: Term, ctx: seq[string],
    refNames: Table[int, string]): NimNode

type HostRecordField = object
  name: string
  eponymType: NimNode
  hostType: NimNode
    ## The field's host carrier derived from its plan node (#805
    ## Gate 1 row 3), recorded once at block expansion from the
    ## checked record plan (`recordFieldHostTypes`): Bool-as-int
    ## fields carry `int`, dependent Vec fields their seq carrier,
    ## indexed-family fields the node layout. Nil when the record
    ## has no structural plan; sites then keep the bounded
    ## surface-walk spelling.

type HostRecord = object
  name: string
  fields: seq[HostRecordField]
  hasDependentField: bool
  isVariant: bool
  constructors: seq[string]
  trustDependentFields: bool

proc runtimeNimType(n: NimNode, mappings: seq[HostRuntimeType],
                    records: seq[HostRecord],
                    allowDependentSigma = false,
                    allowArray = false): NimNode

proc runtimeFamilyParameterHostType(n: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode
  ## Forward: defined with `runtimeNimType` below; the indexed-family
  ## layout derivation substitutes concrete payload instantiations
  ## through it (#867).

proc parameterContainerHostType(n: NimNode,
    mappings: seq[HostRuntimeType],
    parameterNames: seq[string],
    allowDependent = false): NimNode
  ## Forward: defined with `runtimeSigmaComponents` below; the
  ## indexed-family layout derivation spells a parameter under
  ## container layers through it (#581).
proc dependentMemberContainerShape(n: NimNode,
    parameterNames, earlierBinders: seq[string]): bool
  ## Forward: defined with `parameterContainerHostType` below;
  ## the layout derivation gates dependent-Sigma admission
  ## on it (#581).

proc hostRecords(body: NimNode,
                 trustedDependent: HashSet[string]): seq[HostRecord] =
  for st in body:
    if st.kind != nnkCall or st.len == 0 or st[0].kind != nnkIdent:
      continue
    let isRecord = $st[0] == "record" and st.len == 3 and
      st[2].kind == nnkStmtList
    let isVariant = $st[0] == "data" and st.len == 4 and
      st[3].kind == nnkStmtList
    if (not isRecord and not isVariant) or st[1].kind != nnkIdent:
      continue
    var record = HostRecord(name: $st[1], isVariant: isVariant,
      trustDependentFields: $st[1] in trustedDependent)
    if isVariant:
      for ctor in st[3]:
        if ctor.kind != nnkProcDef or ctor[0].kind != nnkIdent or
            ctor[3].kind != nnkFormalParams or ctor[3].len != 1 or
            ctor[3][0].kind != nnkIdent or $ctor[3][0] != record.name:
          record.hasDependentField = true
          break
        record.constructors.add($ctor[0])
      if record.constructors.len == 0:
        record.hasDependentField = true
      result.add(record)
      continue
    for field in st[2]:
      if field.kind != nnkCall or field.len != 3 or
          field[0].kind != nnkIdent or $field[0] != "field" or
          field[1].kind != nnkIdent:
        continue # blockToEponym reports malformed record fields
      let fieldType = field[2]
      for previous in record.fields:
        if mentionsName(fieldType, previous.name):
          record.hasDependentField = true
      record.fields.add(HostRecordField(name: $field[1],
                                         eponymType: fieldType))
    result.add(record)

proc findHostRecord(records: seq[HostRecord], name: string): int =
  for i, record in records:
    if record.name == name: return i
  -1

proc hostRuntimeTypes*(body: NimNode, checkedGlobals: Globals,
    emitted: var seq[NimNode], sourcePath = ""): seq[HostRuntimeType] =
  ## Exported for testing (issue #402).
  var seen = initHashSet[string]()
  # Manual declarations parsed so far, keyed by type refId: the base cases
  # `deriveSpec` resolves leaves against (issue #402). A `runtimeDerive`
  # only sees the manual declarations preceding it in the block.
  var reps = initTable[int, HostRuntimeType]()
  # Issue #581: append propagated family declarations (see
  # crossBlockFamilyDescriptors) after the block's explicit
  # statements, so payload mappings declared anywhere in the block
  # are in `reps` when the descriptor re-derives. A family the block
  # maps explicitly -- structurally or opaquely -- is not propagated.
  var statements: seq[NimNode] = @[]
  var explicitNames = initHashSet[string]()
  for st in body:
    statements.add(st)
    if st.kind == nnkCall and st.len > 1 and st[0].kind == nnkIdent and
        $st[0] in ["runtimeType", "runtimeVector", "runtimeList",
                   "runtimeOption", "runtimeVariant", "runtimeIndexedNat",
                   "runtimeIndexedNatRecursive", "runtimeIndexedFamily",
                   "runtimeIndexedFamilyGroup", "runtimeCodec",
                   "runtimeDerive"]:
      if $st[0] == "runtimeIndexedFamilyGroup":
        for arg in st[1 .. ^1]:
          if arg.kind == nnkIdent:
            explicitNames.incl($arg)
      elif st[1].kind == nnkIdent:
        explicitNames.incl($st[1])
  # Only families the block actually references propagate: deriving
  # an unused family's descriptor could fail on payload mappings
  # this block never declared (e.g. a Vec payload without
  # runtimeVector), which must not break an unrelated block. The
  # registry is small, so iterate it rather than every checked
  # global, and skip the scan entirely before any declaration --
  # this runs in the macro VM, where iteration budget is finite.
  if crossBlockFamilyDescriptors.len > 0:
    var referencedNames = initHashSet[string]()
    proc collectIdents(node: NimNode) =
      if node.kind in {nnkIdent, nnkSym}:
        referencedNames.incl($node)
      for child in node:
        collectIdents(child)
    for st in body:
      collectIdents(st)
    var propagatedGroups: seq[seq[string]] = @[]
    for key, descriptor in crossBlockFamilyDescriptors.pairs:
      let members = descriptor.members
      if members in propagatedGroups:
        continue
      if not descriptor.triggers.anyIt(it in referencedNames):
        continue
      let definingSource = key.rsplit('#', maxsplit = 1)[0]
      var allPresent = true
      for member in members:
        if member in explicitNames or member notin checkedGlobals or
            checkedGlobals[member].loc.source.len == 0 or
            normalizedPath(checkedGlobals[member].loc.source) !=
              definingSource:
          allPresent = false
      if not allPresent:
        continue
      propagatedGroups.add(members)
      var decl = newCall(ident(if members.len > 1:
        "runtimeIndexedFamilyGroup" else: "runtimeIndexedFamily"))
      for member in members:
        decl.add(ident(member))
      if body.len > 0:
        decl.copyLineInfo(body[0])
      statements.add(decl)
  for statementIndex in 0 ..< statements.len:
    let st = statements[statementIndex]
    if st.kind == nnkCall and st.len > 0 and st[0].kind == nnkIdent and
      $st[0] in ["runtimeType", "runtimeTypeWitness", "runtimeVector", "runtimeList",
                   "runtimeOption", "runtimeVariant", "runtimeIndexedNat",
                   "runtimeIndexedNatRecursive", "runtimeIndexedFamily",
                   "runtimeIndexedFamilyGroup", "runtimeCExpr",
                   "runtimeCExprLogSum",
                   "runtimeCodec", "runtimeDerive"]:
      let head = $st[0]
      let isVector = head == "runtimeVector"
      let isList = head == "runtimeList"
      let isOption = head == "runtimeOption"
      let isVariant = head == "runtimeVariant"
      let isIndexedNat = head == "runtimeIndexedNat"
      let isIndexedNatRecursive = head == "runtimeIndexedNatRecursive"
      let isIndexedFamilyGroup = head == "runtimeIndexedFamilyGroup"
      let isIndexedFamily = head == "runtimeIndexedFamily" or
        isIndexedFamilyGroup
      let isCExpr = head == "runtimeCExpr" or
        head == "runtimeCExprLogSum"
      let isCExprLogSumAlias = head == "runtimeCExprLogSum"
      let isCodec = head == "runtimeCodec"
      let isTypeWitness = head == "runtimeTypeWitness"
      let isDerive = head == "runtimeDerive"
      if isDerive:
        if st.len notin {2, 3} or st[1].kind != nnkIdent or
            (st.len == 3 and st[2].kind != nnkIdent):
          error("runtimeDerive expects (EponymType) or " &
            "(EponymType, HostType)", st)
      elif ((isVector or isList or isOption or isVariant or isIndexedNat or
          isIndexedNatRecursive or
          (isIndexedFamily and not isIndexedFamilyGroup)) and
          (st.len != 2 or st[1].kind != nnkIdent)) or
          (isIndexedFamilyGroup and (st.len < 3 or
            st[1 .. ^1].anyIt(it.kind != nnkIdent))) or
          (isCExpr and (st.len != 3 or st[1].kind != nnkIdent or
            st[2].kind != nnkIdent)) or
          (isCodec and (st.len != 5 or st[1].kind != nnkIdent or
            st[3].kind notin {nnkIdent, nnkSym} or
            st[4].kind notin {nnkIdent, nnkSym})) or
          (not isVector and not isList and not isOption and not isVariant and
            not isIndexedNat and not isIndexedNatRecursive and
            not isIndexedFamily and
            not isCExpr and not isCodec and not isTypeWitness and
            (st.len != 3 or st[1].kind != nnkIdent)):
        error(if isVector: "runtimeVector expects (VecFamily)"
          elif isList: "runtimeList expects (ListFamily)"
          elif isOption: "runtimeOption expects (OptionFamily)"
          elif isVariant: "runtimeVariant expects (DataFamily)"
          elif isIndexedNat: "runtimeIndexedNat expects (IndexedFamily)"
          elif isIndexedNatRecursive:
            "runtimeIndexedNatRecursive expects (IndexedFamily)"
          elif isIndexedFamilyGroup:
            "runtimeIndexedFamilyGroup expects at least two family names"
          elif isIndexedFamily:
            "runtimeIndexedFamily expects (IndexedFamily)"
          elif isCExpr:
            "runtimeCExpr expects (CExpr, IndexedVExpr)"
          elif isCodec: "runtimeCodec expects (EponymType, NimType, encoder, decoder)"
          elif isTypeWitness: "runtimeTypeWitness expects (EponymType, NimType)"
          else: "runtimeType expects (EponymType, NimType)", st)
      let name = if isTypeWitness: st[1].repr else: $st[1]
      var indexedFamilyNames = if isIndexedFamilyGroup:
        st[1 .. ^1].mapIt($it) else: @[name]
      for mappingName in indexedFamilyNames:
        let mappingKey = if isTypeWitness:
          mappingName & " => " & st[2].repr else: mappingName
        if mappingKey in seen:
          error("duplicate runtime type mapping for '" & mappingName & "'", st)
        seen.incl(mappingKey)
      if isTypeWitness:
        result.add(HostRuntimeType(eponymName: "", nimType: copyNimTree(st[2]),
          isRuntimeTypeWitness: true, eponymType: copyNimTree(st[1]),
          isGenericTypeWitnessable: true))
        continue
      # Issue #517: an opaque mapping for an indexed family deliberately
      # erases the family index from the host representation. Make that
      # trust boundary visible at the declaration, but keep structural
      # mappings (and non-indexed opaque types) quiet.
      if (not isVector and not isList and not isOption and not isVariant and
          not isIndexedNat and not isIndexedNatRecursive and not isIndexedFamily and
          not isCodec and not isTypeWitness and name in checkedGlobals and
          not checkedGlobals[name].ty.isNil and
          checkedGlobals[name].ty.kind == tPi and
          (not isDerive or st.len == 3)):
        let hostTypeName = $st[2]
        let mappingForm = if isDerive: "runtimeDerive" else: "runtimeType"
        warning("eponymBlock: " & mappingForm & "(" & name & ", " &
          hostTypeName & ") erases the family index: values of " & name &
          "(i) for any index i are the same Nim type " & hostTypeName &
          ". The checked distinction between indices is compile-time only " &
          "— a host value does not remember which index it was, so do not " &
          "assume a runtime value remembers its index; no runtime dispatch " &
          "on the index is possible. This mapping is Eponym's trusted " &
          "assertion that the representation is index-independent.", st)
      if isDerive:
        # Issue #402: derive the mapping from the checked type structure.
        # The two-arg form (slice 4) declares the host type for an opaque
        # family whose host type derivation cannot invent; derivation then
        # verifies the family is genuinely opaque.
        if st.len == 3:
          let hostTypeName = $st[2]
          try:
            discard deriveOpaqueSpec(checkedGlobals, reps, name, st[2])
          except DeriveError as e:
            error("runtimeDerive(" & name & ", " & hostTypeName &
              "): " & e.msg, st)
          # Structurally identical to the hand-written
          # `runtimeType(name, HostType)` this replaces (the slice-2
          # differential property): concrete identity over the declared
          # host type, including the manual form's
          # `isGenericTypeWitnessable`.
          let mapping = HostRuntimeType(eponymName: name,
            nimType: copyNimTree(st[2]), isGenericTypeWitnessable: true)
          if name in checkedGlobals:
            let entry = checkedGlobals[name]
            if not entry.tm.isNil and entry.tm.kind == tR:
              reps[entry.tm.refId] = mapping
          result.add(mapping)
          continue
        var spec: DerivedSpec
        try:
          spec = deriveSpec(checkedGlobals, reps, name)
        except DeriveError as e:
          error("runtimeDerive(" & name & "): " & e.msg, st)
        let prefix = name & "Derived"
        var mapping: HostRuntimeType
        try:
          case spec.kind
          of dkInt, dkNat, dkBool, dkOpaque, dkVector, dkVariant:
            mapping = registerDerivedMapping(spec, name)
          of dkOption, dkRecurse:
            # registerDerivedMapping raises the honest DeriveError.
            mapping = registerDerivedMapping(spec, name)
          of dkProduct:
            let vips = vectorIndexParams(spec)
            let indexed = vips.filterIt(not it.isLiteral)
            if vips.len == 0:
              let codec = genBoundaryCodec(spec, prefix)
              emitted.add(codec.encoder)
              emitted.add(codec.decoder)
            elif indexed.len == 0:
              # Static boundary: every vector length is a literal, baked
              # into the codec — no factory needed.
              var vecIdxs = initTable[string, NimNode]()
              for vip in vips:
                vecIdxs[vip.path] = newLit(vip.literal)
              let codec = genBoundaryCodecWithVecIdxs(spec, prefix, vecIdxs)
              emitted.add(codec.encoder)
              emitted.add(codec.decoder)
            else:
              let adapters = genFactoryAdapters(spec, prefix)
              emitted.add(adapters.factory)
              emitted.add(adapters.encoder)
              emitted.add(adapters.decoder)
            mapping = derivedCodecMapping(spec, name,
              ident(prefix & "Encode"), ident(prefix & "Decode"))
            var genericTypeWitnessable = false
            if name in checkedGlobals:
              let checkedType = checkedGlobals[name].ty
              genericTypeWitnessable = not checkedType.isNil and
                checkedType.kind == tType and checkedType.lvl == 0
            mapping.isGenericTypeWitnessable = genericTypeWitnessable
        except DeriveError as e:
          error("runtimeDerive(" & name & "): " & e.msg, st)
        if name in checkedGlobals:
          let entry = checkedGlobals[name]
          if not entry.tm.isNil and entry.tm.kind == tR:
            reps[entry.tm.refId] = mapping
        result.add(mapping)
        continue
      var genericTypeWitnessable = not isCodec
      if isCodec and name in checkedGlobals:
        let checkedType = checkedGlobals[name].ty
        genericTypeWitnessable = not checkedType.isNil and
          checkedType.kind == tType and checkedType.lvl == 0
      var indexedNatFamilyKey = ""
      var indexedFamilyConstructorRefIds: seq[int] = @[]
      var indexedFamilyConstructorNames: seq[string] = @[]
      var indexedFamilyArgumentCounts: seq[int] = @[]
      var indexedFamilyErasedArgumentPositions: seq[seq[int]] = @[]
      var indexedFamilyNatArgumentPositions: seq[seq[int]] = @[]
      var indexedFamilyNatArgumentBinderNames: seq[seq[string]] = @[]
      var indexedFamilyIndexArgumentPositions: seq[int] = @[]
      var indexedFamilyResultIndices: seq[RuntimeNatIndexExpr] = @[]
      var indexedFamilyIndexBinderNames: seq[string] = @[]
      var indexedFamilyFixedIndices: seq[int] = @[]
      var indexedFamilyPayloadArgumentPositions: seq[seq[int]] = @[]
      var indexedFamilyPayloadTypes: seq[seq[NimNode]] = @[]
      var indexedFamilyPayloadEponymTypes: seq[seq[NimNode]] = @[]
      var indexedFamilyRecursiveArgumentPositions: seq[seq[int]] = @[]
      var indexedFamilyRecursiveArgumentIndices: seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyConstructorFamilyTags: seq[int] = @[]
      var indexedFamilyRecursiveArgumentFamilies: seq[seq[int]] = @[]
      var indexedFamilyFamilyTag = 0
      var indexedFamilyVectorPayloadArguments: seq[seq[int]] = @[]
      var indexedFamilyVectorPayloadIndices: seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyMatrixPayloadArguments: seq[seq[int]] = @[]
      var indexedFamilyMatrixPayloadIndices: seq[seq[seq[RuntimeNatIndexExpr]]] = @[]
      var indexedFamilyExternalPayloadFieldIndices: seq[seq[int]] = @[]
      var indexedFamilyExternalPayloadFamilies: seq[seq[string]] = @[]
      var indexedFamilyExternalPayloadIndices:
        seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyHoPayloadFieldIndices: seq[seq[int]] = @[]
      var indexedFamilyHoPayloadFamilies: seq[seq[int]] = @[]
      var indexedFamilyHoPayloadTargetNames: seq[string] = @[]
      var indexedFamilyHoPayloadIndices:
        seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyHoPayloadTeleIsBool: seq[seq[seq[bool]]] = @[]
      var indexedFamilyHoPayloadTeleDomains:
        seq[seq[seq[TeleDomainDesc]]] = @[]
      var indexedFamilyHoPayloadTeleCarriers:
        seq[seq[seq[NimNode]]] = @[]
      var indexedFamilyContainerPayloadFieldIndices:
        seq[seq[int]] = @[]
      var indexedFamilyContainerPayloadKinds: seq[seq[int]] = @[]
      var indexedFamilyContainerPayloadHoTeleIsBool:
        seq[seq[seq[bool]]] = @[]
      var indexedFamilyContainerPayloadHoTeleDomains:
        seq[seq[seq[TeleDomainDesc]]] = @[]
      var indexedFamilyContainerPayloadHoTeleCarriers:
        seq[seq[seq[NimNode]]] = @[]
      var indexedFamilyContainerPayloadFamilies: seq[seq[int]] = @[]
      var indexedFamilyContainerPayloadIndices:
        seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyContainerPayloadVecLengths:
        seq[seq[RuntimeNatIndexExpr]] = @[]
      var indexedFamilyContainerPayloadSigmaOtherKinds:
        seq[seq[int]] = @[]
      var indexedFamilyContainerPayloadChains:
        seq[seq[seq[int]]] = @[]
      var indexedFamilyContainerPayloadChainVecLengths:
        seq[seq[seq[RuntimeNatIndexExpr]]] = @[]
      var indexedFamilyContainerPayloadChainSigmaOtherKinds:
        seq[seq[seq[int]]] = @[]
      var indexedFamilyContainerPayloadWrapperNames:
        seq[string] = @[]
      var indexedFamilyContainerPayloadWrapperLayers:
        seq[WrapperLayerEntry] = @[]
      var indexedFamilyMaxChildren = 0
      var indexedFamilyHasIndex = false
      var indexedFamilyIndexIsBool = false
      var indexedFamilyMemberIndexIsBool: seq[bool] = @[]
      var indexedFamilyMemberHasIndex: seq[bool] = @[]
      var indexedFamilyParameterCount = 0
      var indexedFamilyParameterNames: seq[string] = @[]
      var indexedFamilyBoolArgumentPositions: seq[seq[int]] = @[]
      var indexedFamilyLayout: NimNode
      var indexedNatCtorName = ""
      var indexedNatFixedCtorName = ""
      var indexedNatCtorNames: seq[string] = @[]
      var indexedNatHasVecPayload = false
      var indexedNatHasVectorDataPayload = false
      var recursiveVarName = ""
      var recursiveDataName = ""
      var recursiveMinusName = ""
      var recursiveMatVecName = ""
      var recursiveHasMatVec = false
      var cexprConstructorNames: seq[string] = @[]
      var cexprLogSumConstructorName = ""
      var cexprAddConstructorName = ""
      var cexprConstantConstructorName = ""
      var cexprScaleConstructorName = ""
      var cexprFamilyName = ""
      var cexprFamilyKey = ""
      if isCExpr:
        cexprFamilyName = $st[2]
        if name notin checkedGlobals or cexprFamilyName notin checkedGlobals:
          error("runtimeCExpr requires declared CExpr and VExpr", st)
        if checkedGlobals[cexprFamilyName].tm.refId notin reps or
            not reps[checkedGlobals[cexprFamilyName].tm.refId].isRuntimeIndexedNatRecursive:
          error("runtimeCExpr requires runtimeIndexedNatRecursive(" &
            cexprFamilyName & ") first", st)
        let childMapping = reps[checkedGlobals[cexprFamilyName].tm.refId]
        cexprFamilyKey = childMapping.runtimeFamilyKey
        try:
          let shape = runtimeCExprShape(checkedGlobals, name,
            cexprFamilyName)
          cexprConstructorNames = shape.constructorNames
          cexprLogSumConstructorName = shape.logSumConstructorName
          cexprAddConstructorName = shape.addConstructorName
          cexprConstantConstructorName = shape.constantConstructorName
          cexprScaleConstructorName = shape.scaleConstructorName
          if isCExprLogSumAlias and
              (cexprAddConstructorName.len > 0 or
                cexprConstantConstructorName.len > 0 or
                cexprScaleConstructorName.len > 0):
            error("runtimeCExprLogSum supports one constructor; " &
              "use runtimeCExpr for recursive CExpr families", st)
        except ValueError as e:
          error("runtimeCExpr(" & name & "): " & e.msg, st)
      elif isIndexedNatRecursive:
        if name notin checkedGlobals:
          error("runtimeIndexedNatRecursive family '" & name &
            "' is not declared", st)
        try:
          let shape = runtimeIndexedNatRecursiveShape(checkedGlobals, name)
          indexedNatCtorNames = shape.constructorNames
          recursiveVarName = shape.varConstructorName
          recursiveDataName = shape.dataConstructorName
          recursiveMinusName = shape.minusConstructorName
          recursiveMatVecName = shape.matVecConstructorName
          recursiveHasMatVec = recursiveMatVecName.len > 0
          indexedNatHasVectorDataPayload = not shape.dataHasVecPayload
          if shape.dataHasVecPayload:
            if "Vec" notin checkedGlobals or "Float" notin checkedGlobals or
                checkedGlobals["Vec"].tm.refId notin reps or
                not reps[checkedGlobals["Vec"].tm.refId].isRuntimeVector or
                checkedGlobals["Float"].tm.refId notin reps or
                reps[checkedGlobals["Float"].tm.refId].isRuntimeCodec:
              error("runtimeIndexedNatRecursive Vec payload requires " &
                "runtimeVector(Vec) and runtimeType(Float, float64) first", st)
            let mappedFloatType = copyNimTree(
              reps[checkedGlobals["Float"].tm.refId].nimType)
            emitted.add(quote do:
              when not (`mappedFloatType` is float64):
                {.error: "runtimeIndexedNatRecursive Vec payload requires " &
                  "Float mapped to float64".})
          else:
            if "VectorData" notin checkedGlobals or
                checkedGlobals["VectorData"].tm.refId notin reps or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeCodec or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeVector or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeList or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeOption or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeVariant or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeIndexedNat:
              error("runtimeIndexedNatRecursive requires " &
                "runtimeType(VectorData, FVec) or a Vec payload first", st)
            let mappedFVecType = copyNimTree(
              reps[checkedGlobals["VectorData"].tm.refId].nimType)
            emitted.add(quote do:
              when not (`mappedFVecType` is seq[float64]):
                {.error: "runtimeIndexedNatRecursive requires a " &
                  "seq[float64]-compatible FVec mapping".})
          if recursiveHasMatVec:
            if "Mat" notin checkedGlobals or
                checkedGlobals["Mat"].tm.refId notin reps or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeCodec or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeVector or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeList or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeOption or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeVariant or
                reps[checkedGlobals["Mat"].tm.refId].isRuntimeIndexedNat:
              error("runtimeIndexedNatRecursive Mat-vector constructor " &
                "requires runtimeType(Mat, FMat) first", st)
            let mappedMatType = copyNimTree(
              reps[checkedGlobals["Mat"].tm.refId].nimType)
            emitted.add(quote do:
              when not (`mappedMatType` is seq[seq[float64]]):
                {.error: "runtimeIndexedNatRecursive Mat-vector constructor " &
                  "requires FMat compatible with seq[seq[float64]]".})
        except ValueError as e:
          error("runtimeIndexedNatRecursive(" & name & "): " & e.msg, st)
        let definingSource = if checkedGlobals[name].loc.source.len > 0:
          checkedGlobals[name].loc.source else: sourcePath
        indexedNatFamilyKey = normalizedPath(definingSource) & "#" & name
      elif isIndexedNat:
        if name notin checkedGlobals:
          error("runtimeIndexedNat family '" & name & "' is not declared", st)
        try:
          let indexedShape = runtimeIndexedNatShape(checkedGlobals, name)
          indexedNatCtorName = indexedShape.dynamicConstructorName
          indexedNatFixedCtorName = indexedShape.fixedConstructorName
          indexedNatCtorNames = indexedShape.constructorNames
          indexedNatHasVecPayload = indexedShape.dynamicHasVecPayload or
            indexedShape.dynamicHasVectorDataPayload
          indexedNatHasVectorDataPayload =
            indexedShape.dynamicHasVectorDataPayload
          if indexedShape.dynamicHasVecPayload:
            if "Vec" notin checkedGlobals or "Float" notin checkedGlobals or
                checkedGlobals["Vec"].tm.refId notin reps or
                not reps[checkedGlobals["Vec"].tm.refId].isRuntimeVector or
                checkedGlobals["Float"].tm.refId notin reps or
                reps[checkedGlobals["Float"].tm.refId].isRuntimeCodec or
                $reps[checkedGlobals["Float"].tm.refId].nimType != "float64":
              error("runtimeIndexedNat Vec payload requires " &
                "runtimeVector(Vec) and runtimeType(Float, float64)", st)
          if indexedShape.dynamicHasVectorDataPayload:
            if "VectorData" notin checkedGlobals or
                checkedGlobals["VectorData"].tm.refId notin reps or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeCodec or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeVector or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeList or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeOption or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeVariant or
                reps[checkedGlobals["VectorData"].tm.refId].isRuntimeIndexedNat:
              error("runtimeIndexedNat VectorData payload requires " &
                "runtimeType(VectorData, FVec) before runtimeIndexedNat", st)
            let mappedFVecType = copyNimTree(
              reps[checkedGlobals["VectorData"].tm.refId].nimType)
            emitted.add(quote do:
              when not (`mappedFVecType` is seq[float64]):
                {.error: "runtimeIndexedNat VectorData payload requires a " &
                  "seq[float64]-compatible FVec mapping".})
        except ValueError as e:
          error("runtimeIndexedNat(" & name & "): " & e.msg, st)
        let definingSource = if checkedGlobals[name].loc.source.len > 0:
          checkedGlobals[name].loc.source else: sourcePath
        indexedNatFamilyKey = normalizedPath(definingSource) & "#" & name
      elif isIndexedFamily:
        for familyName in indexedFamilyNames:
          if familyName notin checkedGlobals:
            error("runtimeIndexedFamily family '" & familyName &
              "' is not declared", st)
        var constructorProducts: seq[NimNode] = @[]
        var shapeConstructors: seq[RuntimeIndexedFamilyConstructorShape] = @[]
        try:
          if isIndexedFamilyGroup:
            let shape = runtimeIndexedFamilyGroupShape(checkedGlobals,
              indexedFamilyNames)
            shapeConstructors = shape.constructors
            indexedFamilyParameterCount = shape.parameterCount
            indexedFamilyParameterNames = shape.parameterNames
            indexedFamilyMaxChildren = shape.maxChildren
            indexedFamilyFamilyTag = shape.members.find(name)
            indexedFamilyNames = shape.members
            indexedFamilyMemberIndexIsBool = shape.memberIndexIsBool
            indexedFamilyMemberHasIndex = shape.memberHasIndex
            if indexedFamilyFamilyTag >= 0:
              indexedFamilyIndexIsBool =
                shape.memberIndexIsBool[indexedFamilyFamilyTag]
              indexedFamilyHasIndex =
                shape.memberHasIndex[indexedFamilyFamilyTag]
          else:
            let shape = runtimeIndexedFamilyShape(checkedGlobals, name)
            shapeConstructors = shape.constructors
            indexedFamilyHasIndex = shape.hasIndex
            indexedFamilyIndexIsBool = shape.indexIsBool
            indexedFamilyParameterCount = shape.parameterCount
            indexedFamilyParameterNames = shape.parameterNames
            indexedFamilyMaxChildren = shape.maxChildren
          var refNames = initTable[int, string]()
          for globalName, entry in checkedGlobals.pairs:
            if not entry.tm.isNil and entry.tm.kind == tR:
              refNames[entry.tm.refId] = globalName
          let teleNativeBool = "Bool" in checkedGlobals and
            not checkedGlobals["Bool"].tm.isNil and
            checkedGlobals["Bool"].tm.refId in reps and
            reps[checkedGlobals["Bool"].tm.refId].nimType.kind ==
              nnkIdent and
            $reps[checkedGlobals["Bool"].tm.refId].nimType ==
              "bool"
          let mappingsSoFar = result
          proc teleCarriersOf(domains: seq[TeleDomainDesc],
              ctorName: string): seq[NimNode] =
            # Scalar-only telescopes keep no carriers; read sites
            # fall back to the Nat/Bool carrier (#581 VM budget).
            if domains.allIt(teleDomainIsScalar(it)): return @[]
            for desc in domains:
              let carrier = teleDomainCarrier(desc,
                teleNativeBool,
                proc(appName: string,
                    children: seq[NimNode]): NimNode =
                  for candidate in mappingsSoFar:
                    if candidate.eponymName == appName:
                      var node = copyNimTree(candidate.nimType)
                      if children.len > 0:
                        node = substIndexedFamilyParameters(node,
                          children)
                      return node
                  if appName in checkedGlobals and
                      not checkedGlobals[appName].tm.isNil and
                      checkedGlobals[appName].tm.refId in reps:
                    var node = copyNimTree(
                      reps[checkedGlobals[appName].tm.refId]
                        .nimType)
                    if children.len > 0:
                      node = substIndexedFamilyParameters(node,
                        children)
                    return node
                  nil)
              if carrier.isNil:
                error("runtimeIndexedFamily constructor `" &
                  ctorName & "` higher-order payload telescope " &
                  "domain `" & desc.tree & "` has no mapped " &
                  "host representation; declare its record/type " &
                  "mapping before this family", st)
              result.add(carrier)
          for ctor in shapeConstructors:
            indexedFamilyConstructorRefIds.add(ctor.refId)
            indexedFamilyConstructorNames.add(ctor.name)
            indexedFamilyConstructorFamilyTags.add(ctor.familyTag)
            indexedFamilyArgumentCounts.add(ctor.argumentCount)
            indexedFamilyErasedArgumentPositions.add(
              ctor.erasedArgumentPositions)
            indexedFamilyNatArgumentPositions.add(ctor.natArgumentPositions)
            indexedFamilyBoolArgumentPositions.add(
              ctor.boolArgumentPositions)
            indexedFamilyNatArgumentBinderNames.add(
              ctor.natArgumentBinderNames)
            indexedFamilyIndexArgumentPositions.add(
              ctor.indexArgumentPosition)
            indexedFamilyResultIndices.add(ctor.resultIndex)
            let indexBinderName = if ctor.indexArgumentPosition >= 0 and
                ctor.indexArgumentPosition <
                  ctor.natArgumentBinderNames.len:
              ctor.natArgumentBinderNames[ctor.indexArgumentPosition]
            else:
              ""
            indexedFamilyIndexBinderNames.add(indexBinderName)
            indexedFamilyFixedIndices.add(ctor.fixedIndex)
            indexedFamilyPayloadArgumentPositions.add(
              ctor.payloadArgumentPositions)
            indexedFamilyRecursiveArgumentPositions.add(
              ctor.recursiveArgumentPositions)
            indexedFamilyRecursiveArgumentIndices.add(
              ctor.recursiveArgumentIndices)
            indexedFamilyRecursiveArgumentFamilies.add(
              ctor.recursiveArgumentFamilies)
            indexedFamilyVectorPayloadArguments.add(
              ctor.vectorPayloadArguments)
            indexedFamilyVectorPayloadIndices.add(
              ctor.vectorPayloadIndices)
            indexedFamilyMatrixPayloadArguments.add(
              ctor.matrixPayloadArguments)
            indexedFamilyMatrixPayloadIndices.add(ctor.matrixPayloadIndices)
            var externalFieldIndices: seq[int] = @[]
            for externalPosition in ctor.externalIndexedFamilyArguments:
              externalFieldIndices.add(
                ctor.payloadArgumentPositions.find(externalPosition))
            indexedFamilyExternalPayloadFieldIndices.add(
              externalFieldIndices)
            indexedFamilyExternalPayloadFamilies.add(
              ctor.externalIndexedFamilyNames)
            indexedFamilyExternalPayloadIndices.add(
              ctor.externalIndexedFamilyIndexExprs)
            var hoFieldIndices: seq[int] = @[]
            var hoFamilyTags: seq[int] = @[]
            for hoIx, hoPosition in ctor.hoPayloadArguments:
              hoFieldIndices.add(
                ctor.payloadArgumentPositions.find(hoPosition))
              let hoTarget = ctor.hoPayloadFamilies[hoIx]
              if isIndexedFamilyGroup:
                # Group derivation already rejected a
                # parameter/scalar/external target by name.
                hoFamilyTags.add(indexedFamilyNames.find(hoTarget))
              elif hoTarget == name:
                hoFamilyTags.add(0)
              elif hoTarget in indexedFamilyParameterNames:
                # Parameter codomain (`Nat -> A`, #581): the
                # stored closure produces the member
                # instantiation's carrier; read sites validate
                # the produced value where the instantiation is
                # a family node (the wrapper chain walk).
                hoFamilyTags.add(hoPayloadTargetParameter)
                indexedFamilyHoPayloadTargetNames.add(
                  $(indexedFamilyConstructorNames.len - 1) & "," &
                  $hoIx & "," & hoTarget)
              elif hoTarget in ["Nat", "Bool"]:
                # Scalar codomain (`Nat -> Nat`): the scalar
                # mapping must be the plain-int / native-bool
                # carrier the layout spells.
                var scalarMapped = false
                for candidate in result:
                  if candidate.eponymName == hoTarget and
                      candidate.nimType.kind == nnkIdent and
                      $candidate.nimType ==
                        (if hoTarget == "Nat": "int"
                         else: "bool"):
                    scalarMapped = true
                if not scalarMapped:
                  # A Bool result admits only on the native
                  # bool carrier: the typed closure signature
                  # spells `proc(tele): bool`, so a Bool-as-int
                  # layout would not match it.
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` higher-order payload target `" &
                    hoTarget & "` needs runtimeType(" & hoTarget &
                    ", " & (if hoTarget == "Nat": "int"
                      else: "bool") & ") declared before this " &
                    "family", st)
                hoFamilyTags.add(hoPayloadTargetScalar)
                indexedFamilyHoPayloadTargetNames.add(
                  $(indexedFamilyConstructorNames.len - 1) & "," &
                  $hoIx & "," & hoTarget)
              else:
                # External family codomain (`Nat -> Fam
                # (suc zero)`, #581): the target must already
                # be declared standalone and unparameterized,
                # like a container-of-other-family leaf, and
                # the telescope scalar-only (a group member
                # target keeps compound telescopes; this is
                # the standalone declaration site).
                if hoIx < ctor.hoPayloadParameterArgs.len and
                    ctor.hoPayloadParameterArgs[hoIx].len > 0:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` parameterized higher-order " &
                    "payload target `" & hoTarget & "` does not " &
                    "admit yet", st)
                for desc in ctor.hoPayloadTeleDomains[hoIx]:
                  if desc.tree notin ["nat", "bool", "unit"]:
                    error("runtimeIndexedFamily constructor `" &
                      ctor.name & "` higher-order payload " &
                      "telescope domain `" & desc.tree & "` does " &
                      "not admit for an external-family target; " &
                      "non-recursive higher-order payload " &
                      "telescopes must be Nat, Bool, or unit " &
                      "domains mentioning no family parameter", st)
                var targetMapping: HostRuntimeType
                var targetFound = false
                var targetIsGroup = false
                for candidate in result:
                  if candidate.eponymName == hoTarget and
                      candidate.isRuntimeIndexedFamily:
                    if candidate.isRuntimeIndexedFamilyGroup:
                      targetIsGroup = true
                    else:
                      targetMapping = candidate
                      targetFound = true
                    break
                if targetIsGroup and not targetFound:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` higher-order payload target `" &
                    hoTarget & "` is a mutual-group member; " &
                    "external higher-order payloads need a " &
                    "standalone target", st)
                if not targetFound:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` higher-order payload target `" &
                    hoTarget & "` is not declared; declare " &
                    "runtimeIndexedFamily(" & hoTarget & ") " &
                    "before this family", st)
                if targetMapping
                      .runtimeIndexedFamilyParameterCount > 0:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` parameterized higher-order " &
                    "payload target `" & hoTarget & "` does not " &
                    "admit yet", st)
                hoFamilyTags.add(hoPayloadTargetExternal)
                indexedFamilyHoPayloadTargetNames.add(
                  $(indexedFamilyConstructorNames.len - 1) & "," &
                  $hoIx & "," & hoTarget)
            indexedFamilyHoPayloadFieldIndices.add(hoFieldIndices)
            indexedFamilyHoPayloadFamilies.add(hoFamilyTags)
            indexedFamilyHoPayloadIndices.add(ctor.hoPayloadIndices)
            indexedFamilyHoPayloadTeleIsBool.add(
              ctor.hoPayloadTeleIsBool)
            indexedFamilyHoPayloadTeleDomains.add(
              ctor.hoPayloadTeleDomains)
            var hoTeleCarriers: seq[seq[NimNode]] = @[]
            for domains in ctor.hoPayloadTeleDomains:
              hoTeleCarriers.add(teleCarriersOf(domains,
                ctor.name))
            indexedFamilyHoPayloadTeleCarriers.add(hoTeleCarriers)
            var containerFieldIndices: seq[int] = @[]
            var containerFamilyTags: seq[int] = @[]
            for containerIx, containerPosition in
                ctor.containerPayloadArguments:
              containerFieldIndices.add(
                ctor.payloadArgumentPositions.find(containerPosition))
              let containerTarget =
                ctor.containerPayloadFamilies[containerIx]
              if isIndexedFamilyGroup:
                let memberTag =
                  indexedFamilyNames.find(containerTarget)
                if memberTag < 0:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested container payload " &
                    "target `" & containerTarget & "` is not a " &
                    "group member; container-of-other-family " &
                    "payloads do not admit in a mutual group", st)
                containerFamilyTags.add(memberTag)
              elif containerTarget == name:
                containerFamilyTags.add(0)
              else:
                # Container-of-other-family payload (#581): the
                # leaf is a different declared family, validated
                # through its own boundary walk at the
                # descriptor element index, with no induction
                # hypothesis. The target must already be
                # declared standalone and unparameterized; a
                # higher-order leaf or a wrapper layer above
                # the external leaf does not admit yet.
                if containerIx <
                    ctor.containerPayloadHoTeleIsBool.len and
                    ctor.containerPayloadHoTeleIsBool[
                      containerIx].len > 0:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` container higher-order leaf " &
                    "returning other family `" & containerTarget &
                    "` does not admit yet", st)
                if containerIx < ctor.containerPayloadChains.len and
                    containerPayloadWrapper in
                      ctor.containerPayloadChains[containerIx]:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested-inductive wrapper " &
                    "layer over other family `" &
                    containerTarget & "` does not admit yet", st)
                var targetMapping: HostRuntimeType
                var targetFound = false
                var targetIsGroup = false
                for candidate in result:
                  if candidate.eponymName == containerTarget and
                      candidate.isRuntimeIndexedFamily:
                    if candidate.isRuntimeIndexedFamilyGroup:
                      targetIsGroup = true
                    else:
                      targetMapping = candidate
                      targetFound = true
                    break
                if targetIsGroup and not targetFound:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested container payload " &
                    "target `" & containerTarget & "` is a " &
                    "mutual-group member; container-of-other-" &
                    "family payloads need a standalone target", st)
                if not targetFound:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested container payload " &
                    "target `" & containerTarget & "` is not " &
                    "declared; declare runtimeIndexedFamily(" &
                    containerTarget & ") before this family", st)
                if targetMapping
                      .runtimeIndexedFamilyParameterCount > 0 or
                    (containerIx <
                      ctor.containerPayloadParameterArgs.len and
                      ctor.containerPayloadParameterArgs[
                        containerIx].len > 0):
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested container payload " &
                    "target `" & containerTarget & "` is " &
                    "parameterized; parameterized container-of-" &
                    "other-family targets do not admit yet", st)
                containerFamilyTags.add(-1)
                indexedFamilyContainerPayloadWrapperNames.add(
                  $(indexedFamilyConstructorNames.len - 1) & "," &
                  $containerIx & ",-1," & containerTarget)
            indexedFamilyContainerPayloadFieldIndices.add(
              containerFieldIndices)
            indexedFamilyContainerPayloadKinds.add(
              ctor.containerPayloadKinds)
            indexedFamilyContainerPayloadHoTeleIsBool.add(
              ctor.containerPayloadHoTeleIsBool)
            indexedFamilyContainerPayloadHoTeleDomains.add(
              ctor.containerPayloadHoTeleDomains)
            var containerTeleCarriers: seq[seq[NimNode]] = @[]
            for domains in ctor.containerPayloadHoTeleDomains:
              containerTeleCarriers.add(teleCarriersOf(domains,
                ctor.name))
            indexedFamilyContainerPayloadHoTeleCarriers.add(
              containerTeleCarriers)
            indexedFamilyContainerPayloadFamilies.add(
              containerFamilyTags)
            indexedFamilyContainerPayloadIndices.add(
              ctor.containerPayloadIndices)
            indexedFamilyContainerPayloadVecLengths.add(
              ctor.containerPayloadVecLengths)
            indexedFamilyContainerPayloadSigmaOtherKinds.add(
              ctor.containerPayloadSigmaOtherKinds)
            indexedFamilyContainerPayloadChains.add(
              ctor.containerPayloadChains)
            indexedFamilyContainerPayloadChainVecLengths.add(
              ctor.containerPayloadChainVecLengths)
            indexedFamilyContainerPayloadChainSigmaOtherKinds.add(
              ctor.containerPayloadChainSigmaOtherKinds)
            for containerIx, wrapperNames in
                ctor.containerPayloadWrapperNames:
              for layer, wrapperName in wrapperNames:
                if wrapperName.len > 0:
                  indexedFamilyContainerPayloadWrapperNames.add(
                    $(indexedFamilyConstructorNames.len - 1) & "," &
                    $containerIx & "," & $layer & "," &
                    wrapperName)
                  let layerMember = if containerIx <
                      ctor.containerPayloadWrapperMembers.len and
                      layer < ctor.containerPayloadWrapperMembers[
                        containerIx].len:
                    ctor.containerPayloadWrapperMembers[
                      containerIx][layer]
                  else: 0
                  var layerArgs: seq[NimNode] = @[]
                  if containerIx <
                      ctor.containerPayloadWrapperArgs.len and
                      layer < ctor.containerPayloadWrapperArgs[
                        containerIx].len:
                    for argIndex, argTerm in
                        ctor.containerPayloadWrapperArgs[
                          containerIx][layer]:
                      if argIndex == layerMember:
                        # The member argument's surface type is
                        # not recorded: it may mention constructor
                        # binders, and no consumer reads it (the
                        # inner layer's checked type takes its
                        # place).
                        layerArgs.add(ident"_")
                        continue
                      let argSurface = runtimeTermTypeAst(
                        argTerm, @[], refNames)
                      if argSurface.isNil:
                        error("runtimeIndexedFamily constructor `" &
                          ctor.name & "` nested-inductive wrapper `" &
                          wrapperName & "` parameter instantiation " &
                          "has no surface type", st)
                      layerArgs.add(argSurface)
                  indexedFamilyContainerPayloadWrapperLayers.add(
                    WrapperLayerEntry(
                      ctorIndex:
                        indexedFamilyConstructorNames.len - 1,
                      containerIndex: containerIx,
                      layer: layer,
                      member: layerMember,
                      args: layerArgs))
            # Nested-inductive wrapper layers (#581): the
            # wrapper must already be declared
            # runtimeIndexedFamily. Its own payload fields --
            # scalar, container, Sigma, Vec/Mat, external
            # family -- validate in the chain walk through the
            # caller's wrapper-payload callback, and a uniform
            # recursive occurrence under container layers
            # (`Option (Wrap A B)`) validates through the chain
            # walk itself; a container-of-other-family payload
            # inside the wrapper validates through the same
            # callback at its descriptor element index. A
            # higher-order payload inside the wrapper admits
            # when its target is the member parameter
            # (`Nat -> A`, only directly over the leaf), a
            # scalar (`Nat -> Nat`), or an external family
            # (`Nat -> Fam (suc zero)`); a recursive
            # (`Nat -> Wrap A`), other-parameter, or
            # container-of-higher-order (`Option (Nat -> A)`)
            # field does not admit.
            for containerIx, wrapperNames in
                ctor.containerPayloadWrapperNames:
              for layer, wrapperName in wrapperNames:
                if wrapperName.len == 0: continue
                let wrapperMember = if containerIx <
                    ctor.containerPayloadWrapperMembers.len and
                    layer < ctor.containerPayloadWrapperMembers[
                      containerIx].len:
                  ctor.containerPayloadWrapperMembers[
                    containerIx][layer]
                else: 0
                var wrapperMapping: HostRuntimeType
                var wrapperFound = false
                for candidate in result:
                  if candidate.eponymName == wrapperName and
                      candidate.isRuntimeIndexedFamily and
                      not candidate.isRuntimeIndexedFamilyGroup:
                    wrapperMapping = candidate
                    wrapperFound = true
                    break
                if not wrapperFound:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested-inductive wrapper `" &
                    wrapperName & "` is not declared; declare " &
                    "runtimeIndexedFamily(" & wrapperName &
                    ") before this family", st)
                if wrapperMapping
                    .runtimeIndexedFamilyParameterCount < 1 or
                    wrapperMember < 0 or wrapperMember >=
                      wrapperMapping
                        .runtimeIndexedFamilyParameterCount or
                    wrapperMapping.runtimeIndexedFamilyHasIndex:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` nested-inductive wrapper `" &
                    wrapperName & "` must be an unindexed " &
                    "datatype with Univ parameters", st)
                var wrapperMappingRef = new HostRuntimeType
                wrapperMappingRef[] = wrapperMapping
                let wrapperChain = if containerIx < ctor
                      .containerPayloadChains.len:
                    ctor.containerPayloadChains[containerIx]
                  else: @[]
                let wrapperHoTele = containerIx < ctor
                      .containerPayloadHoTeleIsBool.len and
                    ctor.containerPayloadHoTeleIsBool[
                      containerIx].len > 0
                for wCtor in 0 ..< wrapperMapping
                    .runtimeIndexedFamilyConstructorNames.len:
                  if wrapperMapping
                        .runtimeIndexedFamilyContainerPayloadFieldIndices[
                          wCtor].anyIt(not
                            wrapperContainerFieldAdmitted(
                              wrapperMappingRef, wCtor, it,
                              wrapperMember)):
                    error("runtimeIndexedFamily constructor `" &
                      ctor.name & "` nested-inductive wrapper `" &
                      wrapperName & "` has a constructor with " &
                      "a container payload field that does not " &
                      "admit inside the wrapper (a " &
                      "container-of-higher-order field such as " &
                      "`Option (Nat -> A)` does not admit yet)",
                      st)
                  for hoIx, hoField in wrapperMapping
                      .runtimeIndexedFamilyHoPayloadFieldIndices[
                        wCtor]:
                    let hoTag = wrapperMapping
                      .runtimeIndexedFamilyHoPayloadFamilies[
                        wCtor][hoIx]
                    let hoTarget = hoPayloadTargetNameOf(
                      unsafeAddr wrapperMapping, wCtor, hoIx)
                    if hoTag >= 0:
                      error("runtimeIndexedFamily constructor `" &
                        ctor.name & "` nested-inductive " &
                        "wrapper `" & wrapperName & "` has a " &
                        "recursive higher-order payload field " &
                        "(`Nat -> " & wrapperName & " A`), " &
                        "which does not admit inside the " &
                        "wrapper", st)
                    if hoTag == hoPayloadTargetParameter:
                      if hoTarget != wrapperMapping
                            .runtimeIndexedFamilyParameterNames[
                              wrapperMember]:
                        error("runtimeIndexedFamily " &
                          "constructor `" & ctor.name & "` " &
                          "nested-inductive wrapper `" &
                          wrapperName & "` higher-order " &
                          "payload target `" & hoTarget & "` " &
                          "is not the member parameter; a " &
                          "parameter higher-order payload " &
                          "admits only for the member " &
                          "parameter", st)
                      if layer + 1 != wrapperChain.len or
                          wrapperHoTele:
                        error("runtimeIndexedFamily " &
                          "constructor `" & ctor.name & "` " &
                          "nested-inductive wrapper `" &
                          wrapperName & "` higher-order " &
                          "member field does not admit above " &
                          "a container or higher-order leaf " &
                          "layer", st)
            var product = newNimNode(nnkTupleTy)
            var payloadHostTypes: seq[NimNode] = @[]
            var payloadEponymTypes: seq[NimNode] = @[]
            var currentType = checkedGlobals[ctor.name].ty
            var binderContext: seq[string] = @[]
            for payloadIx, payloadPosition in
                ctor.payloadArgumentPositions:
              let fieldTerm = ctor.payloadTypes[payloadIx]
              while binderContext.len <
                  payloadPosition + indexedFamilyParameterCount:
                if currentType.isNil or currentType.kind != tPi:
                  error("runtimeIndexedFamily constructor `" & ctor.name &
                    "` has an incomplete checked telescope", st)
                let binderName = if currentType.scope.adv.len > 0 and
                    currentType.scope.adv != "_": currentType.scope.adv
                  else: "runtimeIndexedArg" & $binderContext.len
                binderContext = @[binderName] & binderContext
                currentType = currentType.scope.bdy
              let fieldEponymType = runtimeTermTypeAst(fieldTerm,
                binderContext, refNames)
              if fieldEponymType.isNil:
                error("runtimeIndexedFamily constructor `" & ctor.name &
                  "` payload type cannot be represented in the host codec", st)
              proc parameterIndexOf(term: Term): int =
                ## Which family parameter a payload variable
                ## references, or -1: the payload binder sits after
                ## the parameter binders and the preceding
                ## constructor arguments, so the referenced binder
                ## position is determined by the de Bruijn index.
                if term.isNil or term.kind != tV: return -1
                let referenced = payloadPosition +
                  indexedFamilyParameterCount - 1 - int(term.idx)
                if referenced >= 0 and
                    referenced < indexedFamilyParameterCount:
                  referenced
                else: -1
              var hostFieldType: NimNode
              let hoIx = ctor.hoPayloadArguments.find(payloadPosition)
              if hoIx >= 0:
                # Higher-order payload (#581): a family target
                # stores a type-erased closure returning RootRef
                # -- the structural layout cannot spell its own
                # node type (illegal type recursion through a
                # tuple); a parameter target stores the
                # parameter placeholder and a scalar target its
                # canonical carrier. Generated read sites wrap
                # it and validate the produced value per
                # invocation.
                var formal = newNimNode(nnkFormalParams)
                let hoTag = hoFamilyTags[hoIx]
                formal.add(
                  if hoTag == hoPayloadTargetParameter:
                    ident(indexedFamilyParameterPlaceholder(
                      indexedFamilyParameterNames.find(
                        ctor.hoPayloadFamilies[hoIx])))
                  elif hoTag == hoPayloadTargetScalar:
                    if ctor.hoPayloadFamilies[hoIx] == "Bool" and
                        teleNativeBool:
                      ident"bool"
                    else:
                      ident"int"
                  else:
                    ident"RootRef")
                for teleIx, teleIsBool in
                    ctor.hoPayloadTeleIsBool[hoIx]:
                  formal.add(newIdentDefs(
                    ident("hoArg" & $teleIx),
                    hoTeleCarrierAt(hoTeleCarriers[hoIx],
                      ctor.hoPayloadTeleIsBool[hoIx], teleIx,
                      teleNativeBool),
                    newEmptyNode()))
                hostFieldType = newTree(nnkProcTy, formal,
                  newTree(nnkPragma, ident"closure"))
              elif ctor.containerPayloadArguments.find(
                  payloadPosition) >= 0:
                # Nested container payload (#581): elements are
                # nodes of this same layout, which the structural
                # layout cannot spell (illegal type recursion), so
                # the field stores them type-erased as
                # seq[RootRef] -- one entry per element (Option
                # at most one, Sigma exactly one, Vec/List any
                # count). Construction extracts, read sites
                # reconstruct, and validation casts each element
                # back and walks it (family identity, tag, and
                # index checks catch a forged element). A Sigma
                # field stores the other component beside the
                # element sequence, in Sigma order.
                let containerIx = ctor.containerPayloadArguments.find(
                  payloadPosition)
                let containerKind =
                  ctor.containerPayloadKinds[containerIx]
                let erasedElements = newTree(nnkBracketExpr,
                  ident"seq", ident"RootRef")
                if containerKind in {containerPayloadSigmaSecond,
                    containerPayloadSigmaFirst}:
                  let sigma = runtimeSigmaComponents(fieldEponymType,
                    allowDependent = true)
                  let otherAst = if containerKind ==
                      containerPayloadSigmaSecond:
                      sigma.first else: sigma.second
                  if otherAst.isNil:
                    error("runtimeIndexedFamily constructor `" &
                      ctor.name & "` Sigma container payload has " &
                      "no mapped host representation", st)
                  var otherHost = runtimeNimType(otherAst, result,
                    @[], allowDependentSigma = true)
                  if otherHost.isNil and otherAst.kind == nnkIdent:
                    # Other component is a family parameter.
                    for parameterIx, parameterName in
                        indexedFamilyParameterNames:
                      if $otherAst == parameterName:
                        otherHost = ident(
                          indexedFamilyParameterPlaceholder(
                            parameterIx))
                        break
                  if otherHost.isNil:
                    error("runtimeIndexedFamily constructor `" &
                      ctor.name & "` Sigma container payload other " &
                      "component has no mapped host representation",
                      st)
                  hostFieldType = if containerKind ==
                      containerPayloadSigmaSecond:
                      newTree(nnkTupleTy,
                        newIdentDefs(ident"field0", otherHost,
                          newEmptyNode()),
                        newIdentDefs(ident"field1", erasedElements,
                          newEmptyNode()))
                    else:
                      newTree(nnkTupleTy,
                        newIdentDefs(ident"field0", erasedElements,
                          newEmptyNode()),
                        newIdentDefs(ident"field1", otherHost,
                          newEmptyNode()))
                else:
                  hostFieldType = erasedElements
              elif parameterIndexOf(fieldTerm) >= 0:
                # Direct parameter payload (`x : A`, `y : B`): the
                # layout template spells that parameter's
                # placeholder, substituted with the instantiation's
                # carrier at use sites (#867).
                hostFieldType = ident(indexedFamilyParameterPlaceholder(
                  parameterIndexOf(fieldTerm)))
              elif fieldTerm.kind == tSi:
                # Sigma payload (#581): a non-dependent pair
                # stores as the host tuple of its components;
                # scalar domains validate at both boundaries. A
                # dependent Sigma payload (second component
                # mentioning the binder) admits only for the
                # gated member-container shape (`Sig(m: Nat,
                # Vec A m)`, multi-Sigma included), whose length
                # obligation the boundary walk reads from the
                # stored Sigma component; a plain dependent
                # Sigma payload with no parameter leaf fails
                # closed by name.
                let sigma = runtimeSigmaComponents(fieldEponymType)
                let depMember = sigma.first.isNil and
                  dependentMemberContainerShape(fieldEponymType,
                    indexedFamilyParameterNames, binderContext)
                if sigma.first.isNil and not depMember:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` dependent Sigma payload does " &
                    "not admit yet", st)
                hostFieldType = if depMember: nil
                  else: runtimeNimType(fieldEponymType, result, @[])
                if hostFieldType.isNil:
                  # A parameter component (`Sig(m: Nat, A)`,
                  # #581) spells its placeholder in the tuple;
                  # the dependent member-container shape spells
                  # `tuple[int, seq[placeholder]]`.
                  hostFieldType = parameterContainerHostType(
                    fieldEponymType, result,
                    indexedFamilyParameterNames,
                    allowDependent = depMember)
                if hostFieldType.isNil:
                  error("runtimeIndexedFamily constructor `" &
                    ctor.name & "` Sigma payload has no mapped " &
                    "host representation", st)
              elif fieldTerm.kind == tR and fieldTerm.refId in reps:
                hostFieldType = copyNimTree(reps[fieldTerm.refId].nimType)
              elif fieldTerm.kind == tApp:
                var appArgs: seq[Term] = @[]
                var head = fieldTerm
                while head.kind == tApp:
                  appArgs.add(head.arg)
                  head = head.fn
                appArgs.reverse()
                if head.kind == tR and head.refId in reps and
                    reps[head.refId].isRuntimeVector and appArgs.len == 2 and
                    appArgs[0].kind == tR and appArgs[0].refId in reps:
                  hostFieldType = newTree(nnkBracketExpr, ident"seq",
                    copyNimTree(reps[appArgs[0].refId].nimType))
                elif head.kind == tR and head.refId in reps and
                    (reps[head.refId].isRuntimeVector or
                     reps[head.refId].isRuntimeList or
                     reps[head.refId].isRuntimeOption) and
                    appArgs.len >= 1 and
                    parameterIndexOf(appArgs[0]) >= 0:
                  # Container-of-parameter payload (`Vec A n`,
                  # `List B`, `Option A`): seq/Option of that
                  # parameter's placeholder in the layout template.
                  let placeholder = ident(
                    indexedFamilyParameterPlaceholder(
                      parameterIndexOf(appArgs[0])))
                  hostFieldType = if reps[head.refId].isRuntimeOption:
                      newTree(nnkBracketExpr, bindSym"Option", placeholder)
                    else:
                      newTree(nnkBracketExpr, ident"seq", placeholder)
                elif head.kind == tR and head.refId in reps and
                    (reps[head.refId].isRuntimeVector or
                     reps[head.refId].isRuntimeList or
                     reps[head.refId].isRuntimeOption):
                  hostFieldType = runtimeNimType(fieldEponymType, result, @[])
                  if hostFieldType.isNil:
                    # A parameter under deeper container layers
                    # (`Option (List A)`, `Vec (Option A) k`,
                    # #581) spells its placeholder at the leaf;
                    # a deep dependent Sigma (`Option (Sig(m:
                    # Nat, Vec A m))`) admits only for the gated
                    # member-container shape.
                    hostFieldType = parameterContainerHostType(
                      fieldEponymType, result,
                      indexedFamilyParameterNames,
                      allowDependent =
                        dependentMemberContainerShape(
                          fieldEponymType,
                          indexedFamilyParameterNames,
                          binderContext))
                  if hostFieldType.isNil:
                    error("runtimeIndexedFamily constructor `" & ctor.name &
                      "` container payload has no mapped host representation", st)
                elif head.kind == tR and head.refId in reps and
                    not reps[head.refId].isRuntimeIndexedNat and
                    not reps[head.refId].isRuntimeIndexedNatRecursive and
                    not reps[head.refId].isRuntimeVector:
                  let headMapping = reps[head.refId]
                  if headMapping.isRuntimeIndexedFamily and
                      headMapping.runtimeIndexedFamilyParameterCount > 0:
                    # Parameterized family payload (#867): the child
                    # layout is a template, so substitute each
                    # parameter with this field's instantiation --
                    # this family's own parameter placeholder for a
                    # uniform parameter variable, the concrete
                    # carrier for a concrete instantiation
                    # (`PTree Nat`, `PTree Bool`). Copying the
                    # template verbatim leaked the placeholder ident
                    # into generated code for concrete payloads.
                    var replacements: seq[NimNode] = @[]
                    for parameterIx in 0 ..<
                        headMapping.runtimeIndexedFamilyParameterCount:
                      if parameterIx >= appArgs.len:
                        error("runtimeIndexedFamily constructor `" &
                          ctor.name & "` payload of parameterized " &
                          "family `" & headMapping.eponymName &
                          "` is missing a parameter argument", st)
                      let parameterArg = appArgs[parameterIx]
                      let ownParameter = parameterIndexOf(parameterArg)
                      if ownParameter >= 0:
                        replacements.add(ident(
                          indexedFamilyParameterPlaceholder(ownParameter)))
                      else:
                        let argAst = if fieldEponymType.kind in
                            {nnkCall, nnkCommand, nnkObjConstr,
                             nnkBracketExpr} and
                            fieldEponymType.len > parameterIx + 1:
                            fieldEponymType[parameterIx + 1]
                          else: nil
                        let hostType = if argAst.isNil: nil
                          else: runtimeFamilyParameterHostType(argAst,
                            result, @[])
                        if hostType.isNil:
                          error("runtimeIndexedFamily constructor `" &
                            ctor.name & "` payload of parameterized " &
                            "family `" & headMapping.eponymName &
                            "` has no mapped host representation for " &
                            "its parameter instantiation", st)
                        replacements.add(hostType)
                    hostFieldType = substIndexedFamilyParameters(
                      headMapping.nimType, replacements)
                  else:
                    hostFieldType = copyNimTree(headMapping.nimType)
                else:
                  error("runtimeIndexedFamily constructor `" & ctor.name &
                    "` has unsupported payload field shape", st)
              else:
                error("runtimeIndexedFamily constructor `" & ctor.name &
                  "` has unsupported payload field shape", st)
              let fieldName = ident("field" & $payloadIx)
              product.add(newIdentDefs(fieldName, hostFieldType,
                newEmptyNode()))
              payloadHostTypes.add(hostFieldType)
              payloadEponymTypes.add(fieldEponymType)
            while binderContext.len <
                ctor.argumentCount + indexedFamilyParameterCount:
              if currentType.isNil or currentType.kind != tPi:
                error("runtimeIndexedFamily constructor `" & ctor.name &
                  "` has an incomplete checked telescope", st)
              let binderName = if currentType.scope.adv.len > 0 and
                  currentType.scope.adv != "_": currentType.scope.adv
                else: "runtimeIndexedArg" & $binderContext.len
              binderContext = @[binderName] & binderContext
              currentType = currentType.scope.bdy
            indexedFamilyPayloadTypes.add(payloadHostTypes)
            indexedFamilyPayloadEponymTypes.add(payloadEponymTypes)
            constructorProducts.add(product)
        except ValueError as e:
          error("runtimeIndexedFamily(" & name & "): " & e.msg, st)
        # Layout is RuntimeEither[product0, RuntimeEither[product1, ...]]
        # and is intentionally structural so separately compiled producer
        # and consumer blocks agree on the same checked declaration.
        indexedFamilyLayout = constructorProducts[^1]
        if constructorProducts.len > 1:
          for i in countdown(constructorProducts.high - 1, 0):
            indexedFamilyLayout = newTree(nnkBracketExpr,
              bindSym"RuntimeEither", constructorProducts[i],
              indexedFamilyLayout)
        let definingSource = if checkedGlobals[name].loc.source.len > 0:
          checkedGlobals[name].loc.source else: sourcePath
        indexedNatFamilyKey = normalizedPath(definingSource) & "#" &
          (if isIndexedFamilyGroup: indexedFamilyNames.join("+") else: name)
      let indexedNatTypeSym = if isIndexedFamily:
        bindSym"RuntimeIndexedFamily"
      elif isIndexedNatRecursive:
        bindSym"RuntimeIndexedNatRecursiveVariant"
      elif indexedNatHasVecPayload:
        bindSym"RuntimeIndexedNatVecVariant"
      else:
        bindSym"RuntimeIndexedNatVariant"
      if isCodec:
        # Validate the encoder/decoder signatures at the declaration
        # (#805): a codec position now enters the direct plan as its
        # carrier, so a definition that only transports the value
        # never calls the codec -- without this check a mismatched
        # encoder signature would compile silently and only fail
        # confusingly at some later Value boundary.
        proc codecSigCheck(fn: NimNode, carrierFirst: bool,
                           role: string): NimNode =
          let carrier = copyNimTree(st[2])
          let valueTy = bindSym"RuntimeValue"
          let globalsTy = bindSym"RuntimeGlobals"
          let formal = newTree(nnkFormalParams,
            if carrierFirst: valueTy else: carrier,
            newIdentDefs(ident"value",
              if carrierFirst: carrier else: copyNimTree(valueTy),
              newEmptyNode()),
            newIdentDefs(ident"globals", globalsTy, newEmptyNode()))
          let procTy = newTree(nnkProcTy, formal, newEmptyNode())
          let checkSym = genSym(nskLet, "codecSigCheck")
          let expected = if carrierFirst:
              "proc(value: " & st[2].repr & ", globals: Globals): Value"
            else:
              "proc(value: Value, globals: Globals): " & st[2].repr
          newTree(nnkStaticStmt, newStmtList(newCall(ident"doAssert",
            newCall(ident"compiles", newStmtList(
              newTree(nnkLetSection,
                newIdentDefs(checkSym, procTy, copyNimTree(fn))),
              checkSym)),
            newLit("runtimeCodec(" & name & ", " & st[2].repr & "): " &
              role & " must have type " & expected))))
        emitted.add(codecSigCheck(st[3], true, "encoder"))
        emitted.add(codecSigCheck(st[4], false, "decoder"))
      let manual = HostRuntimeType(eponymName: name,
        nimType: if isVector or isList: ident"seq"
          elif isCExpr: newTree(nnkBracketExpr,
            bindSym"RuntimeCExpr", newLit(cexprFamilyKey))
          elif isVariant: bindSym"RuntimeVariant"
          elif isIndexedFamily: newTree(nnkBracketExpr, indexedNatTypeSym,
            newLit(indexedNatFamilyKey), indexedFamilyLayout,
            newLit(indexedFamilyMaxChildren))
          elif isIndexedNat or isIndexedNatRecursive: newTree(nnkBracketExpr,
            indexedNatTypeSym, newLit(indexedNatFamilyKey))
          elif isOption: ident"Option" else: st[2],
        isRuntimeVector: isVector, isRuntimeList: isList,
        isRuntimeOption: isOption, isRuntimeVariant: isVariant,
        isRuntimeCExpr: isCExpr,
        runtimeCExprConstructorNames: cexprConstructorNames,
        runtimeCExprLogSumConstructorName: cexprLogSumConstructorName,
        runtimeCExprAddConstructorName: cexprAddConstructorName,
        runtimeCExprConstantConstructorName: cexprConstantConstructorName,
        runtimeCExprScaleConstructorName: cexprScaleConstructorName,
        runtimeCExprFamilyName: cexprFamilyName,
        isRuntimeIndexedNat: isIndexedNat or isIndexedNatRecursive,
        isRuntimeIndexedNatRecursive: isIndexedNatRecursive,
        isRuntimeIndexedFamily: isIndexedFamily,
        isRuntimeIndexedFamilyGroup: isIndexedFamilyGroup,
        runtimeIndexedFamilyMemberNames: indexedFamilyNames,
        runtimeIndexedFamilyMemberHasIndex: indexedFamilyMemberHasIndex,
        runtimeIndexedFamilyHasIndex: indexedFamilyHasIndex,
        runtimeIndexedFamilyIndexIsBool: indexedFamilyIndexIsBool,
        runtimeIndexedFamilyParameterCount: indexedFamilyParameterCount,
        runtimeIndexedFamilyParameterNames: indexedFamilyParameterNames,
        runtimeIndexedFamilyBoolArgumentPositions:
          indexedFamilyBoolArgumentPositions,
        runtimeIndexedFamilyFamilyTag: indexedFamilyFamilyTag,
        runtimeIndexedFamilyConstructorRefIds: indexedFamilyConstructorRefIds,
        runtimeIndexedFamilyConstructorNames: indexedFamilyConstructorNames,
        runtimeIndexedFamilyArgumentCounts: indexedFamilyArgumentCounts,
        # Sparse: empty unless some constructor actually has
        # an erased field, so mapping copies stay cheap for
        # the common case (macro VM iteration budget).
        runtimeIndexedFamilyErasedArgumentPositions:
          (if indexedFamilyErasedArgumentPositions.anyIt(
              it.len > 0):
             indexedFamilyErasedArgumentPositions
           else: @[]),
        runtimeIndexedFamilyNatArgumentPositions:
          indexedFamilyNatArgumentPositions,
        runtimeIndexedFamilyNatArgumentBinderNames:
          indexedFamilyNatArgumentBinderNames,
        runtimeIndexedFamilyIndexArgumentPositions:
          indexedFamilyIndexArgumentPositions,
        runtimeIndexedFamilyResultIndices: indexedFamilyResultIndices,
        runtimeIndexedFamilyIndexBinderNames:
          indexedFamilyIndexBinderNames,
        runtimeIndexedFamilyFixedIndices: indexedFamilyFixedIndices,
        runtimeIndexedFamilyPayloadArgumentPositions:
          indexedFamilyPayloadArgumentPositions,
        runtimeIndexedFamilyPayloadTypes: indexedFamilyPayloadTypes,
        runtimeIndexedFamilyPayloadEponymTypes:
          indexedFamilyPayloadEponymTypes,
        runtimeIndexedFamilyRecursiveArgumentPositions:
          indexedFamilyRecursiveArgumentPositions,
        runtimeIndexedFamilyRecursiveArgumentIndices:
          indexedFamilyRecursiveArgumentIndices,
        runtimeIndexedFamilyConstructorFamilyTags:
          indexedFamilyConstructorFamilyTags,
        runtimeIndexedFamilyRecursiveArgumentFamilies:
          indexedFamilyRecursiveArgumentFamilies,
        runtimeIndexedFamilyVectorPayloadArguments:
          indexedFamilyVectorPayloadArguments,
        runtimeIndexedFamilyVectorPayloadIndices:
          indexedFamilyVectorPayloadIndices,
        runtimeIndexedFamilyMatrixPayloadArguments:
          indexedFamilyMatrixPayloadArguments,
        runtimeIndexedFamilyMatrixPayloadIndices:
          indexedFamilyMatrixPayloadIndices,
        runtimeIndexedFamilyExternalPayloadFieldIndices:
          indexedFamilyExternalPayloadFieldIndices,
        runtimeIndexedFamilyExternalPayloadFamilies:
          indexedFamilyExternalPayloadFamilies,
        runtimeIndexedFamilyExternalPayloadIndices:
          indexedFamilyExternalPayloadIndices,
        runtimeIndexedFamilyHoPayloadFieldIndices:
          indexedFamilyHoPayloadFieldIndices,
        runtimeIndexedFamilyHoPayloadFamilies:
          indexedFamilyHoPayloadFamilies,
        runtimeIndexedFamilyHoPayloadTargetNames:
          indexedFamilyHoPayloadTargetNames,
        runtimeIndexedFamilyHoPayloadIndices:
          indexedFamilyHoPayloadIndices,
        runtimeIndexedFamilyHoPayloadTeleIsBool:
          indexedFamilyHoPayloadTeleIsBool,
        runtimeIndexedFamilyHoPayloadTeleDomains:
          indexedFamilyHoPayloadTeleDomains,
        runtimeIndexedFamilyHoPayloadTeleCarriers:
          indexedFamilyHoPayloadTeleCarriers,
        runtimeIndexedFamilyContainerPayloadFieldIndices:
          indexedFamilyContainerPayloadFieldIndices,
        runtimeIndexedFamilyContainerPayloadKinds:
          indexedFamilyContainerPayloadKinds,
        runtimeIndexedFamilyContainerPayloadHoTeleIsBool:
          indexedFamilyContainerPayloadHoTeleIsBool,
        runtimeIndexedFamilyContainerPayloadHoTeleDomains:
          indexedFamilyContainerPayloadHoTeleDomains,
        runtimeIndexedFamilyContainerPayloadHoTeleCarriers:
          indexedFamilyContainerPayloadHoTeleCarriers,
        runtimeIndexedFamilyContainerPayloadFamilies:
          indexedFamilyContainerPayloadFamilies,
        runtimeIndexedFamilyContainerPayloadIndices:
          indexedFamilyContainerPayloadIndices,
        runtimeIndexedFamilyContainerPayloadVecLengths:
          indexedFamilyContainerPayloadVecLengths,
        runtimeIndexedFamilyContainerPayloadSigmaOtherKinds:
          indexedFamilyContainerPayloadSigmaOtherKinds,
        runtimeIndexedFamilyContainerPayloadChains:
          indexedFamilyContainerPayloadChains,
        runtimeIndexedFamilyContainerPayloadChainVecLengths:
          indexedFamilyContainerPayloadChainVecLengths,
        runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds:
          indexedFamilyContainerPayloadChainSigmaOtherKinds,
        runtimeIndexedFamilyContainerPayloadWrapperNames:
          indexedFamilyContainerPayloadWrapperNames,
        runtimeIndexedFamilyContainerPayloadWrapperLayers:
          indexedFamilyContainerPayloadWrapperLayers,
        runtimeIndexedFamilyMaxChildren: indexedFamilyMaxChildren,
        runtimeFamilyKey: if isCExpr: cexprFamilyKey
          else: indexedNatFamilyKey,
        runtimeConstructorName: indexedNatCtorName,
        runtimeFixedConstructorName: indexedNatFixedCtorName,
        runtimeConstructorNames: indexedNatCtorNames,
        runtimeIndexedNatHasVecPayload: indexedNatHasVecPayload,
        runtimeIndexedNatHasVectorDataPayload:
          indexedNatHasVectorDataPayload,
        runtimeIndexedNatRecursiveVarName: recursiveVarName,
        runtimeIndexedNatRecursiveDataName: recursiveDataName,
        runtimeIndexedNatRecursiveMinusName: recursiveMinusName,
        runtimeIndexedNatRecursiveMatVecName: recursiveMatVecName,
        runtimeIndexedNatRecursiveHasMatVec: recursiveHasMatVec,
        isRuntimeCodec: isCodec,
        isGenericTypeWitnessable: genericTypeWitnessable,
        encoder: if isCodec: st[3] else: nil,
        decoder: if isCodec: st[4] else: nil)
      if isIndexedFamily:
        # Name the node carrier (#867): the structural layout type
        # (family key, nested sum-of-products, child bound) is not
        # spellable by hand, so a host record field carrying a
        # family node previously needed `typeof` on a constructor
        # result. Emit `<Family>RuntimeNode` as an alias for the
        # carrier -- generic over the parameter placeholders for a
        # parameterized family, so `PFamRuntimeNode[int]` spells
        # the `PFam[Nat, n]` node -- guarded so redeclaring the
        # family in a later block of the same module (or a user
        # type of the same name) does not collide.
        let aliasNames = if isIndexedFamilyGroup: indexedFamilyNames
          else: @[name]
        for aliasFamily in aliasNames:
          let aliasName = ident(aliasFamily & "RuntimeNode")
          var genericParams = newEmptyNode()
          if indexedFamilyParameterCount > 0:
            genericParams = newTree(nnkGenericParams)
            for parameterIndex in 0 ..< indexedFamilyParameterCount:
              genericParams.add(newIdentDefs(
                ident(indexedFamilyParameterPlaceholder(parameterIndex)),
                newEmptyNode(), newEmptyNode()))
          let aliasDef = newTree(nnkTypeSection,
            newTree(nnkTypeDef,
              newTree(nnkPostfix, ident"*", aliasName),
              genericParams,
              copyNimTree(manual.nimType)))
          emitted.add(newTree(nnkWhenStmt,
            newTree(nnkElifBranch,
              newTree(nnkPrefix, ident"not",
                newCall(ident"declared", copyNimTree(aliasName))),
              newStmtList(aliasDef))))
      if isIndexedFamily:
        # Record the declaration for cross-block propagation (#581):
        # import-origin families only, keyed by defining source so a
        # same-named family from another source never inherits it.
        for familyName in indexedFamilyNames:
          if familyName in checkedGlobals and
              checkedGlobals[familyName].loc.source.len > 0:
            let key = normalizedPath(
              checkedGlobals[familyName].loc.source) & "#" & familyName
            var triggers = indexedFamilyNames &
              indexedFamilyConstructorNames
            for member in indexedFamilyNames:
              if member.len > 0:
                var elimName = member
                elimName[0] = elimName[0].toLowerAscii()
                triggers.add(elimName & "Elim")
            crossBlockFamilyDescriptors[key] =
              (members: indexedFamilyNames, triggers: triggers)
      if isIndexedFamilyGroup:
        for familyTag, familyName in indexedFamilyNames:
          var memberMapping = manual
          memberMapping.eponymName = familyName
          memberMapping.runtimeIndexedFamilyFamilyTag = familyTag
          if familyTag < indexedFamilyMemberIndexIsBool.len:
            memberMapping.runtimeIndexedFamilyIndexIsBool =
              indexedFamilyMemberIndexIsBool[familyTag]
          if familyTag < indexedFamilyMemberHasIndex.len:
            memberMapping.runtimeIndexedFamilyHasIndex =
              indexedFamilyMemberHasIndex[familyTag]
          if familyName in checkedGlobals:
            let entry = checkedGlobals[familyName]
            if not entry.tm.isNil and entry.tm.kind == tR:
              reps[entry.tm.refId] = memberMapping
          result.add(memberMapping)
      else:
        if name in checkedGlobals:
          let entry = checkedGlobals[name]
          if not entry.tm.isNil and entry.tm.kind == tR:
            reps[entry.tm.refId] = manual
        result.add(manual)

proc validateHostBoolCodec(globals: Globals) =
  if "Bool" notin globals:
    raise newException(ValueError, "Bool is not declared; import bool.ep")
  let boolId = globals["Bool"].tm.refId
  for constructorName in ["true", "false"]:
    if constructorName notin globals:
      raise newException(ValueError,
        "Bool constructor '" & constructorName & "' is not declared; import bool.ep")
    let constructor = globals[constructorName]
    if not constructor.isDataConstructor or constructor.ty.isNil or
        constructor.ty.kind != tR or constructor.ty.refId != boolId:
      raise newException(ValueError,
        "Bool codec requires '" & constructorName & "' to construct Bool")

proc runtimeTypeAfterArgs(n: NimNode, count: int,
    argNames: var seq[string]): NimNode =
  ## Extract the result type after the explicit arrows/Pi binders accepted by
  ## a typed pair adapter. Keep this original type AST so dependent Sigma
  ## codecs can see the actual index expressions from the postulate.
  if count < 0: return nil
  if count == 0: return copyNimTree(n)
  if n.kind == nnkPar and n.len == 1:
    return runtimeTypeAfterArgs(n[0], count, argNames)
  if n.kind == nnkInfix and n.len == 3 and $n[0] == "->":
    let operands = arrowOperands(n)
    if count < operands.len - 1:
      for _ in 0 ..< count: argNames.add("")
      var remaining = copyNimTree(operands[^1])
      for i in countdown(operands.len - 2, count):
        remaining = newTree(nnkInfix, ident"->",
          copyNimTree(operands[i]), remaining)
      return remaining
    for _ in 0 ..< operands.len - 1: argNames.add("")
    return runtimeTypeAfterArgs(operands[^1],
      count - (operands.len - 1), argNames)
  if n.kind in {nnkCall, nnkObjConstr} and n.len >= 3 and
      n[0].kind == nnkIdent and $n[0] == "Pi":
    var remaining = count
    for i in 1 ..< n.len - 1:
      let binder = n[i]
      if binder.kind == nnkExprColonExpr:
        argNames.add(binderName(binder[0]))
        dec remaining
      elif binder.kind == nnkTableConstr:
        for _ in binder: argNames.add("")
        remaining -= binder.len
      else:
        return nil
      if remaining < 0: return nil
    return runtimeTypeAfterArgs(n[^1], remaining, argNames)
  nil

proc runtimeTermTypeAst(term: Term, ctx: seq[string],
    refNames: Table[int, string]): NimNode =
  if term.isNil: return nil
  case term.kind
  of tR:
    if term.refId in refNames: ident(refNames[term.refId]) else: nil
  of tV:
    if term.idx >= 0 and term.idx < ctx.len: ident(ctx[term.idx]) else: nil
  of tPi, tSi:
    if term.kind == tPi:
      var callbackParams = newNimNode(nnkFormalParams)
      callbackParams.add(newEmptyNode())
      var callbackCtx = ctx
      var callbackNames: seq[string] = @[]
      var current = term
      var argumentIndex = 0
      while not current.isNil and current.kind == tPi:
        if current.impl or current.qty == q0 or current.dom.isNil or
            current.dom.kind == tType:
          return nil
        var name = if current.scope.adv.len > 0 and
            current.scope.adv != "_": current.scope.adv
          else: "runtimeCallbackArg" & $argumentIndex
        if name in ctx or name in callbackNames:
          name = "runtimeCallbackArg" & $argumentIndex
          while name in ctx or name in callbackNames:
            name.add('_')
        let argType = runtimeTermTypeAst(current.dom, callbackCtx, refNames)
        if argType.isNil: return nil
        callbackParams.add(newIdentDefs(ident(name), argType,
          newEmptyNode()))
        callbackNames.add(name)
        callbackCtx = @[name] & callbackCtx
        current = current.scope.bdy
        inc argumentIndex
      let callbackResult = runtimeTermTypeAst(current, callbackCtx, refNames)
      if callbackResult.isNil: return nil
      callbackParams[0] = callbackResult
      result = newNimNode(nnkProcTy)
      result.add(callbackParams)
      var callbackPragmas = newNimNode(nnkPragma)
      callbackPragmas.add(ident"closure")
      result.add(callbackPragmas)
      return
    let binderName = if term.scope.adv.len > 0 and term.scope.adv != "_":
      term.scope.adv else: "runtimeIndex" & $ctx.len
    let domain = runtimeTermTypeAst(term.dom, ctx, refNames)
    let body = runtimeTermTypeAst(term.scope.bdy,
      @[binderName] & ctx, refNames)
    if domain.isNil or body.isNil: return nil
    let binder = newTree(nnkExprColonExpr, ident(binderName), domain)
    newCall(if term.kind == tPi: ident"Pi" else: ident"Sig", binder, body)
  of tApp:
    var args: seq[Term] = @[]
    var head = term
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    let callee = runtimeTermTypeAst(head, ctx, refNames)
    if callee.isNil: return nil
    var application = newCall(callee)
    for i in countdown(args.high, 0):
      let arg = runtimeTermTypeAst(args[i], ctx, refNames)
      if arg.isNil: return nil
      application.add(arg)
    application
  of tLam:
    # Eliminator motive/step lambdas inside an index term (#581):
    # render the surface `lam(x: T) => body` spelling so the
    # synthetic signature's index plan parses like a written one.
    let binderName = if term.scope.adv.len > 0 and term.scope.adv != "_":
      term.scope.adv else: "runtimeLamArg" & $ctx.len
    let domain = runtimeTermTypeAst(term.dom, ctx, refNames)
    let body = runtimeTermTypeAst(term.scope.bdy,
      @[binderName] & ctx, refNames)
    if domain.isNil or body.isNil: return nil
    newTree(nnkInfix, ident"=>",
      newTree(nnkObjConstr, ident"lam",
        newTree(nnkExprColonExpr, ident(binderName), domain)),
      body)
  of tInt: newLit(term.intVal)
  of tNatLit: newLit(term.natLitVal)
  of tNatSing: newLit(term.natSingVal)
  of tType:
    if term.lvl == 0: ident"Univ" else: nil
  else: nil

proc runtimeTermTypeAfterArgs(ty: Term, count: int, globals: Globals):
    tuple[resultType: NimNode, argNames: seq[string]] =
  var current = ty
  for i in 0 ..< count:
    if current.isNil or current.kind != tPi: return
    let binderName = if current.scope.adv.len > 0 and
        current.scope.adv != "_": current.scope.adv
      else: "runtimePairArg" & $i
    result.argNames.add(if current.scope.adv == "_": "" else: binderName)
    current = current.scope.bdy
  var refNames = initTable[int, string]()
  for name, entry in globals:
    if not entry.tm.isNil and entry.tm.kind == tR:
      refNames[entry.tm.refId] = name
  var ctx = newSeq[string](result.argNames.len)
  for i, name in result.argNames:
    ctx[result.argNames.high - i] = if name.len == 0:
      "runtimePairArg" & $i else: name
  result.resultType = runtimeTermTypeAst(current, ctx, refNames)

proc importedRuntimeProcDecl(definition: ElabDef,
                             globals: Globals): NimNode =
  ## Rebuild a simple imported Pi signature as a synthetic Nim proc AST so
  ## the ordinary codec generator can emit typed wrappers for it.
  var refNames = initTable[int, string]()
  for name, entry in globals:
    if not entry.tm.isNil and entry.tm.kind == tR:
      refNames[entry.tm.refId] = name
  var current = definition.tyTm
  var ctx: seq[string] = @[]
  var genericParams = newNimNode(nnkGenericParams)
  var formal = newNimNode(nnkFormalParams)
  formal.add(newEmptyNode())
  var argumentIndex = 0
  var genericIndex = 0
  while not current.isNil and current.kind == tPi:
    if current.dom.isNil:
      return nil
    # Implicit non-Univ binders (e.g. a clause definition's implicit
    # index `Pi({n: Nat}, Tree[n] -> Nat)`) become explicit Nim
    # formals: the host wrapper takes the index as an argument, as
    # the equivalent written proc would.
    var name = if current.scope.adv.len > 0 and
        current.scope.adv != "_": current.scope.adv
      else: (if current.dom.kind == tType: "RuntimeType" & $genericIndex
             else: "runtimeArg" & $argumentIndex)
    if name in ctx:
      name = (if current.dom.kind == tType: "RuntimeType" & $genericIndex
              else: "runtimeArg" & $argumentIndex)
      while name in ctx:
        name.add('_')
    if current.dom.kind == tType:
      if current.dom.lvl != 0:
        return nil
      genericParams.add(newIdentDefs(ident(name), ident"Univ",
        newEmptyNode()))
      ctx = @[name] & ctx
      current = current.scope.bdy
      inc genericIndex
      continue
    let argType = runtimeTermTypeAst(current.dom, ctx, refNames)
    if argType.isNil: return nil
    formal.add(newIdentDefs(ident(name), argType, newEmptyNode()))
    ctx = @[name] & ctx
    current = current.scope.bdy
    inc argumentIndex
  if argumentIndex == 0: return nil
  let resultType = runtimeTermTypeAst(current, ctx, refNames)
  if resultType.isNil: return nil
  formal[0] = resultType
  result = newNimNode(nnkProcDef)
  result.add(ident(definition.name))
  result.add(newEmptyNode())
  result.add(if genericParams.len > 0: genericParams else: newEmptyNode())
  result.add(formal)
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(newEmptyNode())

proc importedRuntimeNullaryProcDecl(definition: ElabDef,
                                    globals: Globals): NimNode =
  ## Synthetic source signature for plan analysis of an imported nullary
  ## definition. The ordinary wrapper reconstruction keeps its existing
  ## policy; this declaration only supplies the checked result type and an
  ## empty runtime telescope to the direct-entry planner.
  if definition.tyTm.isNil or definition.tyTm.kind == tPi: return nil
  var refNames = initTable[int, string]()
  for name, entry in globals:
    if not entry.tm.isNil and entry.tm.kind == tR:
      refNames[entry.tm.refId] = name
  let resultType = runtimeTermTypeAst(definition.tyTm, @[], refNames)
  if resultType.isNil: return nil
  var formal = newNimNode(nnkFormalParams)
  formal.add(resultType)
  result = newNimNode(nnkProcDef)
  result.add(ident(definition.name))
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(formal)
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(newEmptyNode())

proc hostPostulateBindings(body: NimNode): seq[HostPostulateBinding] =
  var seen = initHashSet[string]()
  for st in body:
    if st.kind == nnkCall and st.len > 0 and st[0].kind == nnkIdent and
        $st[0] in ["bindPostulate", "bindPostulateValue", "bindPostulatePair",
                   "bindPostulatePairTrusted", "bindPostulateMutable"]:
      let rawValue = $st[0] == "bindPostulateValue"
      let mutableArgs = $st[0] == "bindPostulateMutable"
      let pairResult = $st[0] in ["bindPostulatePair", "bindPostulatePairTrusted"]
      let trustedPairIndex = $st[0] == "bindPostulatePairTrusted"
      if pairResult:
        if st.len notin {6, 7, 8} or st[1].kind != nnkIdent:
          error($st[0] & " expects (name, nimProc, Argument[, Argument...], First, Second)", st)
      elif st.len < 3 or st[1].kind != nnkIdent:
        error("bindPostulate expects (postulateName, nimProcedure[, EponymType...])", st)
      let name = $st[1]
      if name in seen:
        error("duplicate bindPostulate for '" & name & "'", st)
      seen.incl(name)
      var typeNames: seq[string] = @[]
      for i in 3 ..< st.len:
        if st[i].kind != nnkIdent:
          error("bindPostulate Eponym type mappings must be identifiers", st[i])
        typeNames.add($st[i])
      var pairResultType: NimNode = nil
      var pairResultArgNames: seq[string] = @[]
      if pairResult:
        for declaration in body:
          if declaration.kind == nnkCall and declaration.len == 3 and
              declaration[0].kind == nnkIdent and
              $declaration[0] == "postulate" and
              declaration[1].kind == nnkIdent and
              $declaration[1] == name:
            pairResultType = runtimeTypeAfterArgs(declaration[2],
              typeNames.len - 2, pairResultArgNames)
            break
      result.add(HostPostulateBinding(postulateName: name,
                                     implementation: st[2],
                                     eponymTypes: typeNames,
                                     pairResultType: pairResultType,
                                     pairResultArgNames: pairResultArgNames,
                                     pairResult: pairResult,
                                     pairArgCount: if pairResult:
                                       typeNames.len - 2 else: 0,
                                     trustedPairIndex: trustedPairIndex,
                                     rawValue: rawValue,
                                     mutableArgs: mutableArgs))

proc mentionsName(node: NimNode, name: string): bool =
  if node.kind in {nnkIdent, nnkSym} and $node == name:
    return true
  for child in node:
    if mentionsName(child, name):
      return true

proc mentionsNameOutsideIndexArgs(node: NimNode, name: string): bool =
  ## Like `mentionsName`, but an occurrence inside the square brackets of
  ## a generic instantiation call — `genericVecId[n](xs)` — is an index
  ## argument, erased before codegen, not a computational use of the
  ## binder. A bare index expression such as `xs[n]` is still a use:
  ## only brackets serving as a call's callee are skipped.
  if node.kind == nnkCall and node.len > 0 and
      node[0].kind == nnkBracketExpr:
    if mentionsNameOutsideIndexArgs(node[0][0], name):
      return true
    for i in 1 ..< node.len:
      if mentionsNameOutsideIndexArgs(node[i], name):
        return true
    return false
  if node.kind in {nnkIdent, nnkSym} and $node == name:
    return true
  for child in node:
    if mentionsNameOutsideIndexArgs(child, name):
      return true
  false

proc bindingIsReferenced(body: NimNode, postulateName: string): bool =
  ## A binding is useful only if some checked proc body calls its postulate.
  ## This deliberately checks direct references; call-graph reachability is a
  ## separate question because any generated wrapper can be called by Nim.
  for st in body:
    if st.kind == nnkProcDef and st.len > 6 and
        mentionsName(st[6], postulateName):
      return true

proc termReferencesRef(term: Term, refId: int): bool =
  ## Whether a checked term mentions a global, including under binders.
  if term.isNil: return false
  case term.kind
  of tR: term.refId == refId
  of tPi, tSi, tLam:
    termReferencesRef(term.dom, refId) or
      termReferencesRef(term.scope.bdy, refId)
  of tPair:
    termReferencesRef(term.pFst, refId) or
      termReferencesRef(term.pSnd, refId) or
      termReferencesRef(term.pScope.bdy, refId)
  of tApp: termReferencesRef(term.fn, refId) or termReferencesRef(term.arg, refId)
  of tFst, tSnd, tAbsurd: termReferencesRef(term.sub, refId)
  of tLet:
    termReferencesRef(term.letVal, refId) or
      termReferencesRef(term.letTy, refId) or
      termReferencesRef(term.letScope.bdy, refId)
  of tMeta:
    for item in term.metaSpine:
      if termReferencesRef(item, refId): return true
    false
  of tV, tC, tType, tInt, tNatLit, tNatSing, tPrim: false

proc checkedDefReferences(definition: ElabDef, refId: int): bool =
  termReferencesRef(definition.tyTm, refId) or
    termReferencesRef(definition.tmTm, refId)

proc bindingIsReferenced(body: NimNode, postulateName: string,
                         allDefs: seq[ElabDef], globals: Globals): bool =
  ## Keep checking local Nim bodies, and include checked imported bodies.
  if bindingIsReferenced(body, postulateName): return true
  if postulateName notin globals: return false
  let refId = globals[postulateName].tm.refId
  for definition in allDefs:
    if checkedDefReferences(definition, refId): return true
  false

proc postulateTrustLine(binding: HostPostulateBinding): string =
  var form = "bindPostulate"
  var promise = "the Nim adapter behavior is trusted; " &
    "its signature is checked"
  if binding.rawValue:
    form = "bindPostulateValue"
    promise = "the raw RuntimeValue adapter behavior and interpretation are trusted"
  elif binding.pairResult:
    form = if binding.trustedPairIndex:
      "bindPostulatePairTrusted" else: "bindPostulatePair"
    if binding.trustedPairIndex:
      promise = "the host result's dependent Sigma index relationship is trusted"
    else:
      promise = "the generated non-dependent pair codec checks field types; " &
        "adapter behavior is trusted"
  elif binding.mutableArgs:
    form = "bindPostulateMutable"
    promise = "the adapter mutates decoded local var arguments and returns " &
      "their encoded result; host effects and aliases are trusted"
  form & "(" & binding.postulateName & ", " & binding.implementation.repr &
    "): " & promise

proc declaredPostulateNames(body: NimNode): HashSet[string] =
  for st in body:
    if st.kind == nnkCall and st[0].kind == nnkIdent and
        $st[0] == "postulate" and st.len == 3 and st[1].kind == nnkIdent:
      result.incl($st[1])

proc trustBoundaryReportLines(bindings: seq[HostPostulateBinding],
    mappings: seq[HostRuntimeType], trustedPairs, trustedRecords: HashSet[string]):
    seq[string] =
  ## Human-readable inventory of explicit block-level host trust boundaries.
  for binding in bindings:
    result.add(postulateTrustLine(binding))

  for mapping in mappings:
    if mapping.isRuntimeTypeWitness:
      if mapping.isDerivedTypeWitness:
        # Derived witnesses compose already-declared mappings; they
        # are not a host trust boundary of their own and are not
        # inventoried per shape.
        continue
      result.add("runtimeTypeWitness(" & mapping.eponymType.repr & ", " &
        mapping.nimType.repr & "): explicit generic carrier correspondence; " &
        "recursive codec behavior is generated from the Eponym type")
      continue
    if mapping.isRuntimeIndexedNat:
      result.add("runtimeIndexedNat(" & mapping.eponymName & "): host layout " &
        "retains the Nat index; generated wrapper and eliminator checks guard it")
    if mapping.isRuntimeCodec:
      result.add("runtimeCodec(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): custom encoder/decoder behavior " &
        "is trusted")
    elif mapping.isBuiltinIntMapping:
      # Issue #545: built-in scalar representations (Nat/Int -> int) are
      # identity value-type representations — aliasing and lifetime rules
      # are not meaningful for them, so they get the narrower promise.
      # Issue #551: user-defined opaque types mapped to int are user
      # assertions, not built-in guarantees, so they use the opaque
      # wording below.
      result.add("runtimeType(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): identity int representation; " &
        "the Eponym/Nim correspondence is trusted")
    elif not mapping.isRuntimeVector and not mapping.isRuntimeList and
        not mapping.isRuntimeOption and not mapping.isRuntimeVariant and
        not mapping.isRuntimeIndexedNat:
      result.add("runtimeType(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): Nim/Eponym type correspondence is " &
        "trusted; host identity, aliasing, and lifetime rules remain with " &
        "the caller")

  var pairNames = toSeq(trustedPairs.items)
  pairNames.sort()
  for name in pairNames:
    result.add("runtimePairTrusted(" & name & "): typed wrappers trust " &
      "dependent Sigma index relationships not reconstructed by codecs")
  var recordNames = toSeq(trustedRecords.items)
  recordNames.sort()
  for name in recordNames:
    result.add("runtimeRecordTrusted(" & name & "): typed wrappers trust " &
      "dependent record relationships not checked by field codecs")

proc isCheckedNatType(globals: Globals, typeName: string): bool =
  ## Classify Nat by the checked declaration's identity, not by its spelling.
  if "Nat" notin globals or typeName notin globals:
    return false
  let nat = globals["Nat"].tm
  let candidate = globals[typeName].tm
  not nat.isNil and not candidate.isNil and nat.kind == tR and
    candidate.kind == tR and nat.refId == candidate.refId

proc isCheckedIntType(globals: Globals, typeName: string): bool =
  ## Classify Int by its checked declaration identity, not by spelling.
  if "Int" notin globals or typeName notin globals:
    return false
  let intTy = globals["Int"].tm
  let candidate = globals[typeName].tm
  not intTy.isNil and not candidate.isNil and intTy.kind == tR and
    candidate.kind == tR and intTy.refId == candidate.refId

proc simpleRuntimeCodec(n: NimNode): string =
  if n.kind == nnkIdent:
    case $n
    of "Int": result = "int"
    of "Nat": result = "nat"
    of "Bool": result = "bool"
    of "unitTy": result = "unit"
    else: result = ""

proc trustedRuntimePairNames(body: NimNode): HashSet[string] =
  result = initHashSet[string]()
  for st in body:
    if st.kind == nnkCall and st.len > 0 and st[0].kind == nnkIdent and
        $st[0] == "runtimePairTrusted":
      let name = $st[1]
      if name in result:
        error("duplicate runtimePairTrusted declaration for '" & name & "'", st)
      result.incl(name)

proc trustedRuntimeRecordNames(body: NimNode): HashSet[string] =
  result = initHashSet[string]()
  for st in body:
    if st.kind == nnkCall and st.len > 0 and st[0].kind == nnkIdent and
        $st[0] == "runtimeRecordTrusted":
      if st.len != 2 or st[1].kind != nnkIdent:
        error("runtimeRecordTrusted expects (RecordType)", st)
      let name = $st[1]
      if name in result:
        error("duplicate runtimeRecordTrusted declaration for '" & name & "'", st)
      result.incl(name)

proc runtimeSigmaComponents(n: NimNode, allowDependent = false):
    tuple[first, second: NimNode, binder: string] =
  ## Runtime tuples represent two-field Sig types. Unless the enclosing
  ## definition or record explicitly trusts dependent indices, reject a
  ## dependent tail rather than erase the first component from its type.
  if n.kind notin {nnkCall, nnkObjConstr} or n.len != 3 or
      n[0].kind != nnkIdent or
      $n[0] != "Sig":
    return
  if n[1].kind == nnkExprColonExpr:
    if n[1].len != 2 or n[1][0].kind != nnkIdent or
        (mentionsName(n[2], $n[1][0]) and not allowDependent):
      return
    return (n[1][1], n[2], $n[1][0])
  (n[1], n[2], "")

proc dependentMemberContainerShape(n: NimNode,
    parameterNames, earlierBinders: seq[string]): bool =
  ## The narrow dependent-Sigma admission gate (#581): a
  ## parameter leaf under Option/List/Vec/Sigma layers where
  ## every Sigma other component is Nat/Bool and every Vec
  ## length is evaluable from the enclosing Sigma binders or
  ## earlier constructor scalar fields. A plain dependent
  ## Sigma payload with no parameter leaf (`Sig(m: Nat,
  ## Vec Nat m)`) is not this shape and keeps its named
  ## rejection; the boundary walk records no obligation for
  ## it.
  proc lenEvaluable(node: NimNode,
      sigmaBinders: seq[string]): bool =
    if node.isNil: return false
    if node.kind == nnkIntLit: return true
    if node.kind in {nnkIdent, nnkSym}:
      return $node == "zero" or $node in sigmaBinders or
        $node in earlierBinders
    var head = node
    var args: seq[NimNode] = @[]
    if head.kind in {nnkCall, nnkCommand} and head.len >= 2:
      for i in 1 ..< head.len: args.add(head[i])
      head = head[0]
    elif head.kind == nnkInfix and head.len == 3:
      args = @[head[1], head[2]]
      head = head[0]
    else:
      return false
    if head.kind notin {nnkIdent, nnkSym}: return false
    if $head == "suc" and args.len == 1:
      return lenEvaluable(args[0], sigmaBinders)
    if $head in ["add", "mul", "+", "*"] and args.len == 2:
      return lenEvaluable(args[0], sigmaBinders) and
        lenEvaluable(args[1], sigmaBinders)
    false
  proc parse(node: NimNode, sigmaBinders: seq[string]): bool =
    if node.isNil: return false
    if node.kind in {nnkIdent, nnkSym}:
      return $node in parameterNames
    var head = node
    var args: seq[NimNode] = @[]
    if head.kind == nnkBracketExpr and head.len >= 2:
      for i in 1 ..< head.len: args.add(head[i])
      head = head[0]
    elif head.kind in {nnkCall, nnkCommand, nnkObjConstr} and
        head.len >= 2:
      for i in 1 ..< head.len: args.add(head[i])
      head = head[0]
    else:
      return false
    if head.kind notin {nnkIdent, nnkSym}: return false
    let name = $head
    if name in ["Option", "List"] and args.len == 1:
      return parse(args[0], sigmaBinders)
    if name == "Vec" and args.len == 2:
      return lenEvaluable(args[1], sigmaBinders) and
        parse(args[0], sigmaBinders)
    if name == "Sig" and args.len == 2:
      var binder = ""
      var first = args[0]
      if first.kind == nnkExprColonExpr and first.len == 2:
        if first[0].kind in {nnkIdent, nnkSym}:
          binder = $first[0]
        first = first[1]
      let second = args[1]
      proc isScalarOther(node: NimNode): bool =
        node.kind in {nnkIdent, nnkSym} and
          $node in ["Nat", "Bool"]
      if isScalarOther(first):
        var innerBinders = sigmaBinders
        if binder.len > 0: innerBinders.add(binder)
        if parse(second, innerBinders): return true
      if isScalarOther(second):
        # Member first: the binder scopes over the scalar
        # second component only, never the member component.
        return parse(first, sigmaBinders)
      return false
    false
  parse(n, @[])

proc parameterContainerHostType(n: NimNode,
    mappings: seq[HostRuntimeType],
    parameterNames: seq[string],
    allowDependent = false): NimNode =
  ## Host carrier of a payload type mentioning a family
  ## parameter under Option/List/Vec/Sigma layers (#581):
  ## `Option (List A)` spells `Option[seq[placeholder]]`,
  ## `Sig(m: Nat, A)` the tuple of the other component's
  ## carrier and the placeholder. A dependent Sigma (second
  ## component mentioning the binder) returns nil unless
  ## `allowDependent` -- the layout derivation passes it
  ## only for the gated member-container shape
  ## (`dependentMemberContainerShape`), spelling
  ## `Sig(m: Nat, Vec A m)` as `tuple[int, seq[placeholder]]`
  ## and a deep `Option (Sig(m: Nat, Vec A m))` likewise
  ## under `Option`.
  if n.isNil:
    return nil
  if n.kind in {nnkIdent, nnkSym}:
    for parameterIx, parameterName in parameterNames:
      if $n == parameterName:
        return ident(indexedFamilyParameterPlaceholder(
          parameterIx))
    return runtimeNimType(n, mappings, @[])
  var head = n
  var args: seq[NimNode] = @[]
  if head.kind == nnkBracketExpr and head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  elif head.kind in {nnkCall, nnkCommand, nnkObjConstr} and
      head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  else:
    return nil
  if head.kind notin {nnkIdent, nnkSym}:
    return nil
  let name = $head
  if name in ["Option", "List"] and args.len == 1:
    let inner = parameterContainerHostType(args[0], mappings,
      parameterNames, allowDependent)
    if inner.isNil:
      return nil
    return if name == "Option":
        newTree(nnkBracketExpr, bindSym"Option", inner)
      else:
        newTree(nnkBracketExpr, ident"seq", inner)
  if name == "Vec" and args.len == 2:
    let inner = parameterContainerHostType(args[0], mappings,
      parameterNames, allowDependent)
    if inner.isNil:
      return nil
    return newTree(nnkBracketExpr, ident"seq", inner)
  if name == "Sig" and args.len == 2:
    let sigma = runtimeSigmaComponents(n, allowDependent)
    if sigma.first.isNil:
      return nil
    let first = parameterContainerHostType(sigma.first, mappings,
      parameterNames, allowDependent)
    let second = parameterContainerHostType(sigma.second,
      mappings, parameterNames, allowDependent)
    if first.isNil or second.isNil:
      return nil
    return newTree(nnkTupleTy,
      newIdentDefs(ident"field0", first, newEmptyNode()),
      newIdentDefs(ident"field1", second, newEmptyNode()))
  nil

proc containsDependentSigma(n: NimNode): bool =
  if n.kind in {nnkCall, nnkObjConstr} and n.len == 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Sig" and
      n[1].kind == nnkExprColonExpr and n[1].len == 2 and
      n[1][0].kind in {nnkIdent, nnkSym} and
      mentionsName(n[2], $n[1][0]):
    return true
  for child in n:
    if containsDependentSigma(child): return true

proc containsEponymPiType(n: NimNode): bool =
  if n.kind in {nnkCall, nnkObjConstr} and n.len >= 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Pi":
    return true
  if n.kind == nnkInfix and n.len == 3 and $n[0] == "->":
    return true
  for child in n:
    if containsEponymPiType(child): return true

proc runtimeSigmaFields(n: NimNode, allowDependent = false):
    seq[tuple[fieldType: NimNode, binder: string]] =
  ## Flatten a right-nested Sigma telescope. Each field binder scopes over
  ## the remaining fields, matching Eponym's right-associated pair values.
  var current = n
  while current.kind in {nnkCall, nnkObjConstr} and current.len == 3 and
      current[0].kind in {nnkIdent, nnkSym} and $current[0] == "Sig":
    let binder = current[1]
    if binder.kind == nnkExprColonExpr:
      if binder.len != 2 or binder[0].kind notin {nnkIdent, nnkSym} or
          (mentionsName(current[2], $binder[0]) and not allowDependent):
        return @[]
      result.add((binder[1], $binder[0]))
    else:
      result.add((binder, ""))
    current = current[2]
  if result.len == 0: return
  result.add((current, ""))

proc runtimeVectorComponents(n: NimNode, familyName: string):
    tuple[elementType, length: NimNode] =
  # The surface parser keeps multi-argument type applications nested as
  # `Vec (Float n)` in Nim's command AST; accept that alongside the flat
  # call/bracket forms used by generated syntax.
  if n.kind == nnkCommand and n.len == 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == familyName and
      n[1].kind == nnkCommand and n[1].len == 2:
    return (n[1][0], n[1][1])
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr} or
      n.len != 3 or
      n[0].kind != nnkIdent or $n[0] != familyName:
    return
  (n[1], n[2])

proc runtimeIndexedNatIndexAst(n: NimNode, familyName: string,
    parameterCount = 0): NimNode =
  ## The index argument of an indexed-family surface type, after any
  ## uniform Univ parameter argument (#867): `Fam[2]`, `PFam[Nat, 2]`.
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr} or
      n.len != 2 + parameterCount or
      n[0].kind notin {nnkIdent, nnkSym} or
      $n[0] != familyName:
    return nil
  n[1 + parameterCount]

proc runtimeIndexedFamilyParameterAsts(n: NimNode,
    mapping: HostRuntimeType): seq[NimNode] =
  ## The Univ parameter arguments of a parameterized family
  ## surface type (`Nat`, `Bool` in `MFam[Nat, Bool, 2]`, `Nat` in
  ## the parameterized unindexed `PTree[Nat]`), or empty when the
  ## family is parameter-free or the shape does not match.
  if mapping.runtimeIndexedFamilyParameterCount == 0: return @[]
  let expectedLen = 1 + mapping.runtimeIndexedFamilyParameterCount +
    (if mapping.runtimeIndexedFamilyHasIndex: 1 else: 0)
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr} or
      n.len != expectedLen or
      n[0].kind notin {nnkIdent, nnkSym} or
      $n[0] != mapping.eponymName:
    return @[]
  for index in 0 ..< mapping.runtimeIndexedFamilyParameterCount:
    result.add(n[1 + index])

proc indexedFamilyNodeType(mapping: HostRuntimeType, eponymType: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode =
  ## The node carrier for one indexed-family position: the declared
  ## layout, with each parameter placeholder substituted by its
  ## instantiation's host carrier for a parameterized family (#867).
  if mapping.runtimeIndexedFamilyParameterCount == 0:
    return copyNimTree(mapping.nimType)
  let parameterAsts = runtimeIndexedFamilyParameterAsts(eponymType, mapping)
  if parameterAsts.len != mapping.runtimeIndexedFamilyParameterCount:
    return nil
  var hostTypes: seq[NimNode] = @[]
  for parameterAst in parameterAsts:
    let hostType = runtimeFamilyParameterHostType(parameterAst, mappings,
      records)
    if hostType.isNil: return nil
    hostTypes.add(hostType)
  substIndexedFamilyParameters(mapping.nimType, hostTypes)

proc indexedFamilyParameterHostTypes(mapping: HostRuntimeType,
    eponymType: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): seq[NimNode] =
  ## Host carriers of a parameterized family's instantiation
  ## (#581), for substituting telescope-domain carriers.
  result = @[]
  if mapping.runtimeIndexedFamilyParameterCount == 0: return
  let parameterAsts = runtimeIndexedFamilyParameterAsts(eponymType,
    mapping)
  if parameterAsts.len != mapping.runtimeIndexedFamilyParameterCount:
    return @[]
  for parameterAst in parameterAsts:
    let hostType = runtimeFamilyParameterHostType(parameterAst,
      mappings, records)
    if hostType.isNil: return @[]
    result.add(hostType)

proc indexedFamilySurfaceShapeOk(mapping: HostRuntimeType, n: NimNode,
    indexAst: NimNode): bool =
  ## Does a surface type carry exactly the arguments the family
  ## declaration demands: parameters plus index for an indexed
  ## family, parameters alone for a parameterized unindexed
  ## family (#867), and the bare name for a parameter-free
  ## unindexed family?
  if mapping.runtimeIndexedFamilyHasIndex:
    not indexAst.isNil
  elif mapping.runtimeIndexedFamilyParameterCount > 0:
    runtimeIndexedFamilyParameterAsts(n, mapping).len ==
      mapping.runtimeIndexedFamilyParameterCount
  else:
    indexAst.isNil

proc runtimeListElementType(n: NimNode, familyName: string): NimNode =
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr} or
      n.len != 2 or
      n[0].kind != nnkIdent or $n[0] != familyName:
    return nil
  n[1]

proc runtimeOptionElementType(n: NimNode, familyName: string): NimNode =
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr, nnkBracketExpr} or
      n.len != 2 or
      n[0].kind != nnkIdent or $n[0] != familyName:
    return nil
  n[1]

proc runtimeTypeHead(n: NimNode): NimNode =
  result = n
  while result.kind in {nnkCall, nnkCommand, nnkBracketExpr} and result.len > 0:
    result = result[0]

proc runtimeHostContainerElementType(n: NimNode,
    optionContainer: bool): NimNode =
  if n.isNil or n.kind != nnkBracketExpr: return nil
  let head = runtimeTypeHead(n)
  if head.isNil or head.kind notin {nnkIdent, nnkSym}: return nil
  if optionContainer:
    if $head == "Option" and n.len == 2: return n[1]
  elif $head == "seq" and n.len == 2:
    return n[1]
  elif $head == "array" and n.len == 3:
    return n[2]
  nil

proc runtimeHostSigmaFieldType(n: NimNode, index: int): NimNode =
  if n.isNil or index < 0 or index >= 2 or
      n.kind notin {nnkTupleTy, nnkTupleConstr} or n.len != 2:
    return nil
  let field = n[index]
  if field.kind == nnkIdentDefs and field.len >= 3: return field[^2]
  field

proc runtimeScalarDomainValidationExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType], records: seq[HostRecord],
    visitedRecords: seq[string] = @[], valueType: NimNode = nil): NimNode =
  ## Emit scalar-domain checks through the built-in structural containers
  ## whose host representation is inspectable. Opaque/custom mappings remain
  ## trust boundaries unless they expose a validator of their own.
  if eponymType.isNil or value.isNil: return nil
  let head = runtimeTypeHead(eponymType)
  if head.isNil or head.kind notin {nnkIdent, nnkSym}: return nil
  let family = $head
  if family in ["Nat", "Bool"]:
    for mapping in mappings:
      if mapping.eponymName == family and mapping.isPlainIntMapping:
        if family == "Bool" and not valueType.isNil and
            valueType.repr notin ["int", "system.int"]:
          return nil
        return newCall(
          if family == "Nat": bindSym"validateRuntimeNatPayload"
          else: bindSym"validateRuntimeBoolIntPayload", value)
    return nil

  # A generic Univ parameter is mapped only by an explicit, unique carrier
  # witness. Restrict this branch to atomic type variables: a structural head
  # such as Option must first recurse through its own container mapping.
  if eponymType.kind in {nnkIdent, nnkSym} and not valueType.isNil:
    for genericMapping in mappings:
      if not isSyntheticGenericRuntimeType(genericMapping) or
          genericMapping.eponymName != family:
        continue
      var dispatch = newNimNode(nnkWhenStmt)
      var emitted = initHashSet[string]()
      for witness in mappings:
        if not witness.isRuntimeTypeWitness: continue
        let nimName = witness.nimType.repr
        if nimName.len == 0 or nimName in emitted: continue
        emitted.incl(nimName)
        let condition = newCall(newTree(nnkBracketExpr, bindSym"sameHostType",
          copyNimTree(valueType), copyNimTree(witness.nimType)))
        var matchCount = 0
        for other in mappings:
          if other.isRuntimeTypeWitness and other.nimType.repr == nimName:
            inc matchCount
        if matchCount != 1:
          dispatch.add(newTree(nnkElifBranch, condition, newStmtList(
            newTree(nnkStaticStmt, newStmtList(newCall(bindSym"doAssert",
              newLit(false), newLit("ambiguous runtimeTypeWitness mappings for Nim type '" & nimName & "'")))))))
          continue
        let nested = runtimeScalarDomainValidationExpr(witness.eponymType,
          value, mappings, records, visitedRecords, witness.nimType)
        if not nested.isNil:
          dispatch.add(newTree(nnkElifBranch, condition, newStmtList(nested)))
      if dispatch.len > 0:
        dispatch.add(newTree(nnkElse, newStmtList()))
        return dispatch

  for mapping in mappings:
    var elementType: NimNode
    var containerKind = ""
    if mapping.isRuntimeVector:
      let components = runtimeVectorComponents(eponymType,
        mapping.eponymName)
      if not components.elementType.isNil:
        elementType = components.elementType
        containerKind = "sequence"
    elif mapping.isRuntimeList:
      elementType = runtimeListElementType(eponymType,
        mapping.eponymName)
      if not elementType.isNil: containerKind = "sequence"
    elif mapping.isRuntimeOption:
      elementType = runtimeOptionElementType(eponymType,
        mapping.eponymName)
      if not elementType.isNil: containerKind = "option"
    if elementType.isNil: continue

    case containerKind
    of "sequence":
      let element = genSym(nskForVar, "nestedScalarValue")
      let hostElementType = runtimeHostContainerElementType(valueType, false)
      let childValidation = runtimeScalarDomainValidationExpr(
        elementType, element, mappings, records, visitedRecords,
        hostElementType)
      if childValidation.isNil: return nil
      return newTree(nnkForStmt, element, copyNimTree(value),
        newStmtList(childValidation))
    of "option":
      let present = newCall(bindSym"isSome", copyNimTree(value))
      let content = newCall(bindSym"get", copyNimTree(value))
      let hostElementType = runtimeHostContainerElementType(valueType, true)
      let nestedValidation = runtimeScalarDomainValidationExpr(
        elementType, content, mappings, records, visitedRecords,
        hostElementType)
      if nestedValidation.isNil: return nil
      return newTree(nnkIfStmt,
        newTree(nnkElifBranch, present, newStmtList(nestedValidation)))
    else:
      discard

  let sigma = runtimeSigmaComponents(eponymType, allowDependent = true)
  if not sigma.first.isNil:
    let firstValidation = runtimeScalarDomainValidationExpr(sigma.first,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(0)), mappings,
      records, visitedRecords, runtimeHostSigmaFieldType(valueType, 0))
    let secondValidation = runtimeScalarDomainValidationExpr(sigma.second,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(1)), mappings,
      records, visitedRecords, runtimeHostSigmaFieldType(valueType, 1))
    if firstValidation.isNil and secondValidation.isNil: return nil
    result = newStmtList()
    if not firstValidation.isNil: result.add(firstValidation)
    if not secondValidation.isNil: result.add(secondValidation)
    return

  let recordIndex = findHostRecord(records, family)
  if recordIndex >= 0:
    let record = records[recordIndex]
    if record.isVariant: return nil
    var structurallyMapped = false
    for mapping in mappings:
      if mapping.eponymName == family and not mapping.isRuntimeCodec and
          not mapping.isRuntimeVariant:
        structurallyMapped = true
        break
    if not structurallyMapped: return nil
    if family in visitedRecords:
      error("nested scalar validation does not support recursive mapped " &
        "record `" & family & "`", eponymType)
    result = newStmtList()
    let nextVisited = visitedRecords & @[family]
    for field in record.fields:
      let fieldValue = newDotExpr(copyNimTree(value), ident(field.name))
      let fieldValidation = runtimeScalarDomainValidationExpr(
        field.eponymType, fieldValue, mappings, records, nextVisited)
      if not fieldValidation.isNil: result.add(fieldValidation)
    if result.len == 0: return nil
    return
  nil

proc runtimeDirectScalarDomainValidationExpr(eponymType, value: NimNode,
    valueType: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode =
  ## Validate built-in scalar domains on value-backed typed wrappers. A
  ## standalone scalar uses the wrapper's actual Nim type; structural Sigma
  ## values use the Value-tier Bool representation (native bool), while Nat
  ## fields still need checks because their host type is int.
  if eponymType.isNil: return nil
  let head = runtimeTypeHead(eponymType)
  if not head.isNil and head.kind in {nnkIdent, nnkSym} and
      $head in ["Nat", "Bool"]:
    if valueType.isNil or valueType.kind notin {nnkIdent, nnkSym} or
        $valueType != "int":
      return nil
    return runtimeScalarDomainValidationExpr(eponymType, value, mappings,
      records)

  let sigma = runtimeSigmaComponents(eponymType, allowDependent = true)
  if sigma.first.isNil:
    return runtimeScalarDomainValidationExpr(eponymType, value, mappings,
      records, valueType = valueType)
  var valueMappings: seq[HostRuntimeType] = @[]
  for mapping in mappings:
    # Bool uses Nim bool in the value-backed wrapper even when its direct
    # representation is configured as int. The direct-repr backend validates
    # the integer form independently.
    if mapping.eponymName == "Bool" and mapping.isPlainIntMapping: continue
    valueMappings.add(mapping)
  runtimeScalarDomainValidationExpr(eponymType, value, valueMappings, records)

proc hasExplicitGenericTypeWitness(eponymType: NimNode,
    mappings: seq[HostRuntimeType]): bool =
  for mapping in mappings:
    if isSyntheticGenericRuntimeType(mapping) and
        mentionsName(eponymType, mapping.eponymName):
      for witness in mappings:
        if witness.isRuntimeTypeWitness: return true
  false

proc runtimeNatIndexPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]):
    NatIndexPlan

proc runtimeBoolFamilyIndexExpr(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode

proc runtimeSigmaOperandPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NatIndexPlan

proc runtimePayloadIndexPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NatIndexPlan

proc indexHelperSurfaceArgs(headName: string, bracketArgs: seq[NimNode],
    argNodes: seq[NimNode]):
    tuple[ok: bool, args: seq[tuple[node: NimNode, isBool: bool]]] =
  ## Value arguments of a surface defined-function index call
  ## (#581): Univ instantiations (bracket type arguments, or spine
  ## entries in the command spelling) and erased arguments drop
  ## out, leaving what the compiled representation proc takes. A
  ## binder typed by a Univ parameter takes its Nat/Bool kind from
  ## the instantiation spelling; anything else is not ok and the
  ## caller fails closed.
  result = (ok: false, args: @[])
  if headName notin indexHelperKinds: return
  let spineKinds = indexHelperKinds[headName].spineKinds
  if spineKinds.len == 0: return
  var nonUniv = 0
  for code in spineKinds:
    if code != -2: inc nonUniv
  let fullSpine = bracketArgs.len == 0 and argNodes.len == spineKinds.len
  if not fullSpine and argNodes.len != nonUniv: return
  var instantiations: seq[NimNode] = @[]
  var valueArgs: seq[tuple[node: NimNode, isBool: bool]] = @[]
  var argPos = 0
  var bracketPos = 0
  for code in spineKinds:
    if code == -2:
      if fullSpine:
        instantiations.add(argNodes[argPos])
        inc argPos
      elif bracketPos < bracketArgs.len:
        instantiations.add(bracketArgs[bracketPos])
        inc bracketPos
      else:
        instantiations.add(nil)
      continue
    let node = argNodes[argPos]
    inc argPos
    if code == -1: continue
    var isBool = code == 1
    if code >= 2:
      let univPos = block:
        var seen = -1
        var found = -1
        for i, spineCode in spineKinds:
          if spineCode == -2: inc seen
          if i == code - 2: found = seen
        found
      if univPos < 0 or univPos >= instantiations.len or
          instantiations[univPos].isNil or
          instantiations[univPos].kind notin {nnkIdent, nnkSym} or
          $instantiations[univPos] notin ["Nat", "Bool"]:
        return (ok: false, args: @[])
      isBool = $instantiations[univPos] == "Bool"
    valueArgs.add((node: node, isBool: isBool))
  result = (ok: true, args: valueArgs)

proc surfaceLamBinderName(n: NimNode): string =
  ## Binder name of a surface `lam(x: T)` node, "" outside it.
  if n.kind == nnkObjConstr and n.len == 2 and $n[0] == "lam" and
      n[1].kind == nnkExprColonExpr and
      n[1][0].kind in {nnkIdent, nnkSym}:
    return $n[1][0]
  ""

proc surfaceLamChain(n: NimNode):
    tuple[binders: seq[string], body: NimNode] =
  ## Decompose a surface `lam(k: Nat) => lam(ih: Nat) => body`
  ## chain (either associativity the parser produced).
  result = (@[], n)
  var node = n
  while node.kind == nnkInfix and node.len == 3 and $node[0] == "=>":
    let leftName = surfaceLamBinderName(node[1])
    if leftName != "":
      result.binders.add(leftName)
      node = node[2]
      continue
    if node[1].kind == nnkInfix and node[1].len == 3 and
        $node[1][0] == "=>":
      # `(lam(k) => lam(ih)) => body`: collect the left chain.
      let inner = surfaceLamChain(node[1])
      if inner.binders.len == 0: return (@[], n)
      # inner.body is the last binder node in this spelling.
      let lastName = surfaceLamBinderName(inner.body)
      if lastName == "": return (@[], n)
      result.binders.add(inner.binders)
      result.binders.add(lastName)
      node = node[2]
      continue
    break
  result.body = node

proc surfaceNatElimParts(n: NimNode):
    tuple[resultName: string, zero, stepBody, scrut: NimNode,
          stepBinders: seq[string]] =
  ## Decompose a surface `natElim` index application (#581
  ## Gate 3), mirroring the checked term decomposition in
  ## codegen. The motive is not evaluated: resultName is the
  ## constant motive's Nat/Bool, or "elim" for a dependent or
  ## defined motive, whose branches classify in the index
  ## language of the position the checker placed the fold in.
  ## resultName "" outside the shape.
  result = ("", nil, nil, nil, @[])
  if n.kind notin {nnkCall, nnkCommand} or n.len < 2: return
  var motive: NimNode = nil
  var argNodes: seq[NimNode] = @[]
  if n[0].kind == nnkBracketExpr and n[0].len == 2 and
      $n[0][0] == "natElim":
    motive = n[0][1]
    for i in 1 ..< n.len: argNodes.add(n[i])
  elif n[0].kind in {nnkIdent, nnkSym} and $n[0] == "natElim":
    proc appendArg(a: NimNode) =
      if a.kind == nnkCommand and a.len > 0:
        appendArg(a[0])
        for j in 1 ..< a.len: appendArg(a[j])
      else:
        argNodes.add(a)
    if n.kind == nnkCall:
      for i in 1 ..< n.len: argNodes.add(n[i])
    else:
      for i in 1 ..< n.len: appendArg(n[i])
    if argNodes.len == 4:
      motive = argNodes[0]
      argNodes = argNodes[1 .. ^1]
  else:
    return
  if motive.isNil or argNodes.len != 3: return
  let motiveChain = surfaceLamChain(motive)
  let resultName = if motiveChain.binders.len == 1 and
        not motiveChain.body.isNil and
        motiveChain.body.kind in {nnkIdent, nnkSym} and
        $motiveChain.body in ["Nat", "Bool"]:
      $motiveChain.body
    else:
      "elim"
  let stepChain = surfaceLamChain(argNodes[1])
  if stepChain.binders.len != 2: return
  result = (resultName, argNodes[0], stepChain.body,
    argNodes[2], stepChain.binders)

proc surfaceMentionsIdent(n: NimNode, name: string): bool =
  if n.isNil: return false
  if n.kind in {nnkIdent, nnkSym} and $n == name: return true
  for child in n:
    if surfaceMentionsIdent(child, name): return true
  false

proc surfaceElimParts(n: NimNode):
    tuple[head: string, elemIsBool: bool, zero, stepBody,
          scrut: NimNode, stepBinders: seq[string]] =
  ## Decompose a surface `optionElim`/`listElim`/`vecElim`/`eqElim`
  ## index application (#581 Gate 3), mirroring `elimIndexParts`
  ## in codegen: motive not evaluated, seq step may mention the
  ## tail value in payload position, eqElim value is its base
  ## branch.
  result = ("", false, nil, nil, nil, @[])
  if n.kind notin {nnkCall, nnkCommand} or n.len < 2: return
  var bracketArgs: seq[NimNode] = @[]
  var headName = ""
  if n[0].kind == nnkBracketExpr and n[0].len >= 2 and
      n[0][0].kind in {nnkIdent, nnkSym}:
    headName = $n[0][0]
    for i in 1 ..< n[0].len: bracketArgs.add(n[0][i])
  elif n[0].kind in {nnkIdent, nnkSym}:
    headName = $n[0]
  else:
    return
  if headName notin ["optionElim", "listElim", "vecElim", "eqElim"]:
    return
  var argNodes: seq[NimNode] = @[]
  if n.kind == nnkCall:
    for i in 1 ..< n.len: argNodes.add(n[i])
  else:
    proc appendArg(a: NimNode) =
      if a.kind == nnkCommand and a.len > 0:
        appendArg(a[0])
        for j in 1 ..< a.len: appendArg(a[j])
      else:
        argNodes.add(a)
    for i in 1 ..< n.len: appendArg(n[i])
  # Normalize to the full spine: bracket arguments first.
  let spine = bracketArgs & argNodes
  var zero, step, scrut, elemTy: NimNode
  case headName
  of "optionElim", "listElim":
    if spine.len != 5: return
    elemTy = spine[0]; zero = spine[2]; step = spine[3]
    scrut = spine[4]
  of "vecElim":
    if spine.len != 6: return
    elemTy = spine[0]; zero = spine[2]; step = spine[3]
    scrut = spine[5]
  of "eqElim":
    if spine.len != 6: return
    result = (headName, false, spine[3], nil, nil, @[])
    return
  else:
    return
  let stepChain = surfaceLamChain(step)
  let expectedBinders = case headName
    of "optionElim": 1
    of "listElim": 3
    else: 4
  if stepChain.binders.len != expectedBinders: return
  let elemBinder = if headName == "optionElim": stepChain.binders[0]
                   else: stepChain.binders[^3]
  var elemIsBool = false
  if not elemTy.isNil and elemTy.kind in {nnkIdent, nnkSym}:
    if $elemTy == "Bool":
      elemIsBool = true
    elif ($elemTy).len == 1 and
        surfaceMentionsIdent(stepChain.body, elemBinder):
      # A generic element mentioned by the step has no known
      # host carrier on the surface (the checked template is
      # the authority there).
      return
  result = (headName, elemIsBool, zero, stepChain.body, scrut,
    stepChain.binders)

proc surfaceElimStepOverrides(parts: tuple[head: string,
    elemIsBool: bool, zero, stepBody, scrut: NimNode,
    stepBinders: seq[string]]):
    tuple[overrides: seq[tuple[name: string, value: NimNode]],
      placeholderNames: seq[string]] =
  ## Fresh placeholder names per eliminator node (#581): fixed
  ## names captured an outer fold's leaves in a nested step.
  let names = freshElimPlaceholderNames(parts.head)
  case parts.head
  of "optionElim":
    (@[(name: parts.stepBinders[0], value: ident(names[0]))], names)
  of "listElim":
    (@[(name: parts.stepBinders[0], value: ident(names[0])),
      (name: parts.stepBinders[1], value: ident(names[2])),
      (name: parts.stepBinders[2], value: ident(names[1]))], names)
  of "vecElim":
    (@[(name: parts.stepBinders[0], value: ident(names[2])),
      (name: parts.stepBinders[1], value: ident(names[0])),
      (name: parts.stepBinders[2], value: ident(names[3])),
      (name: parts.stepBinders[3], value: ident(names[1]))], names)
  else:
    (@[], names)

proc runtimeBoolIndexExpr(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode =
  ## Lower the Bool subset accepted in runtime conditional Nat indices.
  if n.kind in {nnkStmtListExpr, nnkPar}:
    if n.len != 1: return nil
    return runtimeBoolIndexExpr(n[0], overrides)
  if n.kind in {nnkIdent, nnkSym}:
    if overrides.len > 0:
      for i in countdown(overrides.high, 0):
        if $n == overrides[i].name:
          let value = copyNimTree(overrides[i].value)
          # A container element in condition position is a Bool
          # element whose placeholder substitutes the canonical
          # carrier.
          if value.kind in {nnkIdent, nnkSym} and
              isElimPlaceholderName($value):
            return newTree(nnkInfix, ident"!=", value, newLit(0))
          return value
    return copyNimTree(n)
  if n.kind == nnkPrefix and n.len == 2 and $n[0] == "not":
    let operand = runtimeBoolIndexExpr(n[1], overrides)
    if operand.isNil: return nil
    return newTree(nnkPrefix, copyNimTree(n[0]), operand)
  if n.kind == nnkInfix and n.len == 3 and $n[0] in ["and", "or"]:
    let left = runtimeBoolIndexExpr(n[1], overrides)
    let right = runtimeBoolIndexExpr(n[2], overrides)
    if left.isNil or right.isNil: return nil
    return newTree(nnkInfix, copyNimTree(n[0]), left, right)
  let otherElim = surfaceElimParts(n)
  if otherElim.head == "eqElim":
    return runtimeBoolIndexExpr(otherElim.zero, overrides)
  if otherElim.head != "":
    let scrut = runtimePayloadIndexPlan(otherElim.scrut, overrides)
    let zero = runtimeBoolFamilyIndexExpr(otherElim.zero, overrides)
    let (stepOverrides, names) = surfaceElimStepOverrides(otherElim)
    let step = runtimeBoolFamilyIndexExpr(otherElim.stepBody,
      overrides & stepOverrides)
    if scrut.isNil or zero.isNil or step.isNil: return nil
    return newTree(nnkInfix, ident"!=",
      lowerNatIndexPlan(elimIndexPlan(otherElim.head,
        leafNatIndexPlan(zero), leafNatIndexPlan(step), scrut,
        otherElim.elemIsBool, names)),
      newLit(0))
  let elim = surfaceNatElimParts(n)
  if elim.resultName in ["Bool", "elim"]:
    # Eliminator-computed Bool condition (#581 Gate 3): fold in
    # the canonical carrier through the shared plan.
    let names = freshElimPlaceholderNames("natElim")
    let stepOverrides = overrides & @[
      (name: elim.stepBinders[0], value: ident(names[0])),
      (name: elim.stepBinders[1], value: ident(names[1]))]
    let zero = runtimeBoolFamilyIndexExpr(elim.zero, overrides)
    let step = runtimeBoolFamilyIndexExpr(elim.stepBody,
      stepOverrides)
    let scrut = runtimeNatIndexPlan(elim.scrut, overrides)
    if zero.isNil or step.isNil or scrut.isNil: return nil
    return newTree(nnkInfix, ident"!=",
      lowerNatIndexPlan(NatIndexPlan(kind: nipNatElim,
        elimZero: leafNatIndexPlan(zero),
        elimStep: leafNatIndexPlan(step), elimScrut: scrut,
        elimPlaceholderNames: names)),
      newLit(0))
  nil

proc runtimeNatIndexExpr(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode

proc runtimeBoolFamilyIndexExpr(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode =
  ## Lower a Bool family index (#867) to its canonical int carrier:
  ## the literal constructors, a direct Bool binder, `not`, or a
  ## `boolElim`/`ifThenElse` conditional. `ord` is the identity on
  ## an int carrier and 0/1 on a native bool, so both Bool mappings
  ## and int-valued overrides (the codec's expected index) lower
  ## through the same expression; a noncanonical int passes through
  ## a direct binder and mismatches the node's validated index,
  ## while `not`/conditional evaluation rejects it by name through
  ## the checked helpers.
  if n.kind in {nnkStmtListExpr, nnkPar}:
    if n.len != 1: return nil
    return runtimeBoolFamilyIndexExpr(n[0], overrides)
  if n.kind in {nnkIdent, nnkSym}:
    if $n == "true": return newLit(1)
    if $n == "false": return newLit(0)
    for i in countdown(overrides.high, 0):
      if $n == overrides[i].name:
        return newCall(ident"ord", copyNimTree(overrides[i].value))
    return newCall(ident"ord", copyNimTree(n))
  if n.kind == nnkPrefix and n.len == 2 and $n[0] == "not":
    let operand = runtimeBoolFamilyIndexExpr(n[1], overrides)
    if operand.isNil: return nil
    return newCall(bindSym"boolIndexNot", operand)
  if n.kind in {nnkCall, nnkCommand} and n.len >= 2 and
      (n[0].kind in {nnkIdent, nnkSym} or
       (n[0].kind == nnkBracketExpr and n[0].len >= 2 and
        n[0][0].kind in {nnkIdent, nnkSym})):
    var argNodes: seq[NimNode] = @[]
    if n.kind == nnkCall:
      for i in 1 ..< n.len: argNodes.add(n[i])
    else:
      proc appendArg(a: NimNode) =
        if a.kind == nnkCommand and a.len > 0:
          appendArg(a[0])
          for j in 1 ..< a.len:
            appendArg(a[j])
        else:
          argNodes.add(a)
      for i in 1 ..< n.len:
        appendArg(n[i])
    let headName = if n[0].kind == nnkBracketExpr: $n[0][0] else: $n[0]
    var bracketArgs: seq[NimNode] = @[]
    if n[0].kind == nnkBracketExpr:
      for i in 1 ..< n[0].len: bracketArgs.add(n[0][i])
    case headName
    of "not":
      if argNodes.len != 1: return nil
      let operand = runtimeBoolFamilyIndexExpr(argNodes[0], overrides)
      if operand.isNil: return nil
      return newCall(bindSym"boolIndexNot", operand)
    of "boolElim":
      if argNodes.len != 4: return nil
      let condition = runtimeBoolFamilyIndexExpr(argNodes[3], overrides)
      let thenIndex = runtimeBoolFamilyIndexExpr(argNodes[1], overrides)
      let elseIndex = runtimeBoolFamilyIndexExpr(argNodes[2], overrides)
      if condition.isNil or thenIndex.isNil or elseIndex.isNil:
        return nil
      return newCall(bindSym"natIndexCond", condition, thenIndex,
        elseIndex)
    of "ifThenElse":
      if argNodes.len notin {3, 4}: return nil
      let condition = runtimeBoolFamilyIndexExpr(argNodes[^3], overrides)
      let thenIndex = runtimeBoolFamilyIndexExpr(argNodes[^2], overrides)
      let elseIndex = runtimeBoolFamilyIndexExpr(argNodes[^1], overrides)
      if condition.isNil or thenIndex.isNil or elseIndex.isNil:
        return nil
      return newCall(bindSym"natIndexCond", condition, thenIndex,
        elseIndex)
    of "optionElim", "listElim", "vecElim", "eqElim":
      let elim = surfaceElimParts(n)
      if elim.head == "": return nil
      if elim.head == "eqElim":
        return runtimeBoolFamilyIndexExpr(elim.zero, overrides)
      let scrut = runtimePayloadIndexPlan(elim.scrut, overrides)
      let zero = runtimeBoolFamilyIndexExpr(elim.zero, overrides)
      let (stepOverrides, names) = surfaceElimStepOverrides(elim)
      let step = runtimeBoolFamilyIndexExpr(elim.stepBody,
        overrides & stepOverrides)
      if scrut.isNil or zero.isNil or step.isNil: return nil
      return lowerNatIndexPlan(elimIndexPlan(elim.head,
        leafNatIndexPlan(zero), leafNatIndexPlan(step), scrut,
        elim.elemIsBool, names))
    of "natElim":
      # Eliminator-computed Bool index (#581 Gate 3).
      let elim = surfaceNatElimParts(n)
      if elim.resultName notin ["Bool", "elim"]: return nil
      let names = freshElimPlaceholderNames("natElim")
      let stepOverrides = overrides & @[
        (name: elim.stepBinders[0], value: ident(names[0])),
        (name: elim.stepBinders[1], value: ident(names[1]))]
      let zero = runtimeBoolFamilyIndexExpr(elim.zero, overrides)
      let step = runtimeBoolFamilyIndexExpr(elim.stepBody,
        stepOverrides)
      let scrut = runtimeNatIndexPlan(elim.scrut, overrides)
      if zero.isNil or step.isNil or scrut.isNil: return nil
      return lowerNatIndexPlan(NatIndexPlan(kind: nipNatElim,
        elimZero: leafNatIndexPlan(zero),
        elimStep: leafNatIndexPlan(step), elimScrut: scrut,
        elimPlaceholderNames: names))
    else:
      # Bool-result defined-function index (#867): call the
      # helper's compiled representation proc, lowering each
      # argument by its recorded Nat/Bool kind and enforcing the
      # canonical carrier on the result. A nearer binder of the
      # same name shadows the definition.
      let surfaceArgs = indexHelperSurfaceArgs(headName, bracketArgs,
        argNodes)
      if headName in indexHelperReprProcs and headName in indexHelperKinds and
          indexHelperKinds[headName].resultIsBool and surfaceArgs.ok:
        for i in countdown(overrides.high, 0):
          if headName == overrides[i].name: return nil
        var call = newCall(ident(indexHelperReprProcs[headName]))
        for arg in surfaceArgs.args:
          let lowered = if arg.isBool:
              runtimeBoolFamilyIndexExpr(arg.node, overrides)
            else:
              runtimeNatIndexExpr(arg.node, overrides)
          if lowered.isNil: return nil
          call.add(definedIndexCallArgCode(indexHelperNativeBool,
            arg.isBool, lowered))
        return definedIndexCallResultCode(indexHelperNativeBool,
          true, call)
      return nil
  nil

proc runtimeSigmaOperandPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NatIndexPlan =
  ## Classify the operand of a `fst`/`snd` index projection: a Sigma
  ## binder (bound in `overrides` to the first component's host tuple),
  ## a projection chain over one, or a record field. This is how a
  ## dependent Sigma whose first component is itself a Sigma denotes
  ## its Vec length (#805): `Sig(q: Sig(Nat, Bool), Vec[T, fst q])`
  ## classifies as a projection of the leaf `q`.
  if n.kind in {nnkStmtListExpr, nnkPar}:
    if n.len != 1: return nil
    return runtimeSigmaOperandPlan(n[0], overrides)
  if n.kind in {nnkIdent, nnkSym}:
    for i in countdown(overrides.high, 0):
      if $n == overrides[i].name:
        return leafNatIndexPlan(copyNimTree(overrides[i].value))
    # An unbound root is an outer binder whose host value is in scope
    # under its own name (the same fallback as a bare Nat index
    # identifier); adapter/codec emission binds every Sigma binder it
    # crosses, so substitution applies wherever a value is generated.
    return leafNatIndexPlan(copyNimTree(n))
  if n.kind == nnkDotExpr:
    return leafNatIndexPlan(copyNimTree(n))
  if n.kind in {nnkCall, nnkCommand} and n.len == 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] in ["fst", "snd"]:
    let operand = runtimeSigmaOperandPlan(n[1], overrides)
    if operand.isNil: return nil
    return NatIndexPlan(kind: nipProject, base: operand,
      component: if $n[0] == "fst": 0 else: 1)
  nil

proc runtimePayloadIndexPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]):
    NatIndexPlan =
  ## Classify a surface payload-typed index argument / compound
  ## container scrutinee (#581 Gate 3): a denoted binder or
  ## projection, a built-in container constructor application
  ## over scalar/payload arguments (`cons[Nat](suc(zero), xs)`,
  ## `some[Nat](n)`), or a defined-function application over
  ## denoted values (`append[Nat](xs, ys)`) through the helper's
  ## compiled representation proc. Nil outside that language.
  let denoted = runtimeSigmaOperandPlan(n, overrides)
  if not denoted.isNil: return denoted
  if n.kind notin {nnkCall, nnkCommand} or n.len < 1: return nil
  var argNodes: seq[NimNode] = @[]
  if n.kind == nnkCall:
    for i in 1 ..< n.len: argNodes.add(n[i])
  else:
    proc appendArg(a: NimNode) =
      if a.kind == nnkCommand and a.len > 0:
        appendArg(a[0])
        for j in 1 ..< a.len: appendArg(a[j])
      else:
        argNodes.add(a)
    for i in 1 ..< n.len: appendArg(n[i])
  var headName = ""
  var bracketArgs: seq[NimNode] = @[]
  if n[0].kind == nnkBracketExpr and n[0].len >= 2 and
      n[0][0].kind in {nnkIdent, nnkSym}:
    headName = $n[0][0]
    for i in 1 ..< n[0].len: bracketArgs.add(n[0][i])
  elif n[0].kind in {nnkIdent, nnkSym}:
    headName = $n[0]
  else:
    return nil
  if headName in ["cons", "some", "none", "vecnil"]:
    # Element type from the bracket instantiation when spelled;
    # a command-spelling type argument drops out of the value
    # spine below.
    var elemTy: NimNode = nil
    var valueArgs = argNodes
    if bracketArgs.len >= 1:
      elemTy = bracketArgs[0]
    elif argNodes.len >= 1:
      elemTy = argNodes[0]
      valueArgs = argNodes[1 .. ^1]
    let elemIsBool = not elemTy.isNil and
      elemTy.kind in {nnkIdent, nnkSym} and $elemTy == "Bool"
    let elemIsNat = not elemTy.isNil and
      elemTy.kind in {nnkIdent, nnkSym} and $elemTy == "Nat"
    proc elemPlan(value: NimNode): NatIndexPlan =
      if elemIsBool:
        # Canonical int carrier; descriptorConstructorCode
        # converts to the site's Bool representation.
        let lowered = runtimeBoolFamilyIndexExpr(value, overrides)
        if lowered.isNil: nil else: leafNatIndexPlan(lowered)
      elif elemIsNat:
        runtimeNatIndexPlan(value, overrides)
      else:
        runtimePayloadIndexPlan(value, overrides)
    var ctorExpr = RuntimeNatIndexExpr(kind: rnieConstructor,
      ctorName: if headName == "vecnil": "nil" else: headName,
      ctorElemIsBool: elemIsBool,
      ctorElemIsPayload: not elemIsNat and not elemIsBool)
    var argCodes: seq[NimNode] = @[]
    case headName
    of "cons":
      # List cons[Nat](x, xs) / Vec cons[Nat, n](x, xs): the
      # bracket length is not a value argument.
      if valueArgs.len != 2: return nil
      ctorExpr.ctorFamilyName = if bracketArgs.len >= 2: "Vec"
        else: "List"
      let elem = elemPlan(valueArgs[0])
      let tail = runtimePayloadIndexPlan(valueArgs[1], overrides)
      if elem.isNil or tail.isNil: return nil
      argCodes = @[lowerNatIndexPlan(elem), lowerNatIndexPlan(tail)]
    of "some":
      if valueArgs.len != 1: return nil
      ctorExpr.ctorFamilyName = "Option"
      let elem = elemPlan(valueArgs[0])
      if elem.isNil: return nil
      argCodes = @[lowerNatIndexPlan(elem)]
    of "none":
      if valueArgs.len != 0 or ctorExpr.ctorElemIsPayload:
        return nil
      ctorExpr.ctorFamilyName = "Option"
    of "vecnil":
      if valueArgs.len != 0: return nil
      ctorExpr.ctorFamilyName = "Vec"
    else:
      return nil
    let built = descriptorConstructorCode(ctorExpr, argCodes,
      indexHelperNativeBool)
    if built.isNil: return nil
    return leafNatIndexPlan(built)
  if headName in indexHelperReprProcs:
    for i in countdown(overrides.high, 0):
      if headName == overrides[i].name: return nil
    var plan = NatIndexPlan(kind: nipCall,
      callee: indexHelperReprProcs[headName])
    let surfaceArgs = indexHelperSurfaceArgs(headName, bracketArgs,
      argNodes)
    if surfaceArgs.ok:
      for arg in surfaceArgs.args:
        if arg.isBool:
          let lowered = runtimeBoolFamilyIndexExpr(arg.node,
            overrides)
          if lowered.isNil: return nil
          plan.args.add(leafNatIndexPlan(definedIndexCallArgCode(
            indexHelperNativeBool, true, lowered)))
          continue
        var argPlan = runtimePayloadIndexPlan(arg.node, overrides)
        if argPlan.isNil:
          argPlan = runtimeNatIndexPlan(arg.node, overrides)
        if argPlan.isNil: return nil
        plan.args.add(argPlan)
      return plan
    return nil
  nil

proc runtimeNatIndexPlan(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]):
    NatIndexPlan =
  ## Classify a surface Nat index expression into the shared
  ## `NatIndexPlan` (#805 consolidation), substituting nearer
  ## Sigma/record binders as ordinary Nim operands. This is the typed
  ## analysis's half of the one index language: the direct analysis
  ## classifies the checked term (`classifyTermNatIndex` in
  ## codegen.nim) and both lower through `lowerNatIndexPlan`, so the
  ## boundaries cannot drift apart shape by shape. Parenthesized
  ## indices classify through their contents, matching the checked
  ## term, which has no parenthesis node — `Vec[Nat, (n)]` previously
  ## elaborated and direct-compiled while this analysis rejected it.
  ## Nil is the fail-closed signal for a shape outside the language.
  if n.kind in {nnkStmtListExpr, nnkPar}:
    if n.len != 1: return nil
    return runtimeNatIndexPlan(n[0], overrides)
  if n.kind in {nnkCall, nnkCommand} and n.len == 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] in ["fst", "snd"]:
    # Nat leaf projected from a Sigma first component (#805).
    let operand = runtimeSigmaOperandPlan(n[1], overrides)
    if operand.isNil: return nil
    return NatIndexPlan(kind: nipProject, base: operand,
      component: if $n[0] == "fst": 0 else: 1)
  if n.kind in {nnkIdent, nnkSym}:
    if overrides.len > 0:
      for i in countdown(overrides.high, 0):
        if $n == overrides[i].name:
          return leafNatIndexPlan(copyNimTree(overrides[i].value))
    if $n == "zero": return litNatIndexPlan(0)
    return leafNatIndexPlan(copyNimTree(n))
  if n.kind == nnkDotExpr:
    return leafNatIndexPlan(copyNimTree(n))
  if n.kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
                nnkInt64Lit}:
    if n.intVal < 0: return nil
    return litNatIndexPlan(int(n.intVal))
  if n.kind in {nnkIfExpr, nnkIfStmt}:
    var branches: seq[tuple[condition: NimNode, value: NatIndexPlan]] = @[]
    var elseBranch: NimNode = nil
    for branch in n:
      case branch.kind
      of nnkElifExpr, nnkElifBranch:
        if branch.len != 2: return nil
        let condition = runtimeBoolIndexExpr(branch[0], overrides)
        if condition.isNil: return nil
        var valueNode = branch[1]
        if valueNode.kind == nnkStmtList:
          if valueNode.len != 1: return nil
          valueNode = valueNode[0]
        let value = runtimeNatIndexPlan(valueNode, overrides)
        if value.isNil: return nil
        branches.add((condition, value))
      of nnkElseExpr, nnkElse:
        if branch.len != 1: return nil
        elseBranch = branch[0]
      else:
        return nil
    if branches.len == 0 or elseBranch.isNil: return nil
    if elseBranch.kind == nnkStmtList:
      if elseBranch.len != 1: return nil
      elseBranch = elseBranch[0]
    result = runtimeNatIndexPlan(elseBranch, overrides)
    if result.isNil: return nil
    for i in countdown(branches.high, 0):
      result = NatIndexPlan(kind: nipIf, condition: branches[i].condition,
        thenPlan: branches[i].value, elsePlan: result)
    return
  if n.kind in {nnkCall, nnkCommand} and n.len >= 2 and
      (n[0].kind in {nnkIdent, nnkSym} or
       (n[0].kind == nnkBracketExpr and n[0].len >= 2 and
        n[0][0].kind in {nnkIdent, nnkSym})):
    # One application spine for both spellings: `add(n, m)` is
    # nnkCall, `(add n m)` is nnkCommand with the arguments nested in
    # child Command nodes, flattened exactly as `nimCommandToEponym`
    # flattens them for the elaborator. Classifying only the call
    # spelling left the parenthesized command index elaborated and
    # direct-compiled but rejected here.
    var argNodes: seq[NimNode] = @[]
    if n.kind == nnkCall:
      for i in 1 ..< n.len: argNodes.add(n[i])
    else:
      proc appendArg(a: NimNode) =
        if a.kind == nnkCommand and a.len > 0:
          appendArg(a[0])
          for j in 1 ..< a.len:
            appendArg(a[j])
        else:
          argNodes.add(a)
      for i in 1 ..< n.len:
        appendArg(n[i])
    let headName = if n[0].kind == nnkBracketExpr: $n[0][0] else: $n[0]
    var bracketArgs: seq[NimNode] = @[]
    if n[0].kind == nnkBracketExpr:
      for i in 1 ..< n[0].len: bracketArgs.add(n[0][i])
    case headName
    of "optionElim", "listElim", "vecElim", "eqElim":
      # Eliminator-computed length over a denoted container
      # (#581 Gate 3): branches classify in the index language,
      # the scrutinee denotes a value the boundary already holds.
      let elim = surfaceElimParts(n)
      if elim.head == "": return nil
      if elim.head == "eqElim":
        return runtimeNatIndexPlan(elim.zero, overrides)
      let scrut = runtimePayloadIndexPlan(elim.scrut, overrides)
      let zero = runtimeNatIndexPlan(elim.zero, overrides)
      let (stepOverrides, names) = surfaceElimStepOverrides(elim)
      let step = runtimeNatIndexPlan(elim.stepBody,
        overrides & stepOverrides)
      if scrut.isNil or zero.isNil or step.isNil: return nil
      return elimIndexPlan(elim.head, zero, step, scrut,
        elim.elemIsBool, names)
    of "natElim":
      # Eliminator-computed length (#581 Gate 3): step classified
      # with predecessor/induction-hypothesis placeholder
      # overrides; the motive is not evaluated.
      let elim = surfaceNatElimParts(n)
      if elim.resultName notin ["Nat", "elim"]: return nil
      let names = freshElimPlaceholderNames("natElim")
      let stepOverrides = overrides & @[
        (name: elim.stepBinders[0], value: ident(names[0])),
        (name: elim.stepBinders[1], value: ident(names[1]))]
      let zero = runtimeNatIndexPlan(elim.zero, overrides)
      let step = runtimeNatIndexPlan(elim.stepBody, stepOverrides)
      let scrut = runtimeNatIndexPlan(elim.scrut, overrides)
      if zero.isNil or step.isNil or scrut.isNil: return nil
      return NatIndexPlan(kind: nipNatElim, elimZero: zero,
        elimStep: step, elimScrut: scrut,
        elimPlaceholderNames: names)
    of "boolElim":
      # Conditional length over a denoted Bool binder (#805):
      # `boolElim(motive, then, else, cond)` classifies as the same
      # conditional plan the surface `if` index form admits. The
      # direct boundary compiles the eliminator term itself; without
      # this the typed wrapper rejected a shape the direct entry
      # admitted.
      if argNodes.len != 4: return nil
      let condition = runtimeBoolIndexExpr(argNodes[3], overrides)
      if condition.isNil: return nil
      let thenValue = runtimeNatIndexPlan(argNodes[1], overrides)
      let elseValue = runtimeNatIndexPlan(argNodes[2], overrides)
      if thenValue.isNil or elseValue.isNil: return nil
      return NatIndexPlan(kind: nipIf, condition: condition,
        thenPlan: thenValue, elsePlan: elseValue)
    of "suc":
      if argNodes.len != 1: return nil
      let index = runtimeNatIndexPlan(argNodes[0], overrides)
      if index.isNil: return nil
      return NatIndexPlan(kind: nipSucc, operand: index)
    of "add", "mul", "natMin":
      if argNodes.len != 2: return nil
      let left = runtimeNatIndexPlan(argNodes[0], overrides)
      let right = runtimeNatIndexPlan(argNodes[1], overrides)
      if left.isNil or right.isNil: return nil
      if $n[0] == "add":
        return NatIndexPlan(kind: nipAdd, left: left, right: right)
      if $n[0] == "mul":
        return NatIndexPlan(kind: nipMul, left: left, right: right)
      return NatIndexPlan(kind: nipMin, left: left, right: right)
    of "ifThenElse":
      # Conditional length spelled through the library conditional
      # (#867): same conditional plan as the `boolElim` form. The
      # implicit type argument may appear in the surface spine.
      if argNodes.len notin {3, 4}: return nil
      let condition = runtimeBoolIndexExpr(argNodes[^3], overrides)
      if condition.isNil: return nil
      let thenValue = runtimeNatIndexPlan(argNodes[^2], overrides)
      let elseValue = runtimeNatIndexPlan(argNodes[^1], overrides)
      if thenValue.isNil or elseValue.isNil: return nil
      return NatIndexPlan(kind: nipIf, condition: condition,
        thenPlan: thenValue, elsePlan: elseValue)
    else:
      # Defined-function index (#805): `double(n)` denotes a call to
      # the helper's compiled representation proc, matching the
      # direct boundary, which compiles the index term. Only helpers
      # registered for this block classify; anything else stays
      # fail-closed. A nearer binder of the same name shadows the
      # definition, so it never classifies through the table.
      if headName in indexHelperReprProcs:
        for i in countdown(overrides.high, 0):
          if headName == overrides[i].name: return nil
        var plan = NatIndexPlan(kind: nipCall,
          callee: indexHelperReprProcs[headName])
        # Bool-argument defined function (#867, `toNat(b)`): the
        # argument lowers in the Bool language to the canonical
        # carrier the repr proc takes. A generic helper's Univ
        # instantiations and erased arguments are not value
        # arguments (#581); its compiled proc's retained parameters
        # are inferred from the value arguments.
        let surfaceArgs = indexHelperSurfaceArgs(headName, bracketArgs,
          argNodes)
        if surfaceArgs.ok:
          for arg in surfaceArgs.args:
            if arg.isBool:
              let lowered = runtimeBoolFamilyIndexExpr(arg.node,
                overrides)
              if lowered.isNil: return nil
              plan.args.add(leafNatIndexPlan(definedIndexCallArgCode(
                indexHelperNativeBool, true, lowered)))
              continue
            var argPlan = runtimeNatIndexPlan(arg.node, overrides)
            if argPlan.isNil:
              # Payload compound argument (#581 Gate 3):
              # `length[Nat](cons[Nat](suc(zero), xs))`.
              argPlan = runtimePayloadIndexPlan(arg.node, overrides)
            if argPlan.isNil: return nil
            plan.args.add(argPlan)
          return plan
        if headName in indexHelperKinds: return nil
        for argNode in argNodes:
          let arg = runtimeNatIndexPlan(argNode, overrides)
          if arg.isNil: return nil
          plan.args.add(arg)
        return plan
  nil

proc runtimeNatIndexExpr(n: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode =
  ## Lower a supported Nat index expression to checked Nim int
  ## arithmetic: classify the surface AST into the shared
  ## `NatIndexPlan` and lower it with the one lowering both
  ## boundaries use.
  lowerNatIndexPlan(runtimeNatIndexPlan(n, overrides))

proc wrapperPayloadValidationCode(info: WrapperLayerInfo,
    node: NimNode, ctorIndex: int,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode

proc externalContainerLeafGuardCode(externalName: string,
    elem, expected: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode
  ## Forward: defined below the guard it recurses through;
  ## validates one container-of-other-family leaf (#581) at
  ## its descriptor expected index.

proc runtimeIndexedFamilyGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode
  ## Forward: defined below; the standalone wrapper guard
  ## validates member-container leaves through it (#581).

proc descriptorStoredIndexCode(mapping: HostRuntimeType,
    mappings: seq[HostRuntimeType], node: NimNode,
    expr: RuntimeNatIndexExpr,
    sigmaLeafPosition = -1, sigmaLeafValue: NimNode = nil,
    ctorIndex = -1): NimNode =
  ## The Sigma binder leaf of a nested container payload
  ## (#581) reads the stored other component instead of a
  ## scalar argument. A payload leaf (#581) reads the stored
  ## payload field of constructor `ctorIndex`.
  case expr.kind
  of rnieLiteral:
    newLit(expr.literal)
  of rnieArgument:
    if expr.argumentPosition == sigmaLeafPosition:
      if sigmaLeafValue.isNil: return nil
      return copyNimTree(sigmaLeafValue)
    newCall(bindSym"runtimeIndexedFamilyNatArgument", node,
      newLit(expr.argumentPosition))
  of rniePayloadArgument:
    if ctorIndex < 0: return nil
    let fieldIndex = mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
      .find(expr.argumentPosition)
    if fieldIndex < 0: return nil
    newDotExpr(wrapperPayloadBranchCode(node, ctorIndex,
      mapping.runtimeIndexedFamilyConstructorNames.len),
      ident("field" & $fieldIndex))
  of rnieSuc, rnieNot:
    if expr.operand.isNil: return nil
    let operand = descriptorStoredIndexCode(mapping, mappings, node, expr.operand[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if operand.isNil: return nil
    if expr.kind == rnieSuc:
      newCall(bindSym"natIndexSucc", operand)
    else:
      newCall(bindSym"boolIndexNot", operand)
  of rnieAdd, rnieMul, rnieMin:
    if expr.left.isNil or expr.right.isNil: return nil
    let left = descriptorStoredIndexCode(mapping, mappings, node, expr.left[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let right = descriptorStoredIndexCode(mapping, mappings, node, expr.right[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if left.isNil or right.isNil: return nil
    if expr.kind == rnieAdd:
      newCall(bindSym"natIndexAdd", left, right)
    elif expr.kind == rnieMul:
      newCall(bindSym"natIndexMul", left, right)
    else:
      newCall(bindSym"natIndexMin", left, right)
  of rnieIf:
    if expr.condition.isNil or expr.thenIndex.isNil or
        expr.elseIndex.isNil: return nil
    let condition = descriptorStoredIndexCode(mapping, mappings, node, expr.condition[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let thenIndex = descriptorStoredIndexCode(mapping, mappings, node, expr.thenIndex[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let elseIndex = descriptorStoredIndexCode(mapping, mappings, node, expr.elseIndex[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if condition.isNil or thenIndex.isNil or elseIndex.isNil:
      return nil
    newCall(bindSym"natIndexCond", condition, thenIndex, elseIndex)
  of rnieCall:
    # Defined-function index (#867): the callee's compiled
    # representation proc, seeded from the descriptor into the
    # block closure; absent it the guard cannot be threaded.
    if expr.calleeName notin indexHelperReprProcs: return nil
    var call = newCall(ident(indexHelperReprProcs[expr.calleeName]))
    for i, arg in expr.callArgs:
      if arg.isNil: return nil
      let argCode = descriptorStoredIndexCode(mapping, mappings, node, arg[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
      if argCode.isNil: return nil
      call.add(definedIndexCallArgCode(
        hasNativeBoolMapping(mappings),
        i < expr.callArgIsBool.len and expr.callArgIsBool[i],
        argCode))
    definedIndexCallResultCode(hasNativeBoolMapping(mappings),
      expr.callResultIsBool, call, expr.callResultIsPayload)
  of rnieConstructor:
    var argCodes: seq[NimNode] = @[]
    for arg in expr.ctorArgs:
      if arg.isNil: return nil
      let argCode = descriptorStoredIndexCode(mapping, mappings, node, arg[],
        sigmaLeafPosition, sigmaLeafValue, ctorIndex)
      if argCode.isNil: return nil
      argCodes.add(argCode)
    descriptorConstructorCode(expr, argCodes,
      hasNativeBoolMapping(mappings))
  of rniePlaceholder:
    ident(expr.placeholderName)
  of rnieElim:
    if expr.elimZero.isNil: return nil
    let zero = descriptorStoredIndexCode(mapping, mappings, node, expr.elimZero[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if zero.isNil: return nil
    if expr.elimHead == "eqElim": return zero
    if expr.elimStep.isNil or expr.elimScrut.isNil: return nil
    let step = descriptorStoredIndexCode(mapping, mappings, node, expr.elimStep[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let scrut = descriptorStoredIndexCode(mapping, mappings, node, expr.elimScrut[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if step.isNil or scrut.isNil: return nil
    descriptorElimCode(expr, zero, step, scrut)


proc runtimeIndexedNatGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord],
    overrides: seq[tuple[name: string, value: NimNode]],
    validateChildren = true): NimNode =
  let head = runtimeTypeHead(eponymType)
  if head.isNil or head.kind notin {nnkIdent, nnkSym}: return nil
  for mapping in mappings:
    if (not mapping.isRuntimeIndexedNat and
        not mapping.isRuntimeIndexedFamily) or mapping.eponymName != $head:
      continue
    let indexAst = runtimeIndexedNatIndexAst(eponymType, mapping.eponymName,
      mapping.runtimeIndexedFamilyParameterCount)
    if mapping.isRuntimeIndexedFamily and
        not mapping.runtimeIndexedFamilyHasIndex:
      if not indexAst.isNil: return nil
    elif indexAst.isNil:
      return nil
    let expected = if mapping.isRuntimeIndexedFamily and
        not mapping.runtimeIndexedFamilyHasIndex: newLit(0)
      elif mapping.isRuntimeIndexedFamily and
          mapping.runtimeIndexedFamilyIndexIsBool:
        runtimeBoolFamilyIndexExpr(indexAst, overrides)
      else: runtimeNatIndexExpr(indexAst, overrides)
    if expected.isNil: return nil
    if mapping.isRuntimeIndexedFamily:
      proc intArray(values: seq[int]): NimNode =
        ## Descriptor tables as array literals, not seqs: the
        ## shallow validator takes openArray, and a seq literal
        ## would heap-allocate the table on every node of every
        ## validation walk (Gate 4: ~280 ns/node, mostly this).
        result = newNimNode(nnkBracket)
        for item in values: result.add(newLit(item))
      proc payloadBranch(node: NimNode, ctorIndex,
          constructorCount: int): NimNode =
        result = newCall(bindSym"runtimeIndexedFamilyPayload", node)
        for _ in 0 ..< ctorIndex:
          result = newDotExpr(result, ident"b")
        if ctorIndex < constructorCount - 1:
          result = newDotExpr(result, ident"a")
      let storedPayloadPositions =
        mapping.runtimeIndexedFamilyPayloadArgumentPositions
      let storedConstructorCount =
        mapping.runtimeIndexedFamilyConstructorNames.len
      let mappingCopy = mapping
      proc storedIndex(node: NimNode, expr: RuntimeNatIndexExpr,
          sigmaLeafPosition = -1, sigmaLeafValue: NimNode = nil,
          ctorIndex = -1): NimNode =
        descriptorStoredIndexCode(mappingCopy, mappings, node, expr,
          sigmaLeafPosition, sigmaLeafValue, ctorIndex)
      let fixedIndices = intArray(mapping.runtimeIndexedFamilyFixedIndices)
      var childCounts: seq[int] = @[]
      for positions in mapping.runtimeIndexedFamilyRecursiveArgumentPositions:
        childCounts.add(positions.len)
      let childCountsAst = intArray(childCounts)
      var childFamilyTags: seq[int] = @[]
      for families in mapping.runtimeIndexedFamilyRecursiveArgumentFamilies:
        for childIndex in 0 ..< mapping.runtimeIndexedFamilyMaxChildren:
          childFamilyTags.add(if childIndex < families.len:
            families[childIndex] else: -1)
      let childFamilyTagsAst = intArray(childFamilyTags)
      let familyTagsAst = intArray(
        mapping.runtimeIndexedFamilyConstructorFamilyTags)
      let validateName = genSym(nskProc, "validateIndexedFamilyBoundary")
      let nodeSym = genSym(nskParam, "indexedFamilyBoundaryNode")
      let expectedSym = genSym(nskParam, "indexedFamilyBoundaryIndex")
      let expectedFamilySym = genSym(nskParam,
        "indexedFamilyBoundaryFamily")
      var body = if mapping.isRuntimeIndexedFamilyGroup:
        newStmtList(newCall(
          bindSym"validateRuntimeIndexedFamilyGroupValueShallow", nodeSym,
          expectedFamilySym, expectedSym, familyTagsAst, fixedIndices,
          childCountsAst, childFamilyTagsAst))
      else:
        newStmtList(newCall(
          bindSym"validateRuntimeIndexedFamilyValueShallow", nodeSym,
          expectedSym, fixedIndices, childCountsAst))
      let guardNodeType = indexedFamilyNodeType(mapping, eponymType,
        mappings, records)
      if guardNodeType.isNil: return nil
      var guardMappingRef: ref HostRuntimeType
      var dispatch = newNimNode(nnkCaseStmt)
      dispatch.add(newCall(bindSym"runtimeIndexedFamilyConstructor", nodeSym))
      for ctorIndex in 0 ..< mapping.runtimeIndexedFamilyConstructorNames.len:
        var branch = newStmtList()
        let descriptorResultIndex = storedIndex(nodeSym,
          mapping.runtimeIndexedFamilyResultIndices[ctorIndex],
          ctorIndex = ctorIndex)
        if descriptorResultIndex.isNil: return nil
        let wrongResultIndex = newTree(nnkInfix, ident"!=",
          newCall(bindSym"runtimeIndexedFamilyIndex", nodeSym),
          descriptorResultIndex)
        branch.add(newTree(nnkIfStmt,
          newTree(nnkElifBranch, wrongResultIndex, newStmtList(
            newTree(nnkRaiseStmt, newCall(bindSym"newException",
              ident"ValueError", newLit(
                "runtime indexed-family result index does not match its descriptor")))))))
        let payload = payloadBranch(nodeSym, ctorIndex,
          mapping.runtimeIndexedFamilyConstructorNames.len)
        # Nat/Bool-as-int values are host-mutable after construction. Check
        # scalar domains through supported containers as part of this same
        # external-boundary walk; opaque/custom payloads stay trusted.
        for fieldIndex, fieldType in
            mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex]:
          let field = newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
          # Higher-order payload (#581): a stored closure has no
          # scalar domain to walk; its produced value is
          # validated per invocation at read sites. A nil
          # closure has no invocation, so it rejects here.
          if fieldIndex in
              mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
                ctorIndex]:
            branch.add(hoPayloadNilCheckCode(field))
            continue
          let instantiatedFieldType =
            if mapping.runtimeIndexedFamilyParameterCount > 0:
              substIndexedFamilyParameterNames(fieldType,
                mapping.runtimeIndexedFamilyParameterNames,
                runtimeIndexedFamilyParameterAsts(eponymType, mapping))
            else: fieldType
          let containerIx = mapping
            .runtimeIndexedFamilyContainerPayloadFieldIndices[
              ctorIndex].find(fieldIndex)
          if containerIx >= 0:
            # Nested container payload (#581): storage is an
            # erased element sequence, not the surface container,
            # so the surface scalar walk does not apply. A Sigma
            # field's other component keeps its scalar-domain
            # check; elements validate in the container walk
            # below.
            let containerKind = mapping
              .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
                containerIx]
            if containerKind in {containerPayloadSigmaSecond,
                containerPayloadSigmaFirst}:
              let sigma = runtimeSigmaComponents(
                instantiatedFieldType, allowDependent = true)
              if not sigma.first.isNil:
                let memberFirst = containerKind ==
                  containerPayloadSigmaFirst
                let otherAst = if memberFirst: sigma.second
                  else: sigma.first
                let otherValue = newTree(nnkBracketExpr,
                  copyNimTree(field), newLit(if memberFirst: 1 else: 0))
                let otherValidation =
                  runtimeScalarDomainValidationExpr(otherAst,
                    otherValue, mappings, records)
                if not otherValidation.isNil:
                  branch.add(otherValidation)
            continue
          let scalarValidation = runtimeScalarDomainValidationExpr(
            instantiatedFieldType, field, mappings, records)
          if not scalarValidation.isNil:
            branch.add(scalarValidation)
          # Standalone wrapper boundary (#581 dependent
          # Sigma): a member/member-container payload field
          # (`Sig(m: Nat, Vec A m)` at `Wrap (Tree n)`) is
          # not a container payload and no chain walk runs
          # here, so this guard owns its Vec length /
          # canonical obligation and its leaves at the
          # instantiated parameter type.
          if mapping.runtimeIndexedFamilyParameterCount > 0 and
              (nimNodeMentionsName(fieldType, "Vec") or
                containsDependentSigma(instantiatedFieldType)):
            if guardMappingRef.isNil:
              guardMappingRef = new HostRuntimeType
              guardMappingRef[] = mapping
            for memberPos in 0 ..<
                mapping.runtimeIndexedFamilyParameterNames.len:
              let shape = wrapperFieldShape(guardMappingRef,
                ctorIndex, fieldIndex, memberPos)
              if shape.kind notin ["member",
                  "memberContainer"]:
                continue
              if shape.kind == "memberContainer":
                let check = wrapperMemberContainerCheckCode(
                  shape, field, guardMappingRef, ctorIndex,
                  nodeSym, hasNativeBoolMapping(mappings))
                if check.isNil: return nil
                branch.add(check)
              var fieldOverrides = overrides
              for position, binderName in
                  mapping.runtimeIndexedFamilyNatArgumentBinderNames[
                    ctorIndex]:
                if binderName.len == 0: continue
                if position ==
                    mapping.runtimeIndexedFamilyIndexArgumentPositions[
                      ctorIndex]:
                  fieldOverrides.add((binderName, newCall(
                    bindSym"runtimeIndexedFamilyIndex", nodeSym)))
                elif position in
                    mapping.runtimeIndexedFamilyNatArgumentPositions[
                      ctorIndex]:
                  fieldOverrides.add((binderName, newCall(
                    bindSym"runtimeIndexedFamilyNatArgument",
                    nodeSym, newLit(position))))
              # Leaf validation only for the dependent-Sigma
              # shape this slice admits: embedding the leaf
              # family's validator in every wrapper guard
              # would blow the macro VM budget of blocks that
              # merely construct wrapper values, and other
              # member shapes keep their existing boundary.
              if containsDependentSigma(instantiatedFieldType):
                let leafGuard = runtimeIndexedFamilyGuardExpr(
                  instantiatedFieldType, field, mappings, records,
                  fieldOverrides)
                if not leafGuard.isNil:
                  branch.add(leafGuard)
              break
        let payloadPositions =
          mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
        for position in mapping.runtimeIndexedFamilyVectorPayloadArguments[
            ctorIndex]:
          let fieldIndex = payloadPositions.find(position)
          if fieldIndex < 0:
            return nil
          let field = newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
          let wrongLength = newTree(nnkInfix, ident"!=",
            newDotExpr(field, ident"len"), storedIndex(nodeSym,
              mapping.runtimeIndexedFamilyVectorPayloadIndices[ctorIndex][
                mapping.runtimeIndexedFamilyVectorPayloadArguments[
                  ctorIndex].find(position)], ctorIndex = ctorIndex))
          branch.add(newTree(nnkIfStmt,
            newTree(nnkElifBranch, wrongLength, newStmtList(
              newTree(nnkRaiseStmt, newCall(bindSym"newException",
                ident"ValueError", newLit(
                  "runtime indexed-family Vec payload length does not match its index")))))))
        for matrixIx, position in
            mapping.runtimeIndexedFamilyMatrixPayloadArguments[ctorIndex]:
          let fieldIndex = payloadPositions.find(position)
          if fieldIndex < 0: return nil
          let field = newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
          let dims = mapping.runtimeIndexedFamilyMatrixPayloadIndices[
            ctorIndex][matrixIx]
          let rows = storedIndex(nodeSym, dims[0], ctorIndex = ctorIndex)
          let columns = storedIndex(nodeSym, dims[1],
            ctorIndex = ctorIndex)
          let mismatch = newTree(nnkPrefix, ident"not",
            newCall(bindSym"runtimeMatrixDimensionsMatch", field,
              rows, columns))
          branch.add(newTree(nnkIfStmt,
            newTree(nnkElifBranch, mismatch, newStmtList(
              newTree(nnkRaiseStmt, newCall(bindSym"newException",
                ident"ValueError", newLit(
                  "runtime indexed-family Mat payload dimensions do not match its indices")))))))
        if validateChildren:
          # External family payloads (#867): a payload field whose
          # type is another declared family -- indexed, unindexed,
          # or parameterized either way, concretely instantiated
          # included -- is a node the boundary must validate, not
          # trust. Recurse through that family's own guard with
          # this constructor's stored scalar binders as the index
          # overrides. A payload family mapped by codec/opaque
          # carrier keeps its own trust boundary.
          for externalIx, fieldIndex in
              mapping.runtimeIndexedFamilyExternalPayloadFieldIndices[
                ctorIndex]:
            let familyName =
              mapping.runtimeIndexedFamilyExternalPayloadFamilies[
                ctorIndex][externalIx]
            var childIsIndexedFamily = false
            for candidate in mappings:
              if candidate.eponymName == familyName and
                  candidate.isRuntimeIndexedFamily:
                childIsIndexedFamily = true
                break
            if not childIsIndexedFamily: continue
            if fieldIndex < 0: return nil
            let fieldType =
              mapping.runtimeIndexedFamilyPayloadEponymTypes[
                ctorIndex][fieldIndex]
            let instantiatedFieldType =
              if mapping.runtimeIndexedFamilyParameterCount > 0:
                substIndexedFamilyParameterNames(fieldType,
                  mapping.runtimeIndexedFamilyParameterNames,
                  runtimeIndexedFamilyParameterAsts(eponymType, mapping))
              else: fieldType
            var fieldOverrides = overrides
            for position, binderName in
                mapping.runtimeIndexedFamilyNatArgumentBinderNames[
                  ctorIndex]:
              if binderName.len == 0: continue
              if position ==
                  mapping.runtimeIndexedFamilyIndexArgumentPositions[
                    ctorIndex]:
                fieldOverrides.add((binderName, newCall(
                  bindSym"runtimeIndexedFamilyIndex", nodeSym)))
              elif position in
                  mapping.runtimeIndexedFamilyNatArgumentPositions[
                    ctorIndex]:
                fieldOverrides.add((binderName, newCall(
                  bindSym"runtimeIndexedFamilyNatArgument", nodeSym,
                  newLit(position))))
            let field = newDotExpr(copyNimTree(payload),
              ident("field" & $fieldIndex))
            let childGuard = runtimeIndexedNatGuardExpr(
              instantiatedFieldType, field, mappings, records,
              fieldOverrides)
            if childGuard.isNil: return nil
            branch.add(childGuard)
        if validateChildren:
          # Nested container payloads (#581): walk the erased
          # element sequence, validating each element node at the
          # descriptor expected index (the Sigma binder leaf reads
          # the stored other component). A forged count, nil
          # element, wrong family, or wrong index rejects here.
          for containerIx, fieldIndex in mapping
              .runtimeIndexedFamilyContainerPayloadFieldIndices[
                ctorIndex]:
            if fieldIndex < 0: return nil
            let containerKind = mapping
              .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
                containerIx]
            let field = newDotExpr(copyNimTree(payload),
              ident("field" & $fieldIndex))
            let chain = containerPayloadChainOf(mapping, ctorIndex,
              containerIx)
            let hoTele = containerPayloadHoTeleOf(mapping,
              ctorIndex, containerIx)
            let externalName = if mapping
                  .runtimeIndexedFamilyContainerPayloadWrapperNames
                  .len == 0: ""
              else: containerPayloadExternalNameOf(
                unsafeAddr mapping, ctorIndex, containerIx)
            if externalName.len > 0 and hoTele.len > 0:
              # Container-of-higher-order leaf returning the
              # other family does not admit (declaration gate);
              # fail closed if a stale mapping reaches here.
              return nil
            if hoTele.len > 0:
              # Container-of-higher-order leaf (#581): only the
              # stored closure's shape validates here; the
              # produced node validates per invocation.
              let chainVecLengths =
                containerPayloadChainVecLengthsOf(mapping,
                  ctorIndex, containerIx)
              let oneLevelVecLength = mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ctorIndex][containerIx]
              branch.add(containerPayloadValidateChainCode(
                if chain.len > 0: chain else: @[containerKind],
                if chain.len > 0:
                  containerPayloadChainOtherKindsOf(mapping,
                    ctorIndex, containerIx)
                else: @[mapping
                  .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
                    ctorIndex][containerIx]],
                field, hasNativeBoolMapping(mappings),
                proc(layer: int): NimNode =
                  if layer < chainVecLengths.len:
                    storedIndex(nodeSym, chainVecLengths[layer],
                      ctorIndex = ctorIndex)
                  elif containerKind == containerPayloadVec:
                    storedIndex(nodeSym, oneLevelVecLength,
                      ctorIndex = ctorIndex)
                  else: nil,
                proc(elem: NimNode): NimNode =
                  newTree(nnkDiscardStmt, elem),
                hoTele,
                containerPayloadWrapperInfos(unsafeAddr mapping, ctorIndex,
                  containerIx, mappings),
                guardNodeType,
                containerHoTeleCarriersOf(mapping, ctorIndex,
                  containerIx).mapIt(
                    substIndexedFamilyParameters(it,
                      indexedFamilyParameterHostTypes(mapping,
                        eponymType, mappings, records))),
                validateWrapperPayload = proc(info: WrapperLayerInfo,
                    node: NimNode, ctorIndex: int): NimNode =
                  wrapperPayloadValidationCode(info, node, ctorIndex,
                    mappings, records)))
              continue
            if chain.len > 1 or containerChainHasWrapper(chain):
              # Deep container chain (#581): walk the boxed
              # layers, validating each leaf at the descriptor
              # expected index (Sigma placeholders bound along
              # the path).
              let expectedElement = storedIndex(nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadIndices[
                  ctorIndex][containerIx], ctorIndex = ctorIndex)
              if expectedElement.isNil: return nil
              let chainVecLengths =
                containerPayloadChainVecLengthsOf(mapping,
                  ctorIndex, containerIx)
              let isGroup = mapping.isRuntimeIndexedFamilyGroup
              let familyTag = mapping
                .runtimeIndexedFamilyContainerPayloadFamilies[
                  ctorIndex][containerIx]
              if externalName.len > 0 and
                  externalContainerLeafGuardCode(externalName,
                    ident"eponymExternalLeafDummy",
                    copyNimTree(expectedElement), mappings,
                    records).isNil:
                return nil
              branch.add(containerPayloadValidateChainCode(chain,
                containerPayloadChainOtherKindsOf(mapping,
                  ctorIndex, containerIx), field,
                hasNativeBoolMapping(mappings),
                proc(layer: int): NimNode =
                  if layer < chainVecLengths.len:
                    storedIndex(nodeSym, chainVecLengths[layer],
                      ctorIndex = ctorIndex)
                  else: nil,
                proc(elem: NimNode): NimNode =
                  if externalName.len > 0:
                    externalContainerLeafGuardCode(externalName,
                      elem, copyNimTree(expectedElement),
                      mappings, records)
                  elif isGroup:
                    newCall(validateName,
                      newTree(nnkCast,
                        copyNimTree(guardNodeType), elem),
                      newLit(familyTag),
                      copyNimTree(expectedElement))
                  else:
                    newCall(validateName,
                      newTree(nnkCast,
                        copyNimTree(guardNodeType), elem),
                      copyNimTree(expectedElement)),
                @[],
                containerPayloadWrapperInfos(unsafeAddr mapping, ctorIndex,
                  containerIx, mappings),
                guardNodeType,
                validateWrapperPayload = proc(info: WrapperLayerInfo,
                    node: NimNode, ctorIndex: int): NimNode =
                  wrapperPayloadValidationCode(info, node, ctorIndex,
                    mappings, records)))
              continue
            let elements = case containerKind
              of containerPayloadSigmaSecond:
                newTree(nnkBracketExpr, copyNimTree(field), newLit(1))
              of containerPayloadSigmaFirst:
                newTree(nnkBracketExpr, copyNimTree(field), newLit(0))
              else:
                copyNimTree(field)
            if containerKind == containerPayloadOption:
              branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
                newTree(nnkInfix, ident">",
                  newDotExpr(copyNimTree(elements), ident"len"),
                  newLit(1)),
                newStmtList(newTree(nnkRaiseStmt,
                  newCall(bindSym"newException", ident"ValueError",
                    newLit("runtime indexed-family nested container " &
                      "payload has the wrong element count")))))))
            elif containerKind in {containerPayloadSigmaSecond,
                containerPayloadSigmaFirst}:
              branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
                newTree(nnkInfix, ident"!=",
                  newDotExpr(copyNimTree(elements), ident"len"),
                  newLit(1)),
                newStmtList(newTree(nnkRaiseStmt,
                  newCall(bindSym"newException", ident"ValueError",
                    newLit("runtime indexed-family nested container " &
                      "payload has the wrong element count")))))))
            let fieldPosition = payloadPositions[fieldIndex]
            let otherKind = mapping
              .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
                ctorIndex][containerIx]
            var sigmaLeafValue: NimNode = nil
            if containerKind == containerPayloadSigmaSecond and
                otherKind >= 0:
              let other = newTree(nnkBracketExpr, copyNimTree(field),
                newLit(0))
              sigmaLeafValue = if otherKind == 1 and
                  hasNativeBoolMapping(mappings):
                  newCall(ident"ord", other)
                elif otherKind == 1:
                  newCall(bindSym"runtimeBoolIndexValue", other)
                else:
                  newCall(bindSym"natIndexAdd", other, newLit(0))
            let expectedElement = storedIndex(nodeSym, mapping
              .runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
                containerIx], fieldPosition, sigmaLeafValue, ctorIndex)
            if expectedElement.isNil: return nil
            let elemSym = genSym(nskForVar,
              "indexedFamilyContainerElement")
            let validateElement = if externalName.len > 0:
                externalContainerLeafGuardCode(externalName,
                  copyNimTree(elemSym),
                  copyNimTree(expectedElement), mappings, records)
              elif mapping.isRuntimeIndexedFamilyGroup:
                newCall(validateName,
                  newTree(nnkCast, copyNimTree(guardNodeType),
                    copyNimTree(elemSym)),
                  newLit(mapping
                    .runtimeIndexedFamilyContainerPayloadFamilies[
                      ctorIndex][containerIx]),
                  copyNimTree(expectedElement))
              else:
                newCall(validateName,
                  newTree(nnkCast, copyNimTree(guardNodeType),
                    copyNimTree(elemSym)),
                  copyNimTree(expectedElement))
            if validateElement.isNil: return nil
            branch.add(newTree(nnkForStmt, elemSym, elements,
              newStmtList(
                newTree(nnkIfStmt, newTree(nnkElifBranch,
                  newCall(ident"isNil", copyNimTree(elemSym)),
                  newStmtList(newTree(nnkRaiseStmt,
                    newCall(bindSym"newException", ident"ValueError",
                      newLit("runtime indexed-family nested " &
                        "container payload element is nil")))))),
                validateElement)))
        if validateChildren:
          for childIndex in 0 ..< childCounts[ctorIndex]:
            let descriptorChildIndex = storedIndex(nodeSym,
              mapping.runtimeIndexedFamilyRecursiveArgumentIndices[
                ctorIndex][childIndex], ctorIndex = ctorIndex)
            if descriptorChildIndex.isNil: return nil
            let storedChildIndex = newCall(
              bindSym"runtimeIndexedFamilyChildExpectedIndex", nodeSym,
              newLit(childIndex))
            let wrongChildIndex = newTree(nnkInfix, ident"!=",
              storedChildIndex, descriptorChildIndex)
            branch.add(newTree(nnkIfStmt,
              newTree(nnkElifBranch, wrongChildIndex, newStmtList(
                newTree(nnkRaiseStmt, newCall(bindSym"newException",
                  ident"ValueError", newLit(
                    "runtime indexed-family child index does not match its descriptor")))))))
            # Child accessor returns by reference; pass it straight
            # to the recursive call so no ref copy (ORC cycle
            # marking) is paid per node (Gate 4, #581).
            let childExpr = newCall(
              bindSym"runtimeIndexedFamilyChild", nodeSym,
              newLit(childIndex))
            if mapping.isRuntimeIndexedFamilyGroup:
              let expectedChildFamily =
                mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[
                  ctorIndex][childIndex]
              branch.add(newCall(validateName, childExpr,
                newLit(expectedChildFamily), descriptorChildIndex))
            else:
              branch.add(newCall(validateName, childExpr,
                descriptorChildIndex))
        dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex), branch))
      dispatch.add(newTree(nnkElse, newStmtList()))
      body.add(dispatch)
      var formal = newNimNode(nnkFormalParams)
      formal.add(newEmptyNode())
      formal.add(newIdentDefs(nodeSym, guardNodeType, newEmptyNode()))
      if mapping.isRuntimeIndexedFamilyGroup:
        formal.add(newIdentDefs(expectedFamilySym, ident"int",
          newEmptyNode()))
      formal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
      var validator = newNimNode(nnkProcDef)
      validator.add(validateName)
      validator.add(newEmptyNode())
      validator.add(newEmptyNode())
      validator.add(formal)
      validator.add(newEmptyNode())
      validator.add(newEmptyNode())
      validator.add(body)
      let validatorCall = if mapping.isRuntimeIndexedFamilyGroup:
        newCall(validateName, value,
          newLit(mapping.runtimeIndexedFamilyFamilyTag), expected)
      else:
        newCall(validateName, value, expected)
      return newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
        validator, validatorCall))
    let validator = bindSym"validateRuntimeIndexedNatValue"
    return newCall(validator, value, expected)
  nil

proc externalContainerLeafGuardCode(externalName: string,
    elem, expected: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode =
  ## Validate one container-of-other-family leaf (#581)
  ## through that family's own typed guard, at the descriptor
  ## expected index (bound through a placeholder override, so
  ## Sigma placeholders and stored-binder descriptor code in
  ## `expected` evaluate at the leaf site). Nil when the
  ## target is not a standalone unparameterized declared
  ## family; the caller fails closed.
  for mapping in mappings:
    if mapping.eponymName != externalName or
        not mapping.isRuntimeIndexedFamily:
      continue
    if mapping.isRuntimeIndexedFamilyGroup or
        mapping.runtimeIndexedFamilyParameterCount > 0:
      return nil
    let surface = if mapping.runtimeIndexedFamilyHasIndex:
        newCall(ident(externalName),
          ident"eponymExternalContainerIndex")
      else:
        ident(externalName)
    return runtimeIndexedNatGuardExpr(surface,
      newTree(nnkCast, copyNimTree(mapping.nimType), elem),
      mappings, records,
      @[("eponymExternalContainerIndex", expected)])
  nil

proc wrapperPayloadValidationCode(info: WrapperLayerInfo,
    node: NimNode, ctorIndex: int,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode =
  ## Validate one nested-inductive wrapper node's own payload
  ## fields (#581) at the typed boundary: scalar domains
  ## through containers/Sigma, Vec/Mat payload dimensions, and
  ## external family payloads recursed through their own guard
  ## with the wrapper node's stored scalar binders as index
  ## overrides, and container-of-other-family payloads walked
  ## in their erased storage with each leaf recursed at its
  ## descriptor element index. Member fields are the chain
  ## walk's job. An admitted higher-order payload (member/
  ## scalar/external, #581) nil-checks here and validates
  ## its produced value per invocation at read sites.
  ## Returns nil when a payload shape cannot be threaded (a
  ## recursive or other-parameter higher-order payload
  ## inside the wrapper), failing closed.
  if info.mapping.isNil: return nil
  if not wrapperPayloadNeedsValidation(info.mapping,
      ctorIndex, info.member):
    return newStmtList()
  let mapping = info.mapping[]
  let hasContainerFields = mapping
    .runtimeIndexedFamilyContainerPayloadFieldIndices[
      ctorIndex].len > 0
  let hasHoFields = mapping
    .runtimeIndexedFamilyHoPayloadFieldIndices[ctorIndex].len > 0
  if (hasContainerFields and mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[
          ctorIndex].anyIt(not wrapperContainerFieldAdmitted(
            info.mapping, ctorIndex, it, info.member))) or
      (0 ..< mapping
          .runtimeIndexedFamilyHoPayloadFieldIndices[
            ctorIndex].len).anyIt(not wrapperHoFieldAdmitted(
            info.mapping, ctorIndex, it, info.member)):
    return nil
  result = newStmtList()
  let payload = wrapperPayloadBranchCode(node, ctorIndex,
    mapping.runtimeIndexedFamilyConstructorNames.len)
  for fieldIndex, fieldType in
      mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex]:
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let containerIx = if hasContainerFields: mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]
        .find(fieldIndex)
      else: -1
    if containerIx >= 0:
      # Container payload storage is erased (element seq, or
      # a Sigma tuple of the other component and that seq),
      # not the surface container: no surface scalar walk.
      # The outermost Sigma other component keeps its scalar
      # check; elements validate in the container walk below
      # (external leaf) or the chain walk (recursive leaf).
      let containerKind = mapping
        .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
          containerIx]
      if containerKind in {containerPayloadSigmaSecond,
          containerPayloadSigmaFirst}:
        let sigma = runtimeSigmaComponents(
          substWrapperPayloadParams(info, fieldType),
          allowDependent = true)
        if not sigma.first.isNil:
          let memberFirst = containerKind ==
            containerPayloadSigmaFirst
          let otherAst = if memberFirst: sigma.second
            else: sigma.first
          let otherValue = newTree(nnkBracketExpr,
            copyNimTree(field), newLit(if memberFirst: 1 else: 0))
          let otherValidation =
            runtimeScalarDomainValidationExpr(otherAst,
              otherValue, mappings, records)
          if not otherValidation.isNil:
            result.add(otherValidation)
    elif hasHoFields and fieldIndex in
        mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
          ctorIndex]:
      result.add(hoPayloadNilCheckCode(field))
    else:
      let scalarValidation = runtimeScalarDomainValidationExpr(
        substWrapperPayloadParams(info, fieldType), field,
        mappings, records)
      if not scalarValidation.isNil:
        result.add(scalarValidation)
    # Member-container length/canonical obligation (#581
    # dependent Sigma): a field that is a member container
    # for some parameter position (`Sig(m: Nat, Vec A m)`,
    # deep/multi-Sigma included) checks its Vec lengths
    # against its Sigma binders here too -- the chain walk
    # owns the leaves, but a payload-parameter container
    # (`Sig(m: Nat, Vec B m)`) has no chain walk.
    if nimNodeMentionsName(fieldType, "Vec"):
      for memberPos in 0 ..<
          mapping.runtimeIndexedFamilyParameterNames.len:
        let shape = wrapperFieldShape(info.mapping, ctorIndex,
          fieldIndex, memberPos)
        if shape.kind == "memberContainer":
          let check = wrapperMemberContainerCheckCode(shape,
            field, info.mapping, ctorIndex, node,
            hasNativeBoolMapping(mappings))
          if check.isNil: return nil
          result.add(check)
          break
  let payloadPositions =
    mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
  for vecIx, position in
      mapping.runtimeIndexedFamilyVectorPayloadArguments[ctorIndex]:
    let fieldIndex = payloadPositions.find(position)
    if fieldIndex < 0: return nil
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let expectedLen = descriptorStoredIndexCode(mapping, mappings,
      node, mapping.runtimeIndexedFamilyVectorPayloadIndices[
        ctorIndex][vecIx], ctorIndex = ctorIndex)
    if expectedLen.isNil: return nil
    result.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=", newDotExpr(field, ident"len"),
        expectedLen),
      newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
        ident"ValueError", newLit(
          "runtime indexed-family nested-inductive wrapper Vec " &
          "payload length does not match its index")))))))
  for matrixIx, position in
      mapping.runtimeIndexedFamilyMatrixPayloadArguments[ctorIndex]:
    let fieldIndex = payloadPositions.find(position)
    if fieldIndex < 0: return nil
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let dims = mapping.runtimeIndexedFamilyMatrixPayloadIndices[
      ctorIndex][matrixIx]
    let rows = descriptorStoredIndexCode(mapping, mappings, node,
      dims[0], ctorIndex = ctorIndex)
    let columns = descriptorStoredIndexCode(mapping, mappings, node,
      dims[1], ctorIndex = ctorIndex)
    if rows.isNil or columns.isNil: return nil
    result.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkPrefix, ident"not",
        newCall(bindSym"runtimeMatrixDimensionsMatch", field,
          rows, columns)),
      newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
        ident"ValueError", newLit(
          "runtime indexed-family nested-inductive wrapper Mat " &
          "payload dimensions do not match its indices")))))))
  for externalIx, fieldIndex in
      mapping.runtimeIndexedFamilyExternalPayloadFieldIndices[
        ctorIndex]:
    let familyName =
      mapping.runtimeIndexedFamilyExternalPayloadFamilies[
        ctorIndex][externalIx]
    var childIsIndexedFamily = false
    for candidate in mappings:
      if candidate.eponymName == familyName and
          candidate.isRuntimeIndexedFamily:
        childIsIndexedFamily = true
        break
    if not childIsIndexedFamily: continue
    if fieldIndex < 0: return nil
    var overrides: seq[tuple[name: string, value: NimNode]] = @[]
    for position, binderName in
        mapping.runtimeIndexedFamilyNatArgumentBinderNames[ctorIndex]:
      if binderName.len == 0: continue
      if position in
          mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
        overrides.add((binderName, newCall(
          bindSym"runtimeIndexedFamilyNatArgument", node,
          newLit(position))))
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let childGuard = runtimeIndexedNatGuardExpr(
      mapping.runtimeIndexedFamilyPayloadEponymTypes[
        ctorIndex][fieldIndex],
      field, mappings, records, overrides)
    if childGuard.isNil: return nil
    result.add(childGuard)
  if hasContainerFields and mapping
      .runtimeIndexedFamilyContainerPayloadWrapperNames
      .len > 0:
    # Container-of-other-family payloads (#581): walk the
    # erased storage, validating each leaf through the other
    # family's guard at the descriptor element index (Sigma
    # placeholders bound along a deep path; the one-level Sigma
    # binder reads the stored other component).
    for containerIx, fieldIndex in mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]:
      let externalName = containerPayloadExternalNameOf(
        unsafeAddr mapping, ctorIndex, containerIx)
      if externalName.len == 0: continue
      if fieldIndex < 0: return nil
      let chain = containerPayloadChainOf(mapping, ctorIndex,
        containerIx)
      if containerChainHasWrapper(chain): return nil
      let containerKind = mapping
        .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
          containerIx]
      let effChain = if chain.len > 0: chain else: @[containerKind]
      let effOtherKinds = if chain.len > 0:
          containerPayloadChainOtherKindsOf(mapping, ctorIndex,
            containerIx)
        else: @[mapping
          .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
            ctorIndex][containerIx]]
      let field = newDotExpr(copyNimTree(payload),
        ident("field" & $fieldIndex))
      let fieldPosition = payloadPositions[fieldIndex]
      var sigmaLeafValue: NimNode = nil
      if chain.len <= 1 and
          containerKind == containerPayloadSigmaSecond and
          effOtherKinds[0] >= 0:
        sigmaLeafValue = containerOtherCanonicalCode(
          effOtherKinds[0], hasNativeBoolMapping(mappings),
          newTree(nnkBracketExpr, copyNimTree(field), newLit(0)))
      let expectedElement = descriptorStoredIndexCode(mapping,
        mappings, node, mapping
          .runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
            containerIx],
        if chain.len <= 1: fieldPosition else: -1,
        sigmaLeafValue, ctorIndex)
      if expectedElement.isNil: return nil
      if externalContainerLeafGuardCode(externalName,
          ident"eponymExternalLeafDummy",
          copyNimTree(expectedElement), mappings, records).isNil:
        return nil
      let chainVecLengths = containerPayloadChainVecLengthsOf(
        mapping, ctorIndex, containerIx)
      result.add(containerPayloadValidateChainCode(effChain,
        effOtherKinds, field, hasNativeBoolMapping(mappings),
        proc(layer: int): NimNode =
          if layer < chainVecLengths.len:
            descriptorStoredIndexCode(mapping, mappings, node,
              chainVecLengths[layer], ctorIndex = ctorIndex)
          elif containerKind == containerPayloadVec:
            descriptorStoredIndexCode(mapping, mappings, node,
              mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ctorIndex][containerIx], ctorIndex = ctorIndex)
          else: nil,
        proc(elem: NimNode): NimNode =
          externalContainerLeafGuardCode(externalName, elem,
            copyNimTree(expectedElement), mappings, records)))

proc runtimeIndexedFamilyGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  ## Typed-boundary indexed-family validation (#867), recursing
  ## through the structural containers and Sigma components so an
  ## element's stored index is checked against the position's index
  ## -- including a declared binder index (`Option[Flag[b]]`), which
  ## the direct entry cannot see because the binder is erased from
  ## its ABI and its descriptor walk defers the index match here.
  ## Literal-index elements are also checked by the direct entry;
  ## this guard is the authority exactly where the binder is.
  if eponymType.isNil or value.isNil: return nil
  let leaf = runtimeIndexedNatGuardExpr(eponymType, value, mappings,
    records, overrides)
  if not leaf.isNil: return leaf
  for mapping in mappings:
    var elementType: NimNode
    var containerKind = ""
    if mapping.isRuntimeVector:
      let components = runtimeVectorComponents(eponymType,
        mapping.eponymName)
      if not components.elementType.isNil:
        elementType = components.elementType
        containerKind = "sequence"
    elif mapping.isRuntimeList:
      elementType = runtimeListElementType(eponymType,
        mapping.eponymName)
      if not elementType.isNil: containerKind = "sequence"
    elif mapping.isRuntimeOption:
      elementType = runtimeOptionElementType(eponymType,
        mapping.eponymName)
      if not elementType.isNil: containerKind = "option"
    if elementType.isNil: continue
    case containerKind
    of "sequence":
      let element = genSym(nskForVar, "indexedFamilyElement")
      let nested = runtimeIndexedFamilyGuardExpr(elementType, element,
        mappings, records, overrides)
      if nested.isNil: return nil
      return newTree(nnkForStmt, element, copyNimTree(value),
        newStmtList(nested))
    of "option":
      let nested = runtimeIndexedFamilyGuardExpr(elementType,
        newCall(bindSym"get", copyNimTree(value)), mappings, records,
        overrides)
      if nested.isNil: return nil
      return newTree(nnkIfStmt, newTree(nnkElifBranch,
        newCall(bindSym"isSome", copyNimTree(value)),
        newStmtList(nested)))
    else:
      discard
  let sigma = runtimeSigmaComponents(eponymType, allowDependent = true)
  if not sigma.first.isNil:
    let firstGuard = runtimeIndexedFamilyGuardExpr(sigma.first,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(0)),
      mappings, records, overrides)
    var secondOverrides = overrides
    if sigma.binder.len > 0:
      secondOverrides.add((sigma.binder,
        newTree(nnkBracketExpr, copyNimTree(value), newLit(0))))
    let secondGuard = runtimeIndexedFamilyGuardExpr(sigma.second,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(1)),
      mappings, records, secondOverrides)
    if firstGuard.isNil and secondGuard.isNil: return nil
    result = newStmtList()
    if not firstGuard.isNil: result.add(firstGuard)
    if not secondGuard.isNil: result.add(secondGuard)
    return
  nil

proc runtimeIndexedNatMatrixArgsAst(n: NimNode,
    familyName: string): seq[NimNode] =
  if n.kind == nnkBracketExpr and n.len >= 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == familyName:
    for i in 1 ..< n.len: result.add(n[i])
    return
  # `runtimeTermTypeAst` builds a flat call for multi-argument type
  # applications, e.g. `Mat(rows, cols)`. Surface command syntax can instead
  # be nested (`Mat (rows cols)`), which is handled by the recursive path
  # below.
  if n.kind in {nnkCall, nnkCommand, nnkObjConstr} and n.len >= 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == familyName:
    for i in 1 ..< n.len: result.add(n[i])
    return
  if n.kind notin {nnkCall, nnkCommand, nnkObjConstr}:
    return
  var head = n
  while head.kind in {nnkCall, nnkCommand, nnkObjConstr} and head.len >= 2:
    result.add(head[^1])
    head = head[0]
  if head.kind notin {nnkIdent, nnkSym} or $head != familyName:
    return @[]
  result.reverse()

proc runtimeIndexedNatMatrixGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  let head = runtimeTypeHead(eponymType)
  if head.isNil or head.kind notin {nnkIdent, nnkSym} or $head != "Mat":
    return nil
  var mapped = false
  for mapping in mappings:
    if mapping.isRuntimeIndexedNatRecursive and
        mapping.runtimeIndexedNatRecursiveHasMatVec:
      mapped = true
      break
  if not mapped: return nil
  let indices = runtimeIndexedNatMatrixArgsAst(eponymType, "Mat")
  if indices.len != 2: return nil
  let rows = runtimeNatIndexExpr(indices[0], overrides)
  let cols = runtimeNatIndexExpr(indices[1], overrides)
  if rows.isNil or cols.isNil: return nil
  newCall(bindSym"validateRuntimeMatrixDimensions", value, rows, cols)

proc runtimeCExprGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType]): NimNode =
  let head = runtimeTypeHead(eponymType)
  if head.isNil or head.kind notin {nnkIdent, nnkSym}: return nil
  for mapping in mappings:
    if mapping.isRuntimeCExpr and mapping.eponymName == $head:
      return newCall(bindSym"validateRuntimeCExpr", value)
  nil

proc runtimeVectorDataGuardExpr(eponymType, value: NimNode,
    mappings: seq[HostRuntimeType],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  let head = runtimeTypeHead(eponymType)
  if head.isNil or head.kind notin {nnkIdent, nnkSym} or
      $head != "VectorData":
    return nil
  var mappedAsIndexedPayload = false
  for mapping in mappings:
    if mapping.isRuntimeIndexedNat and
        mapping.runtimeIndexedNatHasVectorDataPayload:
      mappedAsIndexedPayload = true
      break
  if not mappedAsIndexedPayload: return nil
  let indexAst = runtimeIndexedNatIndexAst(eponymType, "VectorData")
  if indexAst.isNil: return nil
  let expectedLength = runtimeNatIndexExpr(indexAst, overrides)
  if expectedLength.isNil: return nil
  newCall(bindSym"validateRuntimeVectorDataLength", value, expectedLength)

type RuntimeProcParts = object
  argTypes: seq[NimNode]
  argNames: seq[string]
  resultType: NimNode

proc runtimeProcParts(n: NimNode): RuntimeProcParts =
  if n.kind != nnkProcTy or n.len != 2 or n[0].kind != nnkFormalParams or
      n[0].len < 2:
    return
  for i in 1 ..< n[0].len:
    let p = n[0][i]
    if p.kind != nnkIdentDefs or p.len < 3:
      return RuntimeProcParts()
    for j in 0 ..< p.len - 2:
      result.argTypes.add(p[^2])
      result.argNames.add(if p[j].kind == nnkEmpty: "callbackArg" &
        $result.argNames.len else: binderName(p[j]))
  if result.argTypes.len > 0:
    result.resultType = n[0][0]

proc runtimeEponymPiParts(n: NimNode): RuntimeProcParts =
  ## Flatten a Pi/arrow telescope into argument types and a result type.
  ## Nim parses `A -> B -> C` left-associatively, while Eponym's arrow is
  ## right-associative (the surface rendering `A -> B -> C` is re-parsed
  ## that way), so an unparenthesized arrow chain is a curried telescope:
  ## flatten its left spine. A parenthesized operand such as
  ## `(A -> B) -> C` stays a single higher-order argument; a parenthesized
  ## codomain `A -> (B -> C)` continues the same telescope.
  var current = n
  while true:
    if current.kind == nnkPar and current.len == 1:
      current = current[0]
    elif current.kind in {nnkCall, nnkObjConstr} and current.len >= 3 and
        current[0].kind in {nnkIdent, nnkSym} and $current[0] == "Pi":
      for i in 1 ..< current.len - 1:
        let binder = current[i]
        if binder.kind != nnkExprColonExpr or binder.len != 2 or
            binder[0].kind notin {nnkIdent, nnkSym}:
          return RuntimeProcParts()
        result.argNames.add(binderName(binder[0]))
        result.argTypes.add(binder[1])
      current = current[^1]
    elif current.kind == nnkInfix and current.len == 3 and
        $current[0] == "->":
      let operands = arrowOperands(current)
      for i in 0 ..< operands.len - 1:
        result.argNames.add("runtimeCallbackArg" & $result.argNames.len)
        result.argTypes.add(operands[i])
      current = operands[^1]
    else:
      break
  if result.argTypes.len == 0:
    return RuntimeProcParts()
  result.resultType = current

proc surfaceIndexDependencyOk(n: NimNode, binder: string): bool =
  ## May this surface index expression mention the dependent binder?
  ## The boundary evaluates it against the earlier component/field's
  ## host value, so mentions must be structural: the binder itself, a
  ## `fst`/`snd` projection of it, or Nat arithmetic over those.
  if n.isNil: return true
  if not mentionsName(n, binder): return true
  case n.kind
  of nnkIdent, nnkSym:
    $n == binder
  of nnkCall, nnkCommand, nnkBracketExpr:
    if n.len == 0 or n[0].kind notin {nnkIdent, nnkSym}: return false
    if $n[0] notin ["suc", "add", "mul", "fst", "snd"]: return false
    for i in 1 ..< n.len:
      if not surfaceIndexDependencyOk(n[i], binder): return false
    true
  of nnkPar:
    n.len == 1 and surfaceIndexDependencyOk(n[0], binder)
  else:
    false

proc runtimeIndexDependencyCodecSupports(n: NimNode, binder: string,
    mappings: seq[HostRuntimeType]): bool =
  ## Check that every occurrence of an outer Sigma index is guarded by a
  ## structural codec that validates the corresponding host value.
  if not mentionsName(n, binder): return true
  for mapping in mappings:
    if mapping.isRuntimeIndexedFamily or mapping.isRuntimeIndexedNat:
      # Indexed-family element (#867): the boundary validates the
      # stored index against this index expression, evaluated
      # against the earlier component/field.
      let indexAst = runtimeIndexedNatIndexAst(n, mapping.eponymName,
        mapping.runtimeIndexedFamilyParameterCount)
      if not indexAst.isNil:
        return surfaceIndexDependencyOk(indexAst, binder)
    if mapping.isRuntimeVector:
      let vector = runtimeVectorComponents(n, mapping.eponymName)
      if not vector.elementType.isNil and
          not runtimeNatIndexExpr(vector.length).isNil:
        return runtimeIndexDependencyCodecSupports(vector.elementType,
          binder, mappings)
    elif mapping.isRuntimeList:
      let elementType = runtimeListElementType(n, mapping.eponymName)
      if not elementType.isNil:
        return runtimeIndexDependencyCodecSupports(elementType, binder,
          mappings)
    elif mapping.isRuntimeOption:
      let elementType = runtimeOptionElementType(n, mapping.eponymName)
      if not elementType.isNil:
        return runtimeIndexDependencyCodecSupports(elementType, binder,
          mappings)
  let sigma = runtimeSigmaComponents(n, allowDependent = true)
  if not sigma.first.isNil:
    return runtimeIndexDependencyCodecSupports(sigma.first, binder,
      mappings) and runtimeIndexDependencyCodecSupports(sigma.second, binder,
      mappings)
  # Callback in the second component (#805): the invocation adapter
  # validates Vec lengths in the callback signature against the first
  # component on every call, so Pi domains/codomain guarded by Vec
  # codecs support the dependency the same way.
  let pi = runtimeEponymPiParts(n)
  if not pi.resultType.isNil and binder notin pi.argNames:
    for argType in pi.argTypes:
      if not runtimeIndexDependencyCodecSupports(argType, binder, mappings):
        return false
    return runtimeIndexDependencyCodecSupports(pi.resultType, binder,
      mappings)
  false

proc runtimeOpaqueIndexDependencyOnly(n: NimNode, binder: string,
    mappings: seq[HostRuntimeType]): bool =
  ## A non-Nat Sigma index may occur in a result type only beneath a plain
  ## opaque mapping, whose host representation explicitly drops all indices.
  if not mentionsName(n, binder): return true
  let head = runtimeTypeHead(n)
  if head.kind == nnkIdent:
    for mapping in mappings:
      if mapping.eponymName == $head and
          not mapping.isRuntimeVector and not mapping.isRuntimeList and
          not mapping.isRuntimeOption and not mapping.isRuntimeVariant and
          not mapping.isRuntimeIndexedNat and
          not mapping.isRuntimeCodec and not mapping.hasRecordCodec:
        return true
  let sigma = runtimeSigmaComponents(n, allowDependent = true)
  if not sigma.first.isNil:
    return runtimeOpaqueIndexDependencyOnly(sigma.first, binder, mappings) and
      runtimeOpaqueIndexDependencyOnly(sigma.second, binder, mappings)
  false

proc runtimeSigmaComponentsForCodec(n: NimNode,
    mappings: seq[HostRuntimeType], allowDependentSigma: bool):
    tuple[first, second: NimNode, binder: string] =
  ## A dependent pair can omit the trust opt-in only when the dependency is
  ## enforced by registered structural codecs: the preceding field must be
  ## Nat, or a Sigma whose Nat leaves the index projects (`fst`/`snd`),
  ## and its name may occur only in index expressions where encoding
  ## checks the corresponding host values.
  result = runtimeSigmaComponents(n, allowDependentSigma)
  if not result.first.isNil or allowDependentSigma:
    return
  let dependent = runtimeSigmaComponents(n, allowDependent = true)
  if dependent.first.isNil or dependent.binder.len == 0:
    return
  let firstIsNatOrSigma = simpleRuntimeCodec(dependent.first) in
      ["nat", "bool"] or
    not runtimeSigmaComponents(dependent.first,
      allowDependent = true).first.isNil
  if (firstIsNatOrSigma and
      runtimeIndexDependencyCodecSupports(dependent.second, dependent.binder,
        mappings)) or
      runtimeOpaqueIndexDependencyOnly(dependent.second, dependent.binder,
        mappings):
    return dependent

proc runtimeRecordDependenciesCodecSupported(record: HostRecord,
    mappings: seq[HostRuntimeType]): bool =
  ## A dependent record may omit its trust opt-in only when each earlier field
  ## used by a later field is Nat and every use is enforced by structural
  ## codecs such as Vec length checks.
  for i, field in record.fields:
    for earlierIndex in 0 ..< i:
      let earlier = record.fields[earlierIndex]
      if not mentionsName(field.eponymType, earlier.name):
        continue
      if simpleRuntimeCodec(earlier.eponymType) notin ["nat", "bool"] or
          not runtimeIndexDependencyCodecSupports(field.eponymType,
            earlier.name, mappings):
        return false
  true

proc containsProcType(n: NimNode): bool =
  ## Whether a surface type mentions a Nim proc type anywhere. Such a
  ## position keeps the surface-walk spelling in the typed wrapper:
  ## its pragmas (`{.cdecl.}`, `{.rawValue.}`), parameter names, and
  ## grouping are surface facts the representation plan does not
  ## record, and spelling it from the plan as a `{.closure.}` proc
  ## type would silently change the calling convention (#805).
  if n.isNil: return false
  if n.kind == nnkProcTy: return true
  for child in n:
    if containsProcType(child): return true
  false

proc hasClosurePragma(n: NimNode): bool =
  if n.kind == nnkProcTy and n.len == 2 and n[1].kind == nnkPragma:
    for pragma in n[1]:
      if pragma.kind in {nnkIdent, nnkSym} and $pragma == "closure":
        return true

proc hasRawValuePragma(n: NimNode): bool =
  if n.kind == nnkProcTy and n.len == 2 and n[1].kind == nnkPragma:
    for pragma in n[1]:
      if pragma.kind in {nnkIdent, nnkSym} and $pragma == "rawValue":
        return true

proc rawValueCallbackType(n: NimNode): NimNode =
  result = copyNimTree(n)
  result[0][0] = bindSym"RuntimeValue"
  for i in 1 ..< result[0].len:
    result[0][i][^2] = bindSym"RuntimeValue"

proc runtimeNimType(n: NimNode, mappings: seq[HostRuntimeType],
                    records: seq[HostRecord],
                    allowDependentSigma = false,
                    allowArray = false): NimNode =
  if n.kind == nnkPar and n.len == 1:
    return runtimeNimType(n[0], mappings, records, allowDependentSigma,
      allowArray)
  let procParts = runtimeProcParts(n)
  if not procParts.resultType.isNil:
    if hasRawValuePragma(n): return rawValueCallbackType(n)
    let resultType = runtimeNimType(procParts.resultType, mappings, records,
                                    allowDependentSigma, allowArray)
    if resultType.isNil: return nil
    result = copyNimTree(n)
    result[0][0] = resultType
    var argIndex = 0
    for i in 1 ..< result[0].len:
      let param = result[0][i]
      let argType = runtimeNimType(procParts.argTypes[argIndex], mappings,
        records, allowDependentSigma, allowArray)
      if argType.isNil: return nil
      param[^2] = argType
      argIndex += param.len - 2
    return
  let eponymPi = runtimeEponymPiParts(n)
  if not eponymPi.resultType.isNil:
    # A Pi encountered as a nested callback keeps its own default seq
    # representation; only the enclosing first-order boundary enables arrays.
    let resultType = runtimeNimType(eponymPi.resultType, mappings, records,
                                    allowDependentSigma, false)
    if resultType.isNil: return nil
    var formal = newNimNode(nnkFormalParams)
    formal.add(resultType)
    for i, argTypeAst in eponymPi.argTypes:
      let argType = runtimeNimType(argTypeAst, mappings, records,
                                   allowDependentSigma, false)
      if argType.isNil: return nil
      formal.add(newIdentDefs(ident(eponymPi.argNames[i]), argType,
        newEmptyNode()))
    let closurePragma = newNimNode(nnkPragma)
    closurePragma.add(ident"closure")
    return newTree(nnkProcTy, formal, closurePragma)
  let typeHead = runtimeTypeHead(n)
  if typeHead.kind == nnkIdent:
    for mapping in mappings:
      if mapping.isRuntimeCodec and mapping.eponymName == $typeHead:
        return mapping.nimType
      if mapping.isRuntimeVariant and mapping.eponymName == $typeHead:
        return bindSym"RuntimeVariant"
      if mapping.isRuntimeCExpr and mapping.eponymName == $typeHead:
        return copyNimTree(mapping.nimType)
      if mapping.isRuntimeIndexedNat and mapping.eponymName == $typeHead:
        if runtimeIndexedNatIndexAst(n, mapping.eponymName).isNil: return nil
        return copyNimTree(mapping.nimType)
      if mapping.isRuntimeIndexedFamily and mapping.eponymName == $typeHead:
        let indexAst = runtimeIndexedNatIndexAst(n, mapping.eponymName,
          mapping.runtimeIndexedFamilyParameterCount)
        if not indexedFamilySurfaceShapeOk(mapping, n, indexAst): return nil
        return indexedFamilyNodeType(mapping, n, mappings, records)
  for mapping in mappings:
    if mapping.isRuntimeVector:
      let vector = runtimeVectorComponents(n, mapping.eponymName)
      if not vector.elementType.isNil:
        # A literal-length `Vec` maps to a fixed Nim array only when
        # `allowArray` (a top-level parameter position — the wrapper
        # side of the codegen `reprTypeOf` discipline). Everywhere else
        # the value is constructed by generated or host code that builds
        # sequences, so it stays `seq`.
        let expectedLength = runtimeNatIndexExpr(vector.length)
        if expectedLength.isNil: return nil
        let elementType = runtimeNimType(vector.elementType, mappings,
          records, allowDependentSigma, false)
        if elementType.isNil: return nil
        if allowArray and expectedLength.kind in {nnkIntLit, nnkInt8Lit,
            nnkInt16Lit, nnkInt32Lit, nnkInt64Lit,
            nnkUIntLit..nnkUInt64Lit}:
          return newTree(nnkBracketExpr, ident"array", expectedLength,
            elementType)
        return newTree(nnkBracketExpr, ident"seq", elementType)
    elif mapping.isRuntimeList:
      let listElement = runtimeListElementType(n, mapping.eponymName)
      if not listElement.isNil:
        let elementType = runtimeNimType(listElement, mappings, records,
          allowDependentSigma)
        if elementType.isNil: return nil
        return newTree(nnkBracketExpr, ident"seq", elementType)
    elif mapping.isRuntimeOption:
      let elementType = runtimeOptionElementType(n, mapping.eponymName)
      if not elementType.isNil:
        let nimElementType = runtimeNimType(elementType, mappings, records,
          allowDependentSigma)
        if nimElementType.isNil: return nil
        return newTree(nnkBracketExpr, bindSym"Option", nimElementType)
  let sigma = runtimeSigmaComponentsForCodec(n, mappings,
    allowDependentSigma)
  if not sigma.first.isNil:
    let first = runtimeNimType(sigma.first, mappings, records,
                               allowDependentSigma, allowArray)
    let second = runtimeNimType(sigma.second, mappings, records,
                                allowDependentSigma, allowArray)
    if first.isNil or second.isNil: return nil
    result = newNimNode(nnkTupleConstr)
    result.add(first)
    result.add(second)
    return
  var head = n
  while head.kind in {nnkCall, nnkCommand, nnkBracketExpr} and head.len > 0:
    head = head[0]
  if head.kind == nnkIdent:
    let recordIndex = findHostRecord(records, $head)
    if recordIndex >= 0:
      let record = records[recordIndex]
      if record.isVariant:
        if record.hasDependentField or record.constructors.len == 0:
          return nil

        for mapping in mappings:
          if mapping.eponymName == $head:
            return mapping.nimType
        return nil
      let dependenciesCodecChecked =
        runtimeRecordDependenciesCodecSupported(record, mappings)
      if (record.hasDependentField and not record.trustDependentFields and
          not dependenciesCodecChecked) or record.fields.len == 0:
        return nil
      let recordAllowsDependentFields = allowDependentSigma or
        record.trustDependentFields
      for field in record.fields:
        # A recorded plan carrier (#805 Gate 1 row 3) is the field
        # admission decision; only unplanned records walk the field's
        # surface type.
        if field.hostType.isNil and
            runtimeNimType(field.eponymType, mappings, records,
                           recordAllowsDependentFields).isNil:
          return nil
      for mapping in mappings:
        if mapping.eponymName == $head:
          return mapping.nimType
      return nil
    case $head
    of "Int", "Nat": return ident("int")
    of "Bool": return ident("bool")
    of "unitTy": return newNimNode(nnkTupleTy)  # `tuple[]` carrier (#864)
    else:
      for mapping in mappings:
        if mapping.eponymName == $head:
          return mapping.nimType
  nil

proc runtimeFamilyParameterHostType(n: NimNode,
    mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): NimNode =
  ## Host carrier of a parameterized family's Univ parameter
  ## instantiation (#867), matching the direct plan's spelling:
  ## Bool follows its declared mapping (native `bool` or canonical
  ## `int`), containers recurse elementwise with the seq discipline,
  ## and a nested indexed family substitutes its own parameter.
  if n.kind == nnkPar and n.len == 1:
    return runtimeFamilyParameterHostType(n[0], mappings, records)
  if n.kind in {nnkIdent, nnkSym}:
    case $n
    of "Nat", "Int": return ident"int"
    of "unitTy": return newNimNode(nnkTupleTy)
    of "Bool":
      for mapping in mappings:
        if mapping.eponymName == "Bool":
          return copyNimTree(mapping.nimType)
      return ident"bool"
    else:
      for mapping in mappings:
        if mapping.eponymName == $n:
          return copyNimTree(mapping.nimType)
      return nil
  let head = runtimeTypeHead(n)
  if head.kind in {nnkIdent, nnkSym}:
    for mapping in mappings:
      if mapping.isRuntimeVector and mapping.eponymName == $head:
        let components = runtimeVectorComponents(n, mapping.eponymName)
        if components.elementType.isNil: return nil
        let elem = runtimeFamilyParameterHostType(components.elementType,
          mappings, records)
        if elem.isNil: return nil
        return newTree(nnkBracketExpr, ident"seq", elem)
      if mapping.isRuntimeList and mapping.eponymName == $head:
        let elemType = runtimeListElementType(n, mapping.eponymName)
        if elemType.isNil: return nil
        let elem = runtimeFamilyParameterHostType(elemType, mappings,
          records)
        if elem.isNil: return nil
        return newTree(nnkBracketExpr, ident"seq", elem)
      if mapping.isRuntimeOption and mapping.eponymName == $head:
        let elemType = runtimeOptionElementType(n, mapping.eponymName)
        if elemType.isNil: return nil
        let elem = runtimeFamilyParameterHostType(elemType, mappings,
          records)
        if elem.isNil: return nil
        return newTree(nnkBracketExpr, bindSym"Option", elem)
      if mapping.isRuntimeIndexedFamily and mapping.eponymName == $head:
        return indexedFamilyNodeType(mapping, n, mappings, records)
  let sigma = runtimeSigmaComponents(n, allowDependent = true)
  if not sigma.first.isNil:
    let first = runtimeFamilyParameterHostType(sigma.first, mappings,
      records)
    let second = runtimeFamilyParameterHostType(sigma.second, mappings,
      records)
    if first.isNil or second.isNil: return nil
    result = newNimNode(nnkTupleConstr)
    result.add(first)
    result.add(second)
    return
  runtimeNimType(n, mappings, records)

proc containsStaticVecLength(n: NimNode, names: seq[string]): bool =
  if n.isNil: return false
  let vector = runtimeVectorComponents(n, "Vec")
  if not vector.elementType.isNil and vector.length.kind in {nnkIdent, nnkSym} and
      $vector.length in names:
    return true
  if n.kind == nnkBracketExpr and n.len == 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Vec" and
      n[2].kind in {nnkIdent, nnkSym} and $n[2] in names:
    return true
  for child in n:
    if containsStaticVecLength(child, names): return true
  false

proc runtimeNimTypeStaticArrays(n: NimNode, mappings: seq[HostRuntimeType],
                                records: seq[HostRecord],
                                names: seq[string]): NimNode =
  ## Wrapper-side counterpart of the repr tier's pure-length analysis. Only
  ## top-level types call this helper; nested Pi/callback positions retain
  ## runtimeNimType's seq fallback.
  if n.isNil: return nil
  let vector = runtimeVectorComponents(n, "Vec")
  if not vector.elementType.isNil and vector.length.kind in {nnkIdent, nnkSym} and
      $vector.length in names:
    let elem = runtimeNimType(vector.elementType, mappings, records,
      allowDependentSigma = false, allowArray = false)
    if elem.isNil: return nil
    return newTree(nnkBracketExpr, ident"array", copyNimTree(vector.length), elem)
  runtimeNimType(n, mappings, records, allowArray = true)

proc hasCodecBackedDynamicValueBinder(decl: NimNode,
    mappings: seq[HostRuntimeType], records: seq[HostRecord]): bool =
  if decl.kind != nnkProcDef or decl[2].kind == nnkEmpty: return false
  for param in decl[2]:
    if param.kind != nnkIdentDefs:
      continue
    let hasDependentSigma = containsDependentSigma(param[^2])
    let hasPi = containsEponymPiType(param[^2])
    if not hasDependentSigma and not hasPi:
      continue
    if runtimeNimType(param[^2], mappings, records,
        allowDependentSigma = true).isNil:
      continue
    # Avoid generating a duplicate when the ordinary dynamic wrapper already
    # has the same codec-backed host signature. Pi callbacks still need the
    # explicit function-value path even when their Nim type has a codec.
    if hasPi or runtimeNimType(param[^2], mappings, records).isNil:
      return true

proc runtimeValueConverter(eponymType, nimType: NimNode,
                           toValue: bool,
                           records: seq[HostRecord]): NimNode =
  if simpleRuntimeCodec(eponymType) == "int":
    if toValue: return bindSym"intToValue"
    return bindSym"valueToInt"
  if simpleRuntimeCodec(eponymType) == "nat":
    if toValue: return bindSym"natToValue"
    return bindSym"valueToNat"
  if simpleRuntimeCodec(eponymType) == "bool":
    if toValue: return bindSym"boolToValue"
    return bindSym"valueToBool"
  if simpleRuntimeCodec(eponymType) == "unit":
    if toValue: return bindSym"unitToValue"
    return bindSym"valueToUnit"
  if eponymType.kind == nnkCall and eponymType.len == 3 and
      eponymType[0].kind == nnkIdent and $eponymType[0] == "Sig":
    return nil # handled structurally by runtimeValueConversionExpr
  if eponymType.kind == nnkIdent and findHostRecord(records, $eponymType) >= 0:
    return nil # handled structurally by runtimeValueConversionExpr
  let generic = if toValue: bindSym"toHostValue" else: bindSym"valueToHost"
  newTree(nnkBracketExpr, generic, nimType)

proc runtimeTypeValueExpr(n: NimNode, globals: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode

proc runtimeTypeReferencesName(n: NimNode, name: string,
    shadowed: seq[string] = @[]): bool =
  if n.isNil: return false
  if n.kind in {nnkIdent, nnkSym}:
    return $n == name and name notin shadowed
  if n.kind in {nnkCall, nnkObjConstr} and n.len >= 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] in ["Pi", "Sig"]:
    var localShadowed = shadowed
    for i in 1 ..< n.len - 1:
      let binder = n[i]
      if binder.kind != nnkExprColonExpr or binder.len != 2:
        return true # Conservatively retain overrides for unknown syntax.
      if runtimeTypeReferencesName(binder[1], name, localShadowed):
        return true
      localShadowed.add($binder[0])
    return runtimeTypeReferencesName(n[^1], name, localShadowed)
  for child in n:
    if runtimeTypeReferencesName(child, name, shadowed): return true
  false

proc runtimePiTypeValueExpr(n, globals: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  if n.kind notin {nnkCall, nnkObjConstr} or n.len < 3 or
      n[0].kind notin {nnkIdent, nnkSym} or $n[0] != "Pi":
    return nil
  var binders: seq[tuple[name: string, domain: NimNode]] = @[]
  for i in 1 ..< n.len - 1:
    let binder = n[i]
    if binder.kind != nnkExprColonExpr or binder.len != 2 or
        binder[0].kind notin {nnkIdent, nnkSym}:
      return nil
    binders.add(($binder[0], binder[1]))
  proc build(index: int,
      localOverrides: seq[tuple[name: string, value: NimNode]]): NimNode =
    let domain = runtimeTypeValueExpr(binders[index].domain, globals,
      localOverrides)
    if domain.isNil: return nil
    let argument = genSym(nskParam, "runtimePiArgument")
    var codomainOverrides = localOverrides
    codomainOverrides.add((binders[index].name, argument))
    let codomain = if index + 1 < binders.len:
      build(index + 1, codomainOverrides)
    else:
      runtimeTypeValueExpr(n[^1], globals, codomainOverrides)
    if codomain.isNil: return nil
    let callback = newProc(
      params = @[bindSym"Value",
        newIdentDefs(argument, bindSym"Value", newEmptyNode())],
      body = newStmtList(codomain))
    var priorArguments = newNimNode(nnkBracket)
    for i, override in localOverrides:
      if i >= overrides.len or runtimeTypeReferencesName(n,
          overrides[i].name):
        priorArguments.add(copyNimTree(override.value))
    newCall(bindSym"runtimeDependentArrowType", domain, globals, callback,
      newTree(nnkPrefix, ident"@", priorArguments))
  build(0, overrides)

proc isGenericTypeWitnessMapping(mapping: HostRuntimeType): bool =
  not mapping.isRuntimeTypeWitness and
    not isSyntheticGenericRuntimeType(mapping) and
    not mapping.isRuntimeVector and not mapping.isRuntimeList and
    not mapping.isRuntimeOption and not mapping.isRuntimeVariant and
    not mapping.isRuntimeIndexedNat and
    (not mapping.isRuntimeCodec or mapping.isGenericTypeWitnessable)

proc runtimeRepresentedTypeValueExpr(n, globals: NimNode,
    mappings: seq[HostRuntimeType],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode

proc runtimeGenericTypeWitnessExpr(n, globals: NimNode,
    mappings: seq[HostRuntimeType]): NimNode =
  if n.kind notin {nnkIdent, nnkSym}: return nil
  if $n in ["Int", "Nat", "Bool"]: return nil
  for mapping in mappings:
    if mapping.eponymName == $n and
        not isSyntheticGenericRuntimeType(mapping): return nil
  let typeName = copyNimTree(n)
  var branches = newNimNode(nnkWhenStmt)
  var candidateNames = initHashSet[string]()
  for mapping in mappings:
    if mapping.isRuntimeTypeWitness:
      let nimTypeName = mapping.nimType.repr
      if nimTypeName.len == 0 or nimTypeName in candidateNames: continue
      var count = 0
      for other in mappings:
        if other.isRuntimeTypeWitness and other.nimType.repr == nimTypeName:
          inc count
      candidateNames.incl(nimTypeName)
      let condition = newCall(newTree(nnkBracketExpr,
        bindSym"sameHostType", copyNimTree(typeName),
        copyNimTree(mapping.nimType)))
      if count != 1:
        let diagnostic = newTree(nnkStaticStmt, newStmtList(newCall(
          bindSym"doAssert", newLit(false), newLit(
            "ambiguous runtimeTypeWitness mappings for Nim type '" &
            nimTypeName & "'"))))
        branches.add(newTree(nnkElifBranch, condition,
          newStmtList(diagnostic)))
        continue
      let witness = runtimeRepresentedTypeValueExpr(mapping.eponymType,
        globals, mappings, @[])
      if witness.isNil:
        error("runtimeTypeWitness cannot represent '" &
          mapping.eponymType.repr & "'", mapping.eponymType)
      branches.add(newTree(nnkElifBranch, condition,
        newStmtList(newAssignment(ident"runtimeTypeWitness", witness))))
      continue
    if not isGenericTypeWitnessMapping(mapping): continue
    let nimTypeName = mapping.nimType.repr
    if nimTypeName.len == 0 or nimTypeName in candidateNames: continue
    var sameNimTypeCount = 0
    for other in mappings:
      if isGenericTypeWitnessMapping(other) and
          other.nimType.repr == nimTypeName:
        inc sameNimTypeCount
    if sameNimTypeCount != 1: continue
    candidateNames.incl(nimTypeName)
    let condition = newCall(newTree(nnkBracketExpr,
      bindSym"sameHostType", copyNimTree(typeName),
      copyNimTree(mapping.nimType)))
    let witness = newCall(bindSym"runtimeGlobalTypeWitness", globals,
      newLit(mapping.eponymName))
    branches.add(newTree(nnkElifBranch, condition,
      newStmtList(newAssignment(ident"runtimeTypeWitness", witness))))
  if branches.len == 0: return nil
  branches.add(newTree(nnkElse, newStmtList()))
  let witnessSym = ident"runtimeTypeWitness"
  let body = newStmtList(
    newTree(nnkVarSection,
      newIdentDefs(witnessSym, bindSym"Value", newNilLit())),
    branches,
    witnessSym)
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc runtimeValueConversionExpr(eponymType, nimType, value: NimNode,
    toValue: bool, mappings: seq[HostRuntimeType], records: seq[HostRecord],
    globals: NimNode, allowDependentSigma = false,
    indexOverrides: seq[tuple[name: string, value: NimNode]] = @[]): NimNode

proc runtimeGenericCodecConversionExpr(eponymType, nimType, value: NimNode,
    toValue: bool, globals: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord], fallback: NimNode): NimNode =
  if eponymType.kind notin {nnkIdent, nnkSym}: return nil
  var isGenericTypeParameter = false
  for mapping in mappings:
    if mapping.eponymName == $eponymType and
        isSyntheticGenericRuntimeType(mapping):
      isGenericTypeParameter = true
      break
  if not isGenericTypeParameter: return nil

  var branches = newNimNode(nnkWhenStmt)
  var emitted = initHashSet[string]()
  for mapping in mappings:
    if mapping.isRuntimeTypeWitness:
      let nimTypeName = mapping.nimType.repr
      if nimTypeName.len == 0 or nimTypeName in emitted: continue
      var count = 0
      for other in mappings:
        if other.isRuntimeTypeWitness and other.nimType.repr == nimTypeName:
          inc count
      emitted.incl(nimTypeName)
      let condition = newCall(newTree(nnkBracketExpr,
        bindSym"sameHostType", copyNimTree(nimType),
        copyNimTree(mapping.nimType)))
      if count != 1:
        let diagnostic = newTree(nnkStaticStmt, newStmtList(newCall(
          bindSym"doAssert", newLit(false), newLit(
            "ambiguous runtimeTypeWitness mappings for Nim type '" &
            nimTypeName & "'"))))
        branches.add(newTree(nnkElifBranch, condition,
          newStmtList(diagnostic)))
        continue
      let converted = runtimeValueConversionExpr(mapping.eponymType,
        mapping.nimType, value, toValue, mappings, records, globals)
      if converted.isNil:
        error("runtimeTypeWitness has no recursive codec for '" &
          mapping.eponymType.repr & "' and '" & nimTypeName & "'",
          mapping.eponymType)
      branches.add(newTree(nnkElifBranch, condition,
        newStmtList(converted)))
      continue
    if not mapping.isRuntimeCodec or
        not isGenericTypeWitnessMapping(mapping):
      continue
    let nimTypeName = mapping.nimType.repr
    if nimTypeName.len == 0 or nimTypeName in emitted: continue
    var sameNimTypeCount = 0
    for other in mappings:
      if isGenericTypeWitnessMapping(other) and
          other.nimType.repr == nimTypeName:
        inc sameNimTypeCount
    if sameNimTypeCount != 1: continue
    emitted.incl(nimTypeName)
    let condition = newCall(newTree(nnkBracketExpr,
      bindSym"sameHostType", copyNimTree(nimType),
      copyNimTree(mapping.nimType)))
    let codec = copyNimTree(if toValue: mapping.encoder else: mapping.decoder)
    branches.add(newTree(nnkElifBranch, condition,
      newStmtList(newCall(codec, copyNimTree(value), globals))))
  if branches.len == 0: return nil
  branches.add(newTree(nnkElse, newStmtList(fallback)))
  newTree(nnkBlockExpr, newEmptyNode(), newStmtList(branches))

proc deriveStructuralWitnesses(
    mappings: seq[HostRuntimeType]): seq[HostRuntimeType] =
  ## Automatic structural witness derivation (#581 Gate 3): compose
  ## witness mappings for structural host carriers from registered
  ## leaves whose Nim carrier is unambiguous, so a generic Univ
  ## parameter instantiated with e.g. `Option[tuple[first: int,
  ## second: bool]]` (Nat + native Bool leaves) or
  ## `seq[Option[float64]]` (List of Option of Float) gets the same
  ## recursive validation and codec a manual `runtimeTypeWitness`
  ## declaration would select, without the declaration.
  ##
  ## Derivation is deliberately conservative -- it never guesses:
  ## - a leaf carrier shared by two mappings (`int` for both Nat and
  ##   Bool-as-int) is ambiguous and derives nothing; the explicit
  ##   witness remains the way to choose;
  ## - a derived carrier that collides with an explicit witness, a
  ##   leaf/codec carrier, or another derived shape is dropped, so
  ##   explicit declarations always win and ambiguity stays opaque;
  ## - Vec does not compose: its `seq` carrier cannot carry the
  ##   length index a witness would have to name, and `array`
  ##   lengths are not enumerable here;
  ## - indexed families compose only when unindexed (no index for
  ##   the witness to name); parameterized/indexed families, Pi
  ##   carriers, and dependent Sigma tails do not derive;
  ## - composition is bounded by total shape size (leaf = 1,
  ##   Option/List add 1, Sig adds both components plus 1) and a
  ##   total count cap, so dispatch branch generation stays bounded.
  ##   Shapes past the bound keep the existing opaque pass-through.
  type Shape = tuple[eponymType, carrier: NimNode, size: int]
  proc carrierKey(carrier: NimNode): string =
    ## Repr key with the one alias pair that would otherwise hide
    ## ambiguity: Nim `float` is `float64`.
    result = carrier.repr.replace("float]", "float64]")
      .replace("float,", "float64,").replace("float)", "float64)")
      .replace(": float", ": float64")
    if result == "float": result = "float64"
  var optionFamily = ""
  var listFamily = ""
  var optionAmbiguous = false
  var listAmbiguous = false
  for mapping in mappings:
    if mapping.isRuntimeOption:
      if optionFamily.len > 0 and optionFamily != mapping.eponymName:
        optionAmbiguous = true
      optionFamily = mapping.eponymName
    if mapping.isRuntimeList:
      if listFamily.len > 0 and listFamily != mapping.eponymName:
        listAmbiguous = true
      listFamily = mapping.eponymName
  if optionAmbiguous: optionFamily = ""
  if listAmbiguous: listFamily = ""
  # Carriers already spoken for: explicit witnesses and every
  # non-container mapping. A derived shape landing on one is dropped.
  var takenCarriers = initHashSet[string]()
  for mapping in mappings:
    if mapping.isRuntimeVector or mapping.isRuntimeList or
        mapping.isRuntimeOption or mapping.isRuntimeVariant:
      continue
    if isSyntheticGenericRuntimeType(mapping): continue
    if mapping.nimType.isNil: continue
    let carrier = carrierKey(mapping.nimType)
    if carrier.len > 0: takenCarriers.incl(carrier)
  var leaves: seq[Shape] = @[]
  for mapping in mappings:
    if mapping.isRuntimeTypeWitness or mapping.isRuntimeVector or
        mapping.isRuntimeList or mapping.isRuntimeOption or
        mapping.isRuntimeVariant or mapping.isRuntimeIndexedNat or
        mapping.isRuntimeCExpr:
      continue
    if isSyntheticGenericRuntimeType(mapping): continue
    if mapping.nimType.isNil or mapping.eponymName.len == 0: continue
    if mapping.isRuntimeCodec and not mapping.isGenericTypeWitnessable:
      continue
    if mapping.isRuntimeIndexedFamily and
        (mapping.runtimeIndexedFamilyHasIndex or
         mapping.runtimeIndexedFamilyParameterCount > 0 or
         mapping.isRuntimeIndexedFamilyGroup):
      continue
    let carrier = carrierKey(mapping.nimType)
    if carrier.len == 0: continue
    var carrierCount = 0
    for other in mappings:
      if other.isRuntimeVector or other.isRuntimeList or
          other.isRuntimeOption or other.isRuntimeVariant:
        continue
      if isSyntheticGenericRuntimeType(other): continue
      if not other.nimType.isNil and carrierKey(other.nimType) == carrier:
        inc carrierCount
    if carrierCount != 1: continue
    leaves.add((ident(mapping.eponymName),
      copyNimTree(mapping.nimType), 1))
  if leaves.len == 0: return @[]
  const maxShapeSize = 4
  const maxDerived = 96
  var shapes = leaves
  var candidates: seq[Shape] = @[]
  var derivedByCarrier = initTable[string, string]()
  var poisonedCarriers = initHashSet[string]()
  proc offer(shape: Shape, candidates: var seq[Shape],
      shapes: var seq[Shape]) =
    let carrier = carrierKey(shape.carrier)
    let eponym = shape.eponymType.repr
    if carrier in takenCarriers or carrier in poisonedCarriers: return
    if carrier in derivedByCarrier:
      if derivedByCarrier[carrier] != eponym:
        poisonedCarriers.incl(carrier)
      return
    derivedByCarrier[carrier] = eponym
    shapes.add(shape)
    candidates.add(shape)
  for size in 2 .. maxShapeSize:
    let base = shapes
    if optionFamily.len > 0 or listFamily.len > 0:
      for shape in base:
        if shape.size != size - 1: continue
        if optionFamily.len > 0:
          offer((newTree(nnkBracketExpr, ident(optionFamily),
              copyNimTree(shape.eponymType)),
            newTree(nnkBracketExpr, ident"Option",
              copyNimTree(shape.carrier)), size), candidates, shapes)
        if listFamily.len > 0:
          offer((newTree(nnkBracketExpr, ident(listFamily),
              copyNimTree(shape.eponymType)),
            newTree(nnkBracketExpr, ident"seq",
              copyNimTree(shape.carrier)), size), candidates, shapes)
    for first in base:
      for second in base:
        if first.size + second.size + 1 != size: continue
        let eponymType = newCall(ident"Sig",
          copyNimTree(first.eponymType), copyNimTree(second.eponymType))
        offer((eponymType,
          newTree(nnkTupleTy,
            newTree(nnkIdentDefs, ident"first",
              copyNimTree(first.carrier), newEmptyNode()),
            newTree(nnkIdentDefs, ident"second",
              copyNimTree(second.carrier), newEmptyNode())), size),
          candidates, shapes)
  # Emit bounded dispatch branches, smallest shapes first and
  # validation-bearing shapes (mentioning Nat/Bool leaves, whose
  # scalar domains are what derivation protects) ahead of pure
  # transport shapes of the same size. Ambiguous carriers drop out.
  candidates = candidates.filterIt(
    carrierKey(it.carrier) notin poisonedCarriers)
  candidates.sort(proc(a, b: Shape): int =
    if a.size != b.size: return cmp(a.size, b.size)
    let aValidates = mentionsName(a.eponymType, "Nat") or
      mentionsName(a.eponymType, "Bool")
    let bValidates = mentionsName(b.eponymType, "Nat") or
      mentionsName(b.eponymType, "Bool")
    if aValidates != bValidates: return if aValidates: -1 else: 1
    cmp(a.carrier.repr, b.carrier.repr))
  for shape in candidates:
    if result.len >= maxDerived: break
    result.add(HostRuntimeType(eponymName: "",
      nimType: copyNimTree(shape.carrier), isRuntimeTypeWitness: true,
      isDerivedTypeWitness: true,
      eponymType: copyNimTree(shape.eponymType),
      isGenericTypeWitnessable: true))

proc indexedFamilyPayloadBranch(node: NimNode, ctorIndex,
    constructorCount: int): NimNode =
  result = newCall(bindSym"runtimeIndexedFamilyPayload", node)
  for _ in 0 ..< ctorIndex:
    result = newDotExpr(result, ident"b")
  if ctorIndex < constructorCount - 1:
    result = newDotExpr(result, ident"a")

proc indexedFamilyPayloadValue(mapping: HostRuntimeType,
    ctorIndex: int, fields: seq[NimNode],
    nodeType: NimNode = nil): NimNode =
  var tupleValue = newNimNode(nnkTupleConstr)
  for field in fields: tupleValue.add(field)
  var layers: seq[NimNode] = @[]
  var layout = if nodeType.isNil: mapping.nimType[2] else: nodeType[2]
  while layout.kind == nnkBracketExpr and layout.len == 3 and
      layout[0].kind in {nnkIdent, nnkSym} and $layout[0] == "RuntimeEither":
    layers.add(layout)
    layout = layout[2]
  result = tupleValue
  if ctorIndex < layers.len:
    result = newTree(nnkObjConstr, layers[ctorIndex],
      newTree(nnkExprColonExpr, ident"isA", newLit(true)),
      newTree(nnkExprColonExpr, ident"a", result))
  for layer in countdown(ctorIndex - 1, 0):
    result = newTree(nnkObjConstr, layers[layer],
      newTree(nnkExprColonExpr, ident"isA", newLit(false)),
      newTree(nnkExprColonExpr, ident"b", result))

proc indexedFamilyAppliedType(globals, familyName, index: NimNode,
    hasIndex: bool, indexIsBool = false,
    parameterValues: seq[NimNode] = @[]): NimNode =
  let familyValue = newCall(bindSym"runtimeGlobalValue", globals, familyName)
  if not hasIndex and parameterValues.len == 0: return familyValue
  var typeArgs = newNimNode(nnkBracket)
  for parameterValue in parameterValues:
    typeArgs.add(parameterValue)
  if hasIndex:
    let indexValue = if indexIsBool:
        newCall(bindSym"boolToValue",
          newTree(nnkInfix, ident"!=", copyNimTree(index), newLit(0)),
          globals)
      else:
        newCall(bindSym"natToValue", index, globals)
    typeArgs.add(indexValue)
  newCall(bindSym"callRuntimeValue", familyValue, typeArgs)

proc indexedFamilyCodecExpr(eponymType, value: NimNode, toValue: bool,
    mapping: HostRuntimeType, mappings: seq[HostRuntimeType],
    records: seq[HostRecord], globals: NimNode,
    allowDependentSigma: bool,
    indexOverrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  let indexAst = runtimeIndexedNatIndexAst(eponymType, mapping.eponymName,
    mapping.runtimeIndexedFamilyParameterCount)
  if not indexedFamilySurfaceShapeOk(mapping, eponymType, indexAst): return nil
  let outerIndex = if not mapping.runtimeIndexedFamilyHasIndex: newLit(0)
    elif mapping.runtimeIndexedFamilyIndexIsBool:
      runtimeBoolFamilyIndexExpr(indexAst, indexOverrides)
    else: runtimeNatIndexExpr(indexAst, indexOverrides)
  if outerIndex.isNil: return nil
  let parameterAsts = runtimeIndexedFamilyParameterAsts(eponymType, mapping)
  if parameterAsts.len != mapping.runtimeIndexedFamilyParameterCount:
    return nil
  var parameterHostTypes: seq[NimNode] = @[]
  for parameterAst in parameterAsts:
    let hostType = runtimeFamilyParameterHostType(parameterAst, mappings,
      records)
    if hostType.isNil: return nil
    parameterHostTypes.add(hostType)
  let nodeType = indexedFamilyNodeType(mapping, eponymType, mappings,
    records)
  if nodeType.isNil: return nil
  proc instantiatedFieldType(fieldType: NimNode): NimNode =
    if parameterAsts.len == 0: fieldType
    else: substIndexedFamilyParameterNames(fieldType,
      mapping.runtimeIndexedFamilyParameterNames, parameterAsts)
  proc instantiatedHostFieldType(hostFieldType: NimNode): NimNode =
    if parameterHostTypes.len == 0: hostFieldType
    else: substIndexedFamilyParameters(hostFieldType, parameterHostTypes)
  proc parameterTypeValues(globalsNode: NimNode): seq[NimNode] =
    ## Represented type values for every parameter instantiation,
    ## or empty when any has no represented form (the caller then
    ## fails closed for a parameterized family).
    for parameterAst in parameterAsts:
      let parameterValue = runtimeRepresentedTypeValueExpr(parameterAst,
        globalsNode, mappings, indexOverrides)
      if parameterValue.isNil: return @[]
      result.add(parameterValue)
  let familyName = newLit(mapping.eponymName)
  let constructorCount = mapping.runtimeIndexedFamilyConstructorNames.len
  if constructorCount == 0: return nil
  # Higher-order payloads (#581) store a closure; there is no
  # Value encoding of a function, so the codec fails closed.
  for hoFields in mapping.runtimeIndexedFamilyHoPayloadFieldIndices:
    if hoFields.len > 0: return nil
  for hoTeles in
      mapping.runtimeIndexedFamilyContainerPayloadHoTeleIsBool:
    for hoTele in hoTeles:
      if hoTele.len > 0: return nil
  # Nested-inductive wrapper payloads (#581) store the wrapper
  # node type-erased, and a container-of-other-family leaf
  # (recorded in the same entries at layer -1) would need the
  # other family's codec; the Value codec fails closed for
  # both, like higher-order payloads. Typed and direct
  # boundaries validate through the descriptor walk.
  if mapping
      .runtimeIndexedFamilyContainerPayloadWrapperNames.len > 0:
    return nil
  proc memberIndexIsBool(memberName: string): bool =
    ## A mutual group may mix Nat- and Bool-indexed members (#867);
    ## codec index conversion follows the constructor's own family,
    ## not the mapping the codec was entered through.
    for candidate in mappings:
      if candidate.eponymName == memberName and
          candidate.isRuntimeIndexedFamily:
        return candidate.runtimeIndexedFamilyIndexIsBool
    mapping.runtimeIndexedFamilyIndexIsBool
  proc memberHasIndex(memberName: string): bool =
    ## Likewise an unindexed member (#867) applies no index
    ## argument in its represented type.
    for candidate in mappings:
      if candidate.eponymName == memberName and
          candidate.isRuntimeIndexedFamily:
        return candidate.runtimeIndexedFamilyHasIndex
    mapping.runtimeIndexedFamilyHasIndex

  if toValue:
    let encodeName = genSym(nskProc, "encodeIndexedFamilyValue")
    let nodeSym = genSym(nskParam, "indexedFamilyNode")
    let expectedFamilySym = genSym(nskParam, "indexedFamilyExpectedFamily")
    let expectedSym = genSym(nskParam, "indexedFamilyExpectedIndex")
    let globalsSym = genSym(nskParam, "indexedFamilyGlobals")
    let nodeIndex = genSym(nskLet, "indexedFamilyNodeIndex")
    var body = newStmtList()
    # Build the recursive guard using the same family mapping but substitute
    # the expected index with this node's runtime index.
    if mapping.isRuntimeIndexedFamilyGroup:
      var groupGuard = newNimNode(nnkCaseStmt)
      groupGuard.add(expectedFamilySym)
      for familyTag, familyMember in
          mapping.runtimeIndexedFamilyMemberNames:
        var familyMapping: HostRuntimeType
        var found = false
        for candidate in mappings:
          if candidate.eponymName == familyMember and
              candidate.isRuntimeIndexedFamilyGroup:
            familyMapping = candidate
            found = true
            break
        if not found: return nil
        # Group members share the parameter telescope (#867), so
        # the outer position's parameter arguments instantiate
        # every member's guard type.
        var localType = newCall(ident(familyMember))
        for parameterAst in parameterAsts:
          localType.add(copyNimTree(parameterAst))
        if familyTag >= mapping.runtimeIndexedFamilyMemberHasIndex.len or
            mapping.runtimeIndexedFamilyMemberHasIndex[familyTag]:
          localType.add(expectedSym)
        let nodeGuard = runtimeIndexedNatGuardExpr(localType, nodeSym,
          mappings, records, @[("runtimeIndexedFamilyIndex", expectedSym)],
          validateChildren = false)
        if nodeGuard.isNil: return nil
        groupGuard.add(newTree(nnkOfBranch, newLit(familyTag),
          newStmtList(nodeGuard)))
      groupGuard.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family group has an unknown family tag"))))))
      body.add(groupGuard)
    else:
      let localType = if mapping.runtimeIndexedFamilyHasIndex or
            parameterAsts.len > 0:
          var localCall = newCall(ident(mapping.eponymName))
          for parameterAst in parameterAsts:
            localCall.add(copyNimTree(parameterAst))
          if mapping.runtimeIndexedFamilyHasIndex:
            localCall.add(expectedSym)
          localCall
        else: ident(mapping.eponymName)
      let nodeGuard = runtimeIndexedNatGuardExpr(localType, nodeSym, mappings,
        records, @[("runtimeIndexedFamilyIndex", expectedSym)],
        validateChildren = false)
      if nodeGuard.isNil: return nil
      body.add(nodeGuard)
    body.add(newLetStmt(nodeIndex,
      newCall(bindSym"runtimeIndexedFamilyIndex", nodeSym)))
    var dispatch = newNimNode(nnkCaseStmt)
    dispatch.add(newCall(bindSym"runtimeIndexedFamilyConstructor", nodeSym))
    for ctorIndex, ctorName in mapping.runtimeIndexedFamilyConstructorNames:
      let argCount = mapping.runtimeIndexedFamilyArgumentCounts[ctorIndex]
      let indexPosition =
        mapping.runtimeIndexedFamilyIndexArgumentPositions[ctorIndex]
      let payloadPositions =
        mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
      let recursivePositions =
        mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ctorIndex]
      let payload = indexedFamilyPayloadBranch(nodeSym, ctorIndex,
        constructorCount)
      var convertedPayloads: seq[NimNode] = @[]
      var branch = newStmtList()
      let indexBinder =
        mapping.runtimeIndexedFamilyIndexBinderNames[ctorIndex]
      var fieldOverrides = indexOverrides
      if indexBinder.len > 0:
        fieldOverrides.add((indexBinder, nodeIndex))
      for argumentPosition in
          mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
        let binderName =
          mapping.runtimeIndexedFamilyNatArgumentBinderNames[ctorIndex][
            argumentPosition]
        if binderName.len > 0 and argumentPosition != indexPosition:
          fieldOverrides.add((binderName,
            newCall(bindSym"runtimeIndexedFamilyNatArgument", nodeSym,
              newLit(argumentPosition))))
      proc encodeDescriptorCode(expr: RuntimeNatIndexExpr,
          fieldPosition: int, sigmaOther: NimNode): NimNode =
        ## Descriptor index from the node's stored scalar
        ## arguments; the Sigma binder leaf (argument position ==
        ## field position) reads the other component value.
        case expr.kind
        of rnieLiteral:
          newLit(expr.literal)
        of rnieArgument:
          if expr.argumentPosition < fieldPosition:
            newCall(bindSym"runtimeIndexedFamilyNatArgument", nodeSym,
              newLit(expr.argumentPosition))
          elif expr.argumentPosition == fieldPosition and
              not sigmaOther.isNil:
            copyNimTree(sigmaOther)
          else:
            nil
        of rniePayloadArgument:
          # Payload leaf (#581): the stored payload field feeds
          # the callee, exactly as at the typed/direct boundaries.
          let fieldIndex = payloadPositions.find(expr.argumentPosition)
          if fieldIndex < 0: return nil
          newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
        of rnieSuc, rnieNot:
          if expr.operand.isNil: return nil
          let operand = encodeDescriptorCode(expr.operand[],
            fieldPosition, sigmaOther)
          if operand.isNil: return nil
          if expr.kind == rnieSuc:
            newCall(bindSym"natIndexSucc", operand)
          else:
            newCall(bindSym"boolIndexNot", operand)
        of rnieAdd, rnieMul, rnieMin:
          if expr.left.isNil or expr.right.isNil: return nil
          let left = encodeDescriptorCode(expr.left[], fieldPosition,
            sigmaOther)
          let right = encodeDescriptorCode(expr.right[], fieldPosition,
            sigmaOther)
          if left.isNil or right.isNil: return nil
          if expr.kind == rnieAdd:
            newCall(bindSym"natIndexAdd", left, right)
          elif expr.kind == rnieMul:
            newCall(bindSym"natIndexMul", left, right)
          else:
            newCall(bindSym"natIndexMin", left, right)
        of rnieIf:
          if expr.condition.isNil or expr.thenIndex.isNil or
              expr.elseIndex.isNil: return nil
          let condition = encodeDescriptorCode(expr.condition[],
            fieldPosition, sigmaOther)
          let thenIndex = encodeDescriptorCode(expr.thenIndex[],
            fieldPosition, sigmaOther)
          let elseIndex = encodeDescriptorCode(expr.elseIndex[],
            fieldPosition, sigmaOther)
          if condition.isNil or thenIndex.isNil or elseIndex.isNil:
            return nil
          newCall(bindSym"natIndexCond", condition, thenIndex, elseIndex)
        of rnieCall:
          if expr.calleeName notin indexHelperReprProcs: return nil
          var call = newCall(ident(indexHelperReprProcs[expr.calleeName]))
          for i, arg in expr.callArgs:
            if arg.isNil: return nil
            let argCode = encodeDescriptorCode(arg[], fieldPosition,
              sigmaOther)
            if argCode.isNil: return nil
            call.add(definedIndexCallArgCode(
              hasNativeBoolMapping(mappings),
              i < expr.callArgIsBool.len and expr.callArgIsBool[i],
              argCode))
          definedIndexCallResultCode(hasNativeBoolMapping(mappings),
            expr.callResultIsBool, call, expr.callResultIsPayload)
        of rnieConstructor:
          var argCodes: seq[NimNode] = @[]
          for arg in expr.ctorArgs:
            if arg.isNil: return nil
            let argCode = encodeDescriptorCode(arg[], fieldPosition,
              sigmaOther)
            if argCode.isNil: return nil
            argCodes.add(argCode)
          descriptorConstructorCode(expr, argCodes,
            hasNativeBoolMapping(mappings))
        of rniePlaceholder:
          ident(expr.placeholderName)
        of rnieElim:
          if expr.elimZero.isNil: return nil
          let zero = encodeDescriptorCode(expr.elimZero[],
            fieldPosition, sigmaOther)
          if zero.isNil: return nil
          if expr.elimHead == "eqElim": return zero
          if expr.elimStep.isNil or expr.elimScrut.isNil: return nil
          let step = encodeDescriptorCode(expr.elimStep[],
            fieldPosition, sigmaOther)
          let scrut = encodeDescriptorCode(expr.elimScrut[],
            fieldPosition, sigmaOther)
          if step.isNil or scrut.isNil: return nil
          descriptorElimCode(expr, zero, step, scrut)
      for fieldIndex, argPosition in payloadPositions:
        let fieldType = instantiatedFieldType(
          mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][fieldIndex])
        let hostFieldType = instantiatedHostFieldType(
          mapping.runtimeIndexedFamilyPayloadTypes[ctorIndex][fieldIndex])
        let fieldValue = newDotExpr(copyNimTree(payload),
          ident("field" & $fieldIndex))
        let containerIx = mapping.
          runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex].
          find(fieldIndex)
        var converted: NimNode
        if containerIx >= 0:
          # Nested container payload (#581): elements encode
          # through this same recursive encoder at the descriptor
          # expected index -- regenerating a codec for the element
          # type would recurse at macro time without bound.
          let containerKind = mapping.
            runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
              containerIx]
          let targetTag = mapping.
            runtimeIndexedFamilyContainerPayloadFamilies[ctorIndex][
              containerIx]
          let targetName = if mapping.isRuntimeIndexedFamilyGroup:
              mapping.runtimeIndexedFamilyMemberNames[targetTag]
            else: mapping.eponymName
          let chain = containerPayloadChainOf(mapping, ctorIndex,
            containerIx)
          if chain.len > 1:
            # Deep container chain (#581): reconstruct the
            # checked container, then encode layer by layer;
            # leaves encode through this same recursive encoder
            # at the descriptor expected index (Sigma binder
            # placeholders bound per element).
            let chainOtherKinds =
              containerPayloadChainOtherKindsOf(mapping, ctorIndex,
                containerIx)
            let chainVecLengths =
              containerPayloadChainVecLengthsOf(mapping, ctorIndex,
                containerIx)
            let nativeBool = hasNativeBoolMapping(mappings)
            let expectedCode = encodeDescriptorCode(mapping.
              runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
                containerIx], argPosition, nil)
            if expectedCode.isNil: return nil
            let parameterValues = parameterTypeValues(globalsSym)
            if parameterValues.len != parameterAsts.len: return nil
            proc innerAstOf(layer: int, ast: NimNode): NimNode =
              case chain[layer]
              of containerPayloadOption:
                runtimeOptionElementType(ast, "Option")
              of containerPayloadList:
                runtimeListElementType(ast, "List")
              of containerPayloadVec:
                runtimeVectorComponents(ast, "Vec").elementType
              of containerPayloadSigmaSecond:
                runtimeSigmaComponents(ast,
                  allowDependent = true).second
              of containerPayloadSigmaFirst:
                runtimeSigmaComponents(ast,
                  allowDependent = true).first
              else: nil
            proc otherAstOf(layer: int, ast: NimNode): NimNode =
              let sigma = runtimeSigmaComponents(ast,
                allowDependent = true)
              if chain[layer] == containerPayloadSigmaSecond:
                sigma.first
              else:
                sigma.second
            proc otherHostOf(layer: int): NimNode =
              if layer == 0 and hostFieldType.kind == nnkTupleTy and
                  hostFieldType.len == 2:
                hostFieldType[if chain[0] ==
                    containerPayloadSigmaFirst: 1 else: 0][1]
              else:
                containerOtherCarrier(chainOtherKinds[layer],
                  nativeBool)
            proc exactPlaceholderName(code: NimNode): string =
              ## The Sigma placeholder name when `code` is exactly
              ## that placeholder ident, else "".
              if code.kind in {nnkIdent, nnkSym} and
                  ($code).startsWith("eponymContainerSigma"):
                $code
              else:
                ""
            proc mentionsPlaceholder(code: NimNode): bool =
              if exactPlaceholderName(code).len > 0: return true
              for child in code:
                if mentionsPlaceholder(child): return true
              false
            proc indexValueCode(code, globalsNode: NimNode): NimNode =
              ## Index as a runtime Value: an exact Sigma
              ## placeholder reads the dependent-Sigma callback's
              ## argument Value (a neutral, not a Nat literal, so
              ## `valueToNat` on it would fail); arithmetic over a
              ## placeholder has no represented type here and
              ## returns nil (the caller omits the element type).
              let placeholder = exactPlaceholderName(code)
              if placeholder.len > 0:
                return ident(placeholder & "Value")
              if mentionsPlaceholder(code): return nil
              newCall(bindSym"natToValue", copyNimTree(code),
                globalsNode)
            proc typeValueOf(layer: int, ast: NimNode,
                globalsNode: NimNode): NimNode =
              ## Represented type of the value at `layer`, for
              ## container constructor type arguments.
              if layer >= chain.len:
                let placeholder = exactPlaceholderName(expectedCode)
                if placeholder.len > 0 and
                    memberHasIndex(targetName):
                  var typeArgs = newNimNode(nnkBracket)
                  for parameterValue in parameterValues:
                    typeArgs.add(parameterValue)
                  typeArgs.add(ident(placeholder & "Value"))
                  return newCall(bindSym"callRuntimeValue",
                    newCall(bindSym"runtimeGlobalValue",
                      globalsNode, newLit(targetName)), typeArgs)
                if mentionsPlaceholder(expectedCode): return nil
                return indexedFamilyAppliedType(globalsNode,
                  newLit(targetName), copyNimTree(expectedCode),
                  memberHasIndex(targetName),
                  memberIndexIsBool(targetName), parameterValues)
              case chain[layer]
              of containerPayloadOption, containerPayloadList:
                let inner = typeValueOf(layer + 1,
                  innerAstOf(layer, ast), globalsNode)
                if inner.isNil: return nil
                newCall(bindSym"callRuntimeValue",
                  newCall(bindSym"runtimeGlobalValue", globalsNode,
                    newLit(if chain[layer] ==
                        containerPayloadOption: "Option"
                      else: "List")),
                  newTree(nnkBracket, inner))
              of containerPayloadVec:
                let inner = typeValueOf(layer + 1,
                  innerAstOf(layer, ast), globalsNode)
                let lengthCode = encodeDescriptorCode(
                  chainVecLengths[layer], argPosition, nil)
                if inner.isNil or lengthCode.isNil: return nil
                let lengthValue = indexValueCode(lengthCode,
                  globalsNode)
                if lengthValue.isNil: return nil
                newCall(bindSym"callRuntimeValue",
                  newCall(bindSym"runtimeGlobalValue", globalsNode,
                    newLit("Vec")),
                  newTree(nnkBracket, inner, lengthValue))
              of containerPayloadSigmaSecond:
                let otherAst = otherAstOf(layer, ast)
                let domain = if chainOtherKinds[layer] == 0:
                    newCall(bindSym"runtimeGlobalValue",
                      globalsNode, newLit("Nat"))
                  elif chainOtherKinds[layer] == 1:
                    newCall(bindSym"runtimeGlobalValue",
                      globalsNode, newLit("Bool"))
                  else:
                    runtimeRepresentedTypeValueExpr(otherAst,
                      globalsNode, mappings, fieldOverrides)
                if domain.isNil: return nil
                let argumentSym = genSym(nskParam,
                  "containerSigmaArgument")
                let codomain = typeValueOf(layer + 1,
                  innerAstOf(layer, ast), globalsNode)
                if codomain.isNil: return nil
                let callback = newProc(params = @[bindSym"Value",
                  newIdentDefs(argumentSym, bindSym"Value",
                    newEmptyNode())],
                  body = newStmtList(
                    newLetStmt(
                      ident(containerSigmaPlaceholder(layer) &
                        "Value"),
                      copyNimTree(argumentSym)),
                    codomain))
                newCall(bindSym"runtimeDependentSigmaType", domain,
                  globalsNode, callback)
              of containerPayloadSigmaFirst:
                let domain = typeValueOf(layer + 1,
                  innerAstOf(layer, ast), globalsNode)
                let codomain = runtimeRepresentedTypeValueExpr(
                  otherAstOf(layer, ast), globalsNode, mappings,
                  fieldOverrides)
                if domain.isNil or codomain.isNil: return nil
                newCall(bindSym"runtimeSigmaType", domain, codomain)
              else:
                nil
            proc encodeLayer(layer: int, value, ast,
                globalsNode: NimNode): NimNode =
              if layer >= chain.len:
                if mapping.isRuntimeIndexedFamilyGroup:
                  return newCall(encodeName, value, newLit(targetTag),
                    copyNimTree(expectedCode), globalsNode)
                return newCall(encodeName, value,
                  copyNimTree(expectedCode), globalsNode)
              case chain[layer]
              of containerPayloadOption, containerPayloadList,
                  containerPayloadVec:
                let innerAst = innerAstOf(layer, ast)
                if innerAst.isNil: return nil
                let itemSym = genSym(nskParam, "containerCodecItem")
                let itemGlobalsSym = genSym(nskParam,
                  "containerCodecGlobals")
                let encodedItem = encodeLayer(layer + 1, itemSym,
                  innerAst, itemGlobalsSym)
                if encodedItem.isNil: return nil
                let encoder = newProc(params = @[
                  bindSym"RuntimeValue",
                  newIdentDefs(itemSym,
                    containerChainLayerType(chain, chainOtherKinds,
                      layer + 1, nodeType, nativeBool,
                      containerPayloadHoTeleOf(mapping, ctorIndex,
                        containerIx), @[],
                      containerHoTeleCarriersOf(mapping, ctorIndex,
                        containerIx)),
                    newEmptyNode()),
                  newIdentDefs(itemGlobalsSym, bindSym"Globals",
                    newEmptyNode())],
                  body = newStmtList(encodedItem))
                let elementTypeValue = typeValueOf(layer + 1,
                  innerAst, globalsNode)
                case chain[layer]
                of containerPayloadOption:
                  if elementTypeValue.isNil:
                    newCall(bindSym"optionToValue", value,
                      globalsNode, newLit("Option"), encoder)
                  else:
                    newCall(bindSym"optionToValue", value,
                      globalsNode, newLit("Option"), encoder,
                      elementTypeValue)
                of containerPayloadList:
                  if elementTypeValue.isNil:
                    newCall(bindSym"seqToListValue", value,
                      globalsNode, newLit("List"), encoder)
                  else:
                    newCall(bindSym"seqToListValue", value,
                      globalsNode, newLit("List"), encoder,
                      elementTypeValue)
                else:
                  let lengthCode = encodeDescriptorCode(
                    chainVecLengths[layer], argPosition, nil)
                  if lengthCode.isNil: return nil
                  if elementTypeValue.isNil:
                    newCall(bindSym"seqToVecValue", value,
                      lengthCode, globalsNode, newLit("Vec"),
                      encoder)
                  else:
                    newCall(bindSym"seqToVecValue", value,
                      lengthCode, globalsNode, newLit("Vec"),
                      encoder, elementTypeValue)
              of containerPayloadSigmaSecond,
                  containerPayloadSigmaFirst:
                let memberFirst = chain[layer] ==
                  containerPayloadSigmaFirst
                let otherValue = newTree(nnkBracketExpr,
                  copyNimTree(value), newLit(if memberFirst: 1
                    else: 0))
                let otherConverted = runtimeValueConversionExpr(
                  otherAstOf(layer, ast), otherHostOf(layer),
                  otherValue, true, mappings, records, globalsNode,
                  allowDependentSigma, fieldOverrides)
                if otherConverted.isNil: return nil
                let memberConverted = encodeLayer(layer + 1,
                  newTree(nnkBracketExpr, copyNimTree(value),
                    newLit(if memberFirst: 0 else: 1)),
                  innerAstOf(layer, ast), globalsNode)
                if memberConverted.isNil: return nil
                let pair = if memberFirst:
                    newCall(bindSym"pairValue", memberConverted,
                      otherConverted)
                  else:
                    newCall(bindSym"pairValue", otherConverted,
                      memberConverted)
                if memberFirst:
                  pair
                else:
                  let canonicalOther = containerOtherCanonicalCode(
                    chainOtherKinds[layer], nativeBool,
                    copyNimTree(otherValue))
                  let placeholderValue =
                    if chainOtherKinds[layer] == 1:
                      newCall(bindSym"boolToValue",
                        newTree(nnkInfix, ident"!=",
                          copyNimTree(canonicalOther), newLit(0)),
                        globalsNode)
                    else:
                      newCall(bindSym"natToValue",
                        copyNimTree(canonicalOther), globalsNode)
                  newTree(nnkBlockExpr, newEmptyNode(),
                    newStmtList(
                      newLetStmt(
                        ident(containerSigmaPlaceholder(layer)),
                        canonicalOther),
                      newLetStmt(
                        ident(containerSigmaPlaceholder(layer) &
                          "Value"),
                        placeholderValue),
                      pair))
              else:
                nil
            let reconstructed = containerPayloadReconstructChainCode(
              chain, chainOtherKinds, fieldValue, nodeType,
              nativeBool,
              containerPayloadHoTeleOf(mapping, ctorIndex,
                containerIx), nil, @[],
              containerHoTeleCarriersOf(mapping, ctorIndex,
                containerIx))
            converted = encodeLayer(0, reconstructed, fieldType,
              globalsSym)
            if converted.isNil: return nil
            convertedPayloads.add(converted)
            continue
          let sigmaOtherValue = if containerKind ==
              containerPayloadSigmaSecond:
              newDotExpr(copyNimTree(fieldValue), ident"field0")
            else: nil
          let expectedCode = encodeDescriptorCode(mapping.
            runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
              containerIx], argPosition, sigmaOtherValue)
          if expectedCode.isNil: return nil
          let parameterValues = parameterTypeValues(globalsSym)
          if parameterValues.len != parameterAsts.len: return nil
          let elementTypeValue = indexedFamilyAppliedType(globalsSym,
            newLit(targetName), copyNimTree(expectedCode),
            memberHasIndex(targetName), memberIndexIsBool(targetName),
            parameterValues)
          let itemSym = genSym(nskParam, "containerCodecItem")
          let itemGlobalsSym = genSym(nskParam, "containerCodecGlobals")
          let encodeItem = if mapping.isRuntimeIndexedFamilyGroup:
              newCall(encodeName, itemSym, newLit(targetTag),
                copyNimTree(expectedCode), itemGlobalsSym)
            else:
              newCall(encodeName, itemSym, copyNimTree(expectedCode),
                itemGlobalsSym)
          let encoder = newProc(params = @[bindSym"RuntimeValue",
            newIdentDefs(itemSym, copyNimTree(nodeType), newEmptyNode()),
            newIdentDefs(itemGlobalsSym, bindSym"Globals",
              newEmptyNode())],
            body = newStmtList(encodeItem))
          let reconstructed = containerPayloadReconstructCode(
            containerKind, fieldValue, nodeType)
          case containerKind
          of containerPayloadOption:
            converted = newCall(bindSym"optionToValue", reconstructed,
              globalsSym, newLit("Option"), encoder, elementTypeValue)
          of containerPayloadList:
            converted = newCall(bindSym"seqToListValue", reconstructed,
              globalsSym, newLit("List"), encoder, elementTypeValue)
          of containerPayloadVec:
            let lengthCode = encodeDescriptorCode(mapping.
              runtimeIndexedFamilyContainerPayloadVecLengths[ctorIndex][
                containerIx], argPosition, nil)
            if lengthCode.isNil: return nil
            converted = newCall(bindSym"seqToVecValue", reconstructed,
              lengthCode, globalsSym, newLit("Vec"), encoder,
              elementTypeValue)
          else:
            # Sigma: other component converts ordinarily; the
            # member encodes through the recursive encoder.
            let sigma = runtimeSigmaComponents(fieldType,
              allowDependent = true)
            if sigma.first.isNil or hostFieldType.kind != nnkTupleTy or
                hostFieldType.len != 2:
              return nil
            let memberFirst = containerKind ==
              containerPayloadSigmaFirst
            let otherAst = if memberFirst: sigma.second
              else: sigma.first
            let otherHost = hostFieldType[
              if memberFirst: 1 else: 0][1]
            let otherValue = newDotExpr(copyNimTree(fieldValue),
              ident(if memberFirst: "field1" else: "field0"))
            let otherConverted = runtimeValueConversionExpr(otherAst,
              otherHost, otherValue, true, mappings, records,
              globalsSym, allowDependentSigma, fieldOverrides)
            if otherConverted.isNil: return nil
            let memberNode = newTree(nnkBracketExpr, reconstructed,
              newLit(if memberFirst: 0 else: 1))
            let memberConverted = if mapping.
                isRuntimeIndexedFamilyGroup:
                newCall(encodeName, memberNode, newLit(targetTag),
                  copyNimTree(expectedCode), globalsSym)
              else:
                newCall(encodeName, memberNode,
                  copyNimTree(expectedCode), globalsSym)
            converted = if memberFirst:
                newCall(bindSym"pairValue", memberConverted,
                  otherConverted)
              else:
                newCall(bindSym"pairValue", otherConverted,
                  memberConverted)
        else:
          converted = runtimeValueConversionExpr(fieldType,
            hostFieldType, fieldValue, true, mappings, records,
            globalsSym, allowDependentSigma, fieldOverrides)
        if converted.isNil: return nil
        convertedPayloads.add(converted)
      var encodedChildren = initTable[int, NimNode]()
      for childIndex, argPosition in recursivePositions:
        let child = newCall(bindSym"runtimeIndexedFamilyChild", nodeSym,
          newLit(childIndex))
        let childIndexValue = newCall(
          bindSym"runtimeIndexedFamilyChildExpectedIndex", nodeSym,
          newLit(childIndex))
        if mapping.isRuntimeIndexedFamilyGroup:
          let childFamilyTag =
            mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[ctorIndex][
              childIndex]
          encodedChildren[argPosition] = newCall(encodeName, child,
            newLit(childFamilyTag), childIndexValue, globalsSym)
        else:
          encodedChildren[argPosition] = newCall(encodeName, child,
            childIndexValue, globalsSym)
      var args = newNimNode(nnkBracket)
      if parameterAsts.len > 0:
        let parameterValues = parameterTypeValues(globalsSym)
        if parameterValues.len != parameterAsts.len: return nil
        for parameterValue in parameterValues:
          args.add(parameterValue)
      for argumentPosition in 0 ..< argCount:
        if argumentPosition == indexPosition:
          if argumentPosition in
              mapping.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
            args.add(newCall(bindSym"boolToValue",
              newTree(nnkInfix, ident"!=", nodeIndex, newLit(0)),
              globalsSym))
          else:
            args.add(newCall(bindSym"natToValue", nodeIndex, globalsSym))
        else:
          let payloadIndex = payloadPositions.find(argumentPosition)
          if payloadIndex >= 0:
            args.add(convertedPayloads[payloadIndex])
          elif argumentPosition in encodedChildren:
            args.add(encodedChildren[argumentPosition])
          elif argumentPosition in
              mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
            let stored = newCall(bindSym"runtimeIndexedFamilyNatArgument",
              nodeSym, newLit(argumentPosition))
            if argumentPosition in
                mapping.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
              args.add(newCall(bindSym"boolToValue",
                newTree(nnkInfix, ident"!=", stored, newLit(0)),
                globalsSym))
            else:
              args.add(newCall(bindSym"natToValue", stored, globalsSym))
          else:
            return nil
      let encoded = genSym(nskLet, "indexedFamilyEncoded")
      branch.add(newLetStmt(encoded, newCall(bindSym"callRuntimeValue",
        newCall(bindSym"runtimeGlobalValue", globalsSym, newLit(ctorName)),
        args)))
      let constructorFamilyName = if mapping.isRuntimeIndexedFamilyGroup:
        let familyTag =
          mapping.runtimeIndexedFamilyConstructorFamilyTags[ctorIndex]
        if familyTag < 0 or familyTag >=
            mapping.runtimeIndexedFamilyMemberNames.len: return nil
        newLit(mapping.runtimeIndexedFamilyMemberNames[familyTag])
      else:
        familyName
      let appliedParameterValues = parameterTypeValues(globalsSym)
      if appliedParameterValues.len != parameterAsts.len:
        return nil
      branch.add(newCall(bindSym"validateRuntimeValueAgainstType", encoded,
        indexedFamilyAppliedType(globalsSym, constructorFamilyName, nodeIndex,
          memberHasIndex(constructorFamilyName.strVal),
          memberIndexIsBool(constructorFamilyName.strVal),
          appliedParameterValues),
        globalsSym))
      branch.add(newTree(nnkReturnStmt, encoded))
      dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex), branch))
    dispatch.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
      newCall(bindSym"newException", ident"ValueError",
        newLit("runtime indexed-family constructor tag is invalid"))))))
    body.add(dispatch)
    var formal = newNimNode(nnkFormalParams)
    formal.add(bindSym"RuntimeValue")
    formal.add(newIdentDefs(nodeSym, nodeType, newEmptyNode()))
    if mapping.isRuntimeIndexedFamilyGroup:
      formal.add(newIdentDefs(expectedFamilySym, ident"int", newEmptyNode()))
    formal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
    formal.add(newIdentDefs(globalsSym, bindSym"Globals", newEmptyNode()))
    var procDef = newNimNode(nnkProcDef)
    procDef.add(encodeName)
    procDef.add(newEmptyNode())
    procDef.add(newEmptyNode())
    procDef.add(formal)
    procDef.add(newEmptyNode())
    procDef.add(newEmptyNode())
    procDef.add(body)
    let encodeCall = if mapping.isRuntimeIndexedFamilyGroup:
      newCall(encodeName, value,
        newLit(mapping.runtimeIndexedFamilyFamilyTag), outerIndex, globals)
    else:
      newCall(encodeName, value, outerIndex, globals)
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(procDef,
      encodeCall))

  let decodeName = genSym(nskProc, "decodeIndexedFamilyValue")
  let valueSym = genSym(nskParam, "indexedFamilyValue")
  let expectedFamilySym = genSym(nskParam, "indexedFamilyExpectedFamily")
  let expectedSym = genSym(nskParam, "indexedFamilyExpectedIndex")
  let globalsSym = genSym(nskParam, "indexedFamilyGlobals")
  var decodeBody = newStmtList()
  if mapping.isRuntimeIndexedFamilyGroup:
    var validateFamily = newNimNode(nnkCaseStmt)
    validateFamily.add(expectedFamilySym)
    let groupParameterValues = parameterTypeValues(globalsSym)
    if groupParameterValues.len != parameterAsts.len: return nil
    for familyTag, familyMember in mapping.runtimeIndexedFamilyMemberNames:
      let expectedType = indexedFamilyAppliedType(globalsSym,
        newLit(familyMember), expectedSym,
        memberHasIndex(familyMember),
        memberIndexIsBool(familyMember), groupParameterValues)
      validateFamily.add(newTree(nnkOfBranch, newLit(familyTag),
        newStmtList(newCall(bindSym"validateRuntimeValueAgainstType",
          valueSym, expectedType, globalsSym))))
    validateFamily.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
      newCall(bindSym"newException", ident"ValueError",
        newLit("runtime indexed-family group has an unknown family tag"))))))
    decodeBody.add(validateFamily)
  else:
    let decodeParameterValues = parameterTypeValues(globalsSym)
    if decodeParameterValues.len != parameterAsts.len: return nil
    let expectedType = indexedFamilyAppliedType(globalsSym, familyName,
      expectedSym, mapping.runtimeIndexedFamilyHasIndex,
      mapping.runtimeIndexedFamilyIndexIsBool, decodeParameterValues)
    decodeBody.add(newCall(bindSym"validateRuntimeValueAgainstType",
      valueSym, expectedType, globalsSym))
  for ctorIndex, ctorName in mapping.runtimeIndexedFamilyConstructorNames:
    let runtimeRef = newCall(bindSym"whnfRefId", newCall(bindSym"runtimeGlobalValue",
      globalsSym, newLit(ctorName)))
    let expectedRef = newLit(
      mapping.runtimeIndexedFamilyConstructorRefIds[ctorIndex])
    decodeBody.add(newTree(nnkIfStmt,
      newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=", runtimeRef, expectedRef),
        newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError", newLit(
            "indexed-family runtime constructor identity changed")))))))
  var decodeDispatch = newNimNode(nnkCaseStmt)
  decodeDispatch.add(newCall(bindSym"whnfRefId", valueSym))
  for ctorIndex, ctorName in mapping.runtimeIndexedFamilyConstructorNames:
    let argCount = mapping.runtimeIndexedFamilyArgumentCounts[ctorIndex]
    let indexPosition =
      mapping.runtimeIndexedFamilyIndexArgumentPositions[ctorIndex]
    let fixedIndex = mapping.runtimeIndexedFamilyFixedIndices[ctorIndex]
    let payloadPositions =
      mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
    let recursivePositions =
      mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ctorIndex]
    var branch = newStmtList()
    let spineOffset = mapping.runtimeIndexedFamilyParameterCount
    let malformedSpine = genSym(nskLet, "indexedFamilyMalformedSpine")
    branch.add(newLetStmt(malformedSpine,
      newTree(nnkInfix, ident"!=", newCall(bindSym"whnfSpineLen", valueSym),
        newLit(argCount + spineOffset))))
    branch.add(newTree(nnkIfStmt,
      newTree(nnkElifBranch, malformedSpine, newStmtList(
        newTree(nnkRaiseStmt, newCall(bindSym"newException", ident"ValueError",
          newLit("indexed-family constructor has an invalid spine arity")))))))
    for i in 0 ..< argCount + spineOffset:
      branch.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch,
          newTree(nnkPrefix, ident"not",
            newCall(bindSym"runtimeValueSpineIsApplication", valueSym,
              newLit(i))),
          newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
            ident"ValueError", newLit(
              "indexed-family constructor has a non-argument spine field")))))))
    var decodedNatArguments = newSeq[NimNode](argCount)
    for argumentPosition in
        mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
      let decodedNat = genSym(nskLet, "indexedFamilyDecodedNatArgument")
      let spineArg = newCall(bindSym"whnfSpineArg", valueSym,
        newLit(argumentPosition + spineOffset))
      let decoded = if argumentPosition in
            mapping.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
          newCall(ident"ord",
            newCall(bindSym"valueToBool", spineArg, globalsSym))
        else:
          newCall(bindSym"valueToNat", spineArg, globalsSym)
      branch.add(newLetStmt(decodedNat, decoded))
      decodedNatArguments[argumentPosition] = decodedNat
    var decodedPayloadCache: seq[tuple[position: int, sym: NimNode]] = @[]
    proc decodedIndex(expr: RuntimeNatIndexExpr,
        sigmaLeafPosition = -1, sigmaLeafValue: NimNode = nil): NimNode =
      ## The Sigma binder leaf of a nested container payload
      ## (#581) reads the decoded other component instead of a
      ## stored scalar argument.
      case expr.kind
      of rnieLiteral:
        newLit(expr.literal)
      of rnieArgument:
        if expr.argumentPosition == sigmaLeafPosition and
            not sigmaLeafValue.isNil:
          return copyNimTree(sigmaLeafValue)
        if expr.argumentPosition < 0 or
            expr.argumentPosition >= decodedNatArguments.len or
            decodedNatArguments[expr.argumentPosition].isNil:
          return nil
        decodedNatArguments[expr.argumentPosition]
      of rniePayloadArgument:
        # Payload leaf (#581): decode the spine payload argument
        # through the same conversion the field itself uses, so
        # the callee reads the carrier the node will store. The
        # field is decoded again for storage; conversion is
        # validating, so a malformed payload rejects here. The
        # conversion is bound once per field: it may contain a
        # decoder proc definition, and index expressions are
        # copied at use sites, which would duplicate that
        # definition.
        for entry in decodedPayloadCache:
          if entry.position == expr.argumentPosition:
            return copyNimTree(entry.sym)
        let fieldIndex = payloadPositions.find(expr.argumentPosition)
        if fieldIndex < 0: return nil
        if fieldIndex in mapping
            .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]:
          return nil
        var overrides = indexOverrides
        for argumentPosition in
            mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
          let binderName =
            mapping.runtimeIndexedFamilyNatArgumentBinderNames[ctorIndex][
              argumentPosition]
          if binderName.len > 0 and
              not decodedNatArguments[argumentPosition].isNil:
            overrides.add((binderName,
              decodedNatArguments[argumentPosition]))
        let converted = runtimeValueConversionExpr(
          instantiatedFieldType(mapping
            .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][fieldIndex]),
          instantiatedHostFieldType(mapping
            .runtimeIndexedFamilyPayloadTypes[ctorIndex][fieldIndex]),
          newCall(bindSym"whnfSpineArg", valueSym,
            newLit(expr.argumentPosition + spineOffset)),
          false, mappings, records, globalsSym, allowDependentSigma,
          overrides)
        if converted.isNil: return nil
        let payloadSym = genSym(nskLet, "indexedFamilyDecodedPayload")
        branch.add(newLetStmt(payloadSym, converted))
        decodedPayloadCache.add((expr.argumentPosition, payloadSym))
        copyNimTree(payloadSym)
      of rnieSuc, rnieNot:
        if expr.operand.isNil: return nil
        let operand = decodedIndex(expr.operand[], sigmaLeafPosition, sigmaLeafValue)
        if operand.isNil: return nil
        if expr.kind == rnieSuc:
          newCall(bindSym"natIndexSucc", operand)
        else:
          newCall(bindSym"boolIndexNot", operand)
      of rnieAdd, rnieMul, rnieMin:
        if expr.left.isNil or expr.right.isNil: return nil
        let left = decodedIndex(expr.left[], sigmaLeafPosition, sigmaLeafValue)
        let right = decodedIndex(expr.right[], sigmaLeafPosition, sigmaLeafValue)
        if left.isNil or right.isNil: return nil
        if expr.kind == rnieAdd:
          newCall(bindSym"natIndexAdd", left, right)
        elif expr.kind == rnieMul:
          newCall(bindSym"natIndexMul", left, right)
        else:
          newCall(bindSym"natIndexMin", left, right)
      of rnieIf:
        if expr.condition.isNil or expr.thenIndex.isNil or
            expr.elseIndex.isNil: return nil
        let condition = decodedIndex(expr.condition[], sigmaLeafPosition, sigmaLeafValue)
        let thenIndex = decodedIndex(expr.thenIndex[], sigmaLeafPosition, sigmaLeafValue)
        let elseIndex = decodedIndex(expr.elseIndex[], sigmaLeafPosition, sigmaLeafValue)
        if condition.isNil or thenIndex.isNil or elseIndex.isNil:
          return nil
        newCall(bindSym"natIndexCond", condition, thenIndex, elseIndex)
      of rnieCall:
        if expr.calleeName notin indexHelperReprProcs: return nil
        var call = newCall(ident(indexHelperReprProcs[expr.calleeName]))
        for i, arg in expr.callArgs:
          if arg.isNil: return nil
          let argCode = decodedIndex(arg[], sigmaLeafPosition, sigmaLeafValue)
          if argCode.isNil: return nil
          call.add(definedIndexCallArgCode(
            hasNativeBoolMapping(mappings),
            i < expr.callArgIsBool.len and expr.callArgIsBool[i],
            argCode))
        definedIndexCallResultCode(hasNativeBoolMapping(mappings),
          expr.callResultIsBool, call, expr.callResultIsPayload)
      of rnieConstructor:
        var argCodes: seq[NimNode] = @[]
        for arg in expr.ctorArgs:
          if arg.isNil: return nil
          let argCode = decodedIndex(arg[], sigmaLeafPosition,
            sigmaLeafValue)
          if argCode.isNil: return nil
          argCodes.add(argCode)
        descriptorConstructorCode(expr, argCodes,
          hasNativeBoolMapping(mappings))
      of rniePlaceholder:
        ident(expr.placeholderName)
      of rnieElim:
        if expr.elimZero.isNil: return nil
        let zero = decodedIndex(expr.elimZero[], sigmaLeafPosition,
          sigmaLeafValue)
        if zero.isNil: return nil
        if expr.elimHead == "eqElim": return zero
        if expr.elimStep.isNil or expr.elimScrut.isNil: return nil
        let step = decodedIndex(expr.elimStep[], sigmaLeafPosition,
          sigmaLeafValue)
        let scrut = decodedIndex(expr.elimScrut[], sigmaLeafPosition,
          sigmaLeafValue)
        if step.isNil or scrut.isNil: return nil
        descriptorElimCode(expr, zero, step, scrut)
    let nodeIndex = genSym(nskLet, "indexedFamilyDecodedIndex")
    if indexPosition >= 0:
      let indexSpineArg = newCall(bindSym"whnfSpineArg", valueSym,
        newLit(indexPosition + spineOffset))
      let decodedNodeIndex = if indexPosition in
            mapping.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
          newCall(ident"ord",
            newCall(bindSym"valueToBool", indexSpineArg, globalsSym))
        else:
          newCall(bindSym"valueToNat", indexSpineArg, globalsSym)
      branch.add(newLetStmt(nodeIndex, decodedNodeIndex))
    else:
      let computedIndex = decodedIndex(
        mapping.runtimeIndexedFamilyResultIndices[ctorIndex])
      if computedIndex.isNil: return nil
      branch.add(newLetStmt(nodeIndex, computedIndex))
    branch.add(newTree(nnkIfStmt,
      newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=", nodeIndex, expectedSym),
        newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError", newLit(
            "indexed-family constructor has the wrong index")))))))
    let indexBinder =
      mapping.runtimeIndexedFamilyIndexBinderNames[ctorIndex]
    var fieldOverrides = indexOverrides
    if indexBinder.len > 0:
      fieldOverrides.add((indexBinder, nodeIndex))
    for argumentPosition in
        mapping.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
      let binderName =
        mapping.runtimeIndexedFamilyNatArgumentBinderNames[ctorIndex][
          argumentPosition]
      if binderName.len > 0 and argumentPosition != indexPosition:
        fieldOverrides.add((binderName,
          decodedNatArguments[argumentPosition]))
    var decodedPayloads: seq[NimNode] = @[]
    for fieldIndex, argPosition in payloadPositions:
      let fieldType = instantiatedFieldType(
        mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][fieldIndex])
      let hostFieldType = instantiatedHostFieldType(
        mapping.runtimeIndexedFamilyPayloadTypes[ctorIndex][fieldIndex])
      let spineValue = newCall(bindSym"whnfSpineArg", valueSym,
        newLit(argPosition + spineOffset))
      let containerIx = mapping.
        runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex].
        find(fieldIndex)
      var converted: NimNode
      if containerIx >= 0:
        # Nested container payload (#581): elements decode
        # through this same recursive decoder at the descriptor
        # expected index, then erase to storage.
        let containerKind = mapping.
          runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
            containerIx]
        let targetTag = mapping.
          runtimeIndexedFamilyContainerPayloadFamilies[ctorIndex][
            containerIx]
        let chain = containerPayloadChainOf(mapping, ctorIndex,
          containerIx)
        if chain.len > 1:
          # Deep container chain (#581): decode layer by layer
          # to the checked container (leaves through this same
          # recursive decoder at the descriptor expected index,
          # Sigma placeholders bound per element), then erase
          # to boxed storage.
          let chainOtherKinds =
            containerPayloadChainOtherKindsOf(mapping, ctorIndex,
              containerIx)
          let chainVecLengths =
            containerPayloadChainVecLengthsOf(mapping, ctorIndex,
              containerIx)
          let nativeBool = hasNativeBoolMapping(mappings)
          let expectedCode = decodedIndex(mapping.
            runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
              containerIx])
          if expectedCode.isNil: return nil
          proc innerAstOf(layer: int, ast: NimNode): NimNode =
            case chain[layer]
            of containerPayloadOption:
              runtimeOptionElementType(ast, "Option")
            of containerPayloadList:
              runtimeListElementType(ast, "List")
            of containerPayloadVec:
              runtimeVectorComponents(ast, "Vec").elementType
            of containerPayloadSigmaSecond:
              runtimeSigmaComponents(ast,
                allowDependent = true).second
            of containerPayloadSigmaFirst:
              runtimeSigmaComponents(ast,
                allowDependent = true).first
            else: nil
          proc otherAstOf(layer: int, ast: NimNode): NimNode =
            let sigma = runtimeSigmaComponents(ast,
              allowDependent = true)
            if chain[layer] == containerPayloadSigmaSecond:
              sigma.first
            else:
              sigma.second
          proc otherHostOf(layer: int): NimNode =
            if layer == 0 and hostFieldType.kind == nnkTupleTy and
                hostFieldType.len == 2:
              hostFieldType[if chain[0] ==
                  containerPayloadSigmaFirst: 1 else: 0][1]
            else:
              containerOtherCarrier(chainOtherKinds[layer],
                nativeBool)
          proc decodeLayer(layer: int, value, ast,
              globalsNode: NimNode): NimNode =
            if layer >= chain.len:
              if mapping.isRuntimeIndexedFamilyGroup:
                return newCall(decodeName, value, newLit(targetTag),
                  copyNimTree(expectedCode), globalsNode)
              return newCall(decodeName, value,
                copyNimTree(expectedCode), globalsNode)
            case chain[layer]
            of containerPayloadOption, containerPayloadList,
                containerPayloadVec:
              let innerAst = innerAstOf(layer, ast)
              if innerAst.isNil: return nil
              let itemSym = genSym(nskParam, "containerCodecItem")
              let itemGlobalsSym = genSym(nskParam,
                "containerCodecGlobals")
              let decodedItem = decodeLayer(layer + 1, itemSym,
                innerAst, itemGlobalsSym)
              if decodedItem.isNil: return nil
              let decoder = newProc(params = @[
                containerChainLayerType(chain, chainOtherKinds,
                  layer + 1, nodeType, nativeBool,
                  containerPayloadHoTeleOf(mapping, ctorIndex,
                    containerIx), @[],
                  containerHoTeleCarriersOf(mapping, ctorIndex,
                    containerIx)),
                newIdentDefs(itemSym, bindSym"RuntimeValue",
                  newEmptyNode()),
                newIdentDefs(itemGlobalsSym, bindSym"Globals",
                  newEmptyNode())],
                body = newStmtList(decodedItem))
              case chain[layer]
              of containerPayloadOption:
                newCall(bindSym"valueToOption", value, globalsNode,
                  newLit("Option"), decoder)
              of containerPayloadList:
                newCall(bindSym"listValueToSeq", value, globalsNode,
                  newLit("List"), decoder)
              else:
                let lengthCode = decodedIndex(
                  chainVecLengths[layer])
                if lengthCode.isNil: return nil
                newCall(bindSym"vecValueToSeq", value, lengthCode,
                  globalsNode, newLit("Vec"), decoder)
            of containerPayloadSigmaSecond,
                containerPayloadSigmaFirst:
              let memberFirst = chain[layer] ==
                containerPayloadSigmaFirst
              let otherValue = newCall(
                if memberFirst: bindSym"runtimePairSecond"
                else: bindSym"runtimePairFirst", copyNimTree(value))
              let otherConverted = runtimeValueConversionExpr(
                otherAstOf(layer, ast), otherHostOf(layer),
                otherValue, false, mappings, records, globalsNode,
                allowDependentSigma, fieldOverrides)
              if otherConverted.isNil: return nil
              let memberValue = newCall(
                if memberFirst: bindSym"runtimePairFirst"
                else: bindSym"runtimePairSecond", copyNimTree(value))
              let memberDecoded = decodeLayer(layer + 1,
                memberValue, innerAstOf(layer, ast), globalsNode)
              if memberDecoded.isNil: return nil
              let otherSym = genSym(nskLet, "containerCodecOther")
              var body = newStmtList(
                newLetStmt(otherSym, otherConverted))
              if not memberFirst:
                body.add(newLetStmt(
                  ident(containerSigmaPlaceholder(layer)),
                  containerOtherCanonicalCode(
                    chainOtherKinds[layer], nativeBool,
                    copyNimTree(otherSym))))
              body.add(if memberFirst:
                  newTree(nnkTupleConstr, memberDecoded, otherSym)
                else:
                  newTree(nnkTupleConstr, otherSym, memberDecoded))
              newTree(nnkBlockExpr, newEmptyNode(), body)
            else:
              nil
          let decoded = decodeLayer(0, spineValue, fieldType,
            globalsSym)
          if decoded.isNil: return nil
          converted = containerPayloadExtractChainCode(chain,
            chainOtherKinds, decoded, nativeBool,
            containerPayloadHoTeleOf(mapping, ctorIndex,
              containerIx), @[],
            containerHoTeleCarriersOf(mapping, ctorIndex,
              containerIx))
        elif containerKind in {containerPayloadSigmaSecond,
            containerPayloadSigmaFirst}:
          let sigma = runtimeSigmaComponents(fieldType,
            allowDependent = true)
          if sigma.first.isNil or hostFieldType.kind != nnkTupleTy or
              hostFieldType.len != 2:
            return nil
          let memberFirst = containerKind ==
            containerPayloadSigmaFirst
          let otherAst = if memberFirst: sigma.second else: sigma.first
          let otherHost = hostFieldType[if memberFirst: 1 else: 0][1]
          let otherValue = newCall(
            if memberFirst: bindSym"runtimePairSecond"
            else: bindSym"runtimePairFirst", copyNimTree(spineValue))
          let otherConverted = runtimeValueConversionExpr(otherAst,
            otherHost, otherValue, false, mappings, records,
            globalsSym, allowDependentSigma, fieldOverrides)
          if otherConverted.isNil: return nil
          let otherSym = genSym(nskLet, "containerCodecOther")
          branch.add(newLetStmt(otherSym, otherConverted))
          let expectedCode = decodedIndex(mapping.
            runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
              containerIx], argPosition, otherSym)
          if expectedCode.isNil: return nil
          let memberValue = newCall(
            if memberFirst: bindSym"runtimePairFirst"
            else: bindSym"runtimePairSecond", copyNimTree(spineValue))
          let memberNode = if mapping.isRuntimeIndexedFamilyGroup:
              newCall(decodeName, memberValue, newLit(targetTag),
                expectedCode, globalsSym)
            else:
              newCall(decodeName, memberValue, expectedCode, globalsSym)
          let erasedMember = newTree(nnkPrefix, ident"@",
            newTree(nnkBracket, newCall(ident"RootRef", memberNode)))
          converted = if memberFirst:
              newTree(nnkTupleConstr, erasedMember, otherSym)
            else:
              newTree(nnkTupleConstr, otherSym, erasedMember)
        else:
          let expectedCode = decodedIndex(mapping.
            runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
              containerIx])
          if expectedCode.isNil: return nil
          let itemSym = genSym(nskParam, "containerCodecItem")
          let itemGlobalsSym = genSym(nskParam, "containerCodecGlobals")
          let decodeItem = if mapping.isRuntimeIndexedFamilyGroup:
              newCall(decodeName, itemSym, newLit(targetTag),
                copyNimTree(expectedCode), itemGlobalsSym)
            else:
              newCall(decodeName, itemSym, copyNimTree(expectedCode),
                itemGlobalsSym)
          let decoder = newProc(params = @[copyNimTree(nodeType),
            newIdentDefs(itemSym, bindSym"RuntimeValue", newEmptyNode()),
            newIdentDefs(itemGlobalsSym, bindSym"Globals",
              newEmptyNode())],
            body = newStmtList(decodeItem))
          var hostContainer: NimNode
          case containerKind
          of containerPayloadOption:
            hostContainer = newCall(bindSym"valueToOption", spineValue,
              globalsSym, newLit("Option"), decoder)
          of containerPayloadList:
            hostContainer = newCall(bindSym"listValueToSeq", spineValue,
              globalsSym, newLit("List"), decoder)
          of containerPayloadVec:
            let lengthCode = decodedIndex(mapping.
              runtimeIndexedFamilyContainerPayloadVecLengths[ctorIndex][
                containerIx])
            if lengthCode.isNil: return nil
            hostContainer = newCall(bindSym"vecValueToSeq", spineValue,
              lengthCode, globalsSym, newLit("Vec"), decoder)
          else:
            return nil
          converted = containerPayloadExtractCode(containerKind,
            hostContainer)
      else:
        converted = runtimeValueConversionExpr(fieldType,
          hostFieldType, spineValue, false, mappings, records,
          globalsSym, allowDependentSigma, fieldOverrides)
      if converted.isNil: return nil
      let decodedField = genSym(nskLet, "indexedFamilyDecodedField")
      branch.add(newLetStmt(decodedField, converted))
      decodedPayloads.add(decodedField)
    let payloadValue = indexedFamilyPayloadValue(mapping, ctorIndex,
      decodedPayloads, nodeType)
    var decodedChildren: seq[NimNode] = @[]
    var childIndicesAst = newNimNode(nnkBracket)
    for childIx, argPosition in recursivePositions:
      let expectedChildIndex = decodedIndex(
        mapping.runtimeIndexedFamilyRecursiveArgumentIndices[ctorIndex][
          childIx])
      if expectedChildIndex.isNil: return nil
      childIndicesAst.add(copyNimTree(expectedChildIndex))
      let childValue = newCall(bindSym"whnfSpineArg", valueSym,
        newLit(argPosition + spineOffset))
      if mapping.isRuntimeIndexedFamilyGroup:
        let childFamilyTag =
          mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[ctorIndex][
            childIx]
        decodedChildren.add(newCall(decodeName, childValue,
          newLit(childFamilyTag), expectedChildIndex, globalsSym))
      else:
        decodedChildren.add(newCall(decodeName, childValue,
          expectedChildIndex, globalsSym))
    var natArgumentsAst = newNimNode(nnkBracket)
    for position in 0 ..< argCount:
      if decodedNatArguments[position].isNil:
        natArgumentsAst.add(newLit(-1))
      else:
        natArgumentsAst.add(decodedNatArguments[position])
    var initArgs: seq[NimNode]
    var initializer: NimNode
    if mapping.isRuntimeIndexedFamilyGroup:
      initializer = newTree(nnkBracketExpr,
        bindSym"initRuntimeIndexedFamilyGroupNode",
        newLit(mapping.runtimeFamilyKey), nodeType[2],
        newLit(mapping.runtimeIndexedFamilyMaxChildren))
      initArgs.add(newLit(
        mapping.runtimeIndexedFamilyConstructorFamilyTags[ctorIndex]))
    else:
      initializer = newTree(nnkBracketExpr,
        bindSym"initRuntimeIndexedFamilyWithChildIndices",
        newLit(mapping.runtimeFamilyKey), nodeType[2],
        newLit(mapping.runtimeIndexedFamilyMaxChildren))
    initArgs.add(newLit(ctorIndex))
    initArgs.add(nodeIndex)
    initArgs.add(payloadValue)
    initArgs.add(newTree(nnkPrefix, ident"@", natArgumentsAst))
    if mapping.isRuntimeIndexedFamilyGroup:
      var childFamilyTagsAst = newNimNode(nnkBracket)
      for familyTag in
          mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[ctorIndex]:
        childFamilyTagsAst.add(newLit(familyTag))
      initArgs.add(newTree(nnkPrefix, ident"@", childFamilyTagsAst))
    initArgs.add(newTree(nnkPrefix, ident"@", childIndicesAst))
    initArgs.add(decodedChildren)
    let decodedNode = genSym(nskLet, "indexedFamilyDecodedNode")
    branch.add(newLetStmt(decodedNode, newCall(initializer, initArgs)))
    let constructorFamilyTag = if mapping.isRuntimeIndexedFamilyGroup:
        mapping.runtimeIndexedFamilyConstructorFamilyTags[ctorIndex]
      else: mapping.runtimeIndexedFamilyFamilyTag
    let constructorFamilyName = if mapping.isRuntimeIndexedFamilyGroup:
        mapping.runtimeIndexedFamilyMemberNames[constructorFamilyTag]
      else: mapping.eponymName
    let nodeTypeAst = if memberHasIndex(constructorFamilyName) or
          parameterAsts.len > 0:
        var nodeCall = newCall(ident(constructorFamilyName))
        for parameterAst in parameterAsts:
          nodeCall.add(copyNimTree(parameterAst))
        if memberHasIndex(constructorFamilyName):
          nodeCall.add(nodeIndex)
        nodeCall
      else: ident(constructorFamilyName)
    let nodeGuard = runtimeIndexedNatGuardExpr(nodeTypeAst, decodedNode,
      mappings, records, @[(indexBinder, nodeIndex)],
      validateChildren = false)
    if not nodeGuard.isNil:
      branch.add(nodeGuard)
    branch.add(newTree(nnkReturnStmt, decodedNode))
    decodeDispatch.add(newTree(nnkOfBranch,
      newLit(mapping.runtimeIndexedFamilyConstructorRefIds[ctorIndex]), branch))
  decodeDispatch.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
    newCall(bindSym"newException", ident"ValueError",
      newLit("runtime value is not a constructor of the expected family"))))))
  decodeBody.add(decodeDispatch)
  var decodeFormal = newNimNode(nnkFormalParams)
  decodeFormal.add(nodeType)
  decodeFormal.add(newIdentDefs(valueSym, bindSym"RuntimeValue",
    newEmptyNode()))
  if mapping.isRuntimeIndexedFamilyGroup:
    decodeFormal.add(newIdentDefs(expectedFamilySym, ident"int",
      newEmptyNode()))
  decodeFormal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
  decodeFormal.add(newIdentDefs(globalsSym, bindSym"Globals", newEmptyNode()))
  var decodeProc = newNimNode(nnkProcDef)
  decodeProc.add(decodeName)
  decodeProc.add(newEmptyNode())
  decodeProc.add(newEmptyNode())
  decodeProc.add(decodeFormal)
  decodeProc.add(newEmptyNode())
  decodeProc.add(newEmptyNode())
  decodeProc.add(decodeBody)
  let decodeCall = if mapping.isRuntimeIndexedFamilyGroup:
      newCall(decodeName, value,
        newLit(mapping.runtimeIndexedFamilyFamilyTag), outerIndex, globals)
    else:
      newCall(decodeName, value, outerIndex, globals)
  newTree(nnkBlockExpr, newEmptyNode(), newStmtList(decodeProc,
    decodeCall))

proc runtimeRepresentedTypeValueExpr(n, globals: NimNode,
    mappings: seq[HostRuntimeType],
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  for mapping in mappings:
    if mapping.isRuntimeVector:
      let vector = runtimeVectorComponents(n, mapping.eponymName)
      if not vector.elementType.isNil:
        let elementType = runtimeRepresentedTypeValueExpr(
          vector.elementType, globals, mappings, overrides)
        let length = runtimeNatIndexExpr(vector.length, overrides)
        if elementType.isNil or length.isNil: return nil
        return newCall(bindSym"callRuntimeValue",
          newCall(bindSym"runtimeGlobalValue", globals,
            newLit(mapping.eponymName)),
          newTree(nnkBracket, elementType,
            newCall(bindSym"natToValue", length, globals)))
    elif mapping.isRuntimeList:
      let elementType = runtimeListElementType(n, mapping.eponymName)
      if not elementType.isNil:
        let representedElement = runtimeRepresentedTypeValueExpr(
          elementType, globals, mappings, overrides)
        if representedElement.isNil: return nil
        return newCall(bindSym"callRuntimeValue",
          newCall(bindSym"runtimeGlobalValue", globals,
            newLit(mapping.eponymName)),
          newTree(nnkBracket, representedElement))
    elif mapping.isRuntimeOption:
      let elementType = runtimeOptionElementType(n, mapping.eponymName)
      if not elementType.isNil:
        let representedElement = runtimeRepresentedTypeValueExpr(
          elementType, globals, mappings, overrides)
        if representedElement.isNil: return nil
        return newCall(bindSym"callRuntimeValue",
          newCall(bindSym"runtimeGlobalValue", globals,
            newLit(mapping.eponymName)),
          newTree(nnkBracket, representedElement))
  if n.kind in {nnkIdent, nnkSym}:
    let genericWitness = runtimeGenericTypeWitnessExpr(n, globals, mappings)
    if not genericWitness.isNil: return genericWitness
  if n.kind in {nnkIdent, nnkSym} and $n notin ["Int", "Nat", "Bool"]:
    var hasRuntimeType = false
    for mapping in mappings:
      if mapping.eponymName == $n and
          not isSyntheticGenericRuntimeType(mapping):
        hasRuntimeType = true
        break
    if not hasRuntimeType: return nil
  runtimeTypeValueExpr(n, globals, overrides)

proc runtimeValueConversionExpr(eponymType, nimType, value: NimNode,
                               toValue: bool,
                               mappings: seq[HostRuntimeType],
                               records: seq[HostRecord],
                               globals: NimNode,
                               allowDependentSigma = false,
                               indexOverrides: seq[tuple[name: string,
                                 value: NimNode]] = @[]): NimNode =
  var procParts = runtimeProcParts(eponymType)
  if procParts.resultType.isNil:
    procParts = runtimeEponymPiParts(eponymType)
  if not procParts.resultType.isNil:
    let rawValueCallback = hasRawValuePragma(nimType)
    if rawValueCallback:
      var argValueSyms: seq[NimNode] = @[]
      var argSyms: seq[NimNode] = @[]
      for i, _ in procParts.argTypes:
        argValueSyms.add(genSym(nskParam, "rawCallbackValue" & $i))
        argSyms.add(genSym(nskParam, "rawCallbackArgument" & $i))
      if toValue:
        var hostCall = newCall(value)
        for argSym in argValueSyms:
          hostCall.add(argSym)
        var callbackValue = hostCall
        for i in countdown(argValueSyms.high, 0):
          let hostCallback = newProc(params = @[bindSym"RuntimeValue",
            newIdentDefs(argValueSyms[i], bindSym"RuntimeValue", newEmptyNode())],
            body = newStmtList(callbackValue))
          callbackValue = newCall(bindSym"vHostFunc", hostCallback)
        return callbackValue
      var callbackArgs = newNimNode(nnkBracket)
      var formal: seq[NimNode] = @[bindSym"RuntimeValue"]
      for argSym in argSyms:
        callbackArgs.add(argSym)
        formal.add(newIdentDefs(argSym, bindSym"RuntimeValue", newEmptyNode()))
      let applied = newCall(bindSym"callRuntimeValue", value,
        newTree(nnkPrefix, ident"@", callbackArgs))
      return newProc(params = formal, body = newStmtList(applied))
    # A checked Eponym function may close over runtime state, so converting it
    # back to a Nim function pointer would discard that environment. Nim's
    # closure calling convention is required for this direction.
    if not toValue and not hasClosurePragma(nimType): return nil
    let resultNimType = runtimeNimType(procParts.resultType, mappings, records,
                                       allowDependentSigma)
    if resultNimType.isNil: return nil
    var argNimTypes: seq[NimNode] = @[]
    var argValueSyms: seq[NimNode] = @[]
    var argSyms: seq[NimNode] = @[]
    for i, argType in procParts.argTypes:
      let argNimType = runtimeNimType(argType, mappings, records,
                                      allowDependentSigma)
      if argNimType.isNil: return nil
      argNimTypes.add(argNimType)
      argValueSyms.add(genSym(nskParam, "runtimeCallbackValue" & $i))
      argSyms.add(genSym(nskParam, "runtimeCallbackArgument" & $i))
    if toValue:
      var decodedArgs: seq[NimNode] = @[]
      var callbackIndexOverrides = indexOverrides
      for i, argType in procParts.argTypes:
        let decodedArg = runtimeValueConversionExpr(argType, argNimTypes[i],
          argValueSyms[i], false, mappings, records, globals,
          allowDependentSigma, callbackIndexOverrides)
        if decodedArg.isNil: return nil
        decodedArgs.add(decodedArg)
        callbackIndexOverrides.add((procParts.argNames[i], decodedArg))
      var hostResult = newCall(value)
      for decodedArg in decodedArgs:
        hostResult.add(decodedArg)
      let encodedResult = runtimeValueConversionExpr(procParts.resultType,
        resultNimType, hostResult, true, mappings, records, globals,
        allowDependentSigma, callbackIndexOverrides)
      if encodedResult.isNil: return nil
      let callbackType = runtimeTypeValueExpr(eponymType, globals,
        indexOverrides)
      let callbackTypeSym = if callbackType.isNil: nil else:
        genSym(nskLet, "runtimeCallbackType")
      var callbackValue: NimNode = nil
      for i in countdown(argValueSyms.high, 0):
        var callbackBody = newStmtList()
        var needsArgumentGuard = false
        if procParts.argTypes[i].kind in
            {nnkCall, nnkObjConstr, nnkBracketExpr} and
            procParts.argTypes[i].len > 0 and
            procParts.argTypes[i][0].kind in {nnkIdent, nnkSym}:
          for mapping in mappings:
            if mapping.isRuntimeCodec and
                mapping.eponymName == $procParts.argTypes[i][0]:
              needsArgumentGuard = true
              break
        if needsArgumentGuard and not callbackTypeSym.isNil:
          var priorArguments = newNimNode(nnkBracket)
          for priorIndex in 0 ..< i:
            priorArguments.add(argValueSyms[priorIndex])
          let expectedArgumentType = newCall(
            bindSym"runtimePiDomainAfterArgs", callbackTypeSym,
            newTree(nnkPrefix, ident"@", priorArguments))
          callbackBody.add(newCall(bindSym"validateRuntimeValueAgainstType",
            argValueSyms[i], expectedArgumentType, globals))
        if i == argValueSyms.high:
          let encodedResultSym = genSym(nskLet, "runtimeCallbackResult")
          callbackBody.add(newLetStmt(encodedResultSym, encodedResult))
          var needsResultGuard = false
          if procParts.resultType.kind in
              {nnkCall, nnkObjConstr, nnkBracketExpr} and
              procParts.resultType.len > 0 and
              procParts.resultType[0].kind in {nnkIdent, nnkSym}:
            for mapping in mappings:
              if mapping.isRuntimeCodec and
                  mapping.eponymName == $procParts.resultType[0]:
                needsResultGuard = true
                break
          if needsResultGuard and not callbackTypeSym.isNil:
            var allArguments = newNimNode(nnkBracket)
            for argValueSym in argValueSyms:
              allArguments.add(argValueSym)
            let expectedResultType = newCall(
              bindSym"runtimePiResultAfterArgs", callbackTypeSym,
              newTree(nnkPrefix, ident"@", allArguments))
            callbackBody.add(newCall(bindSym"validateRuntimeValueAgainstType",
              encodedResultSym, expectedResultType, globals))
          callbackBody.add(encodedResultSym)
        else:
          callbackBody.add(callbackValue)
        let hostCallback = newProc(params = @[bindSym"RuntimeValue",
          newIdentDefs(argValueSyms[i], bindSym"RuntimeValue", newEmptyNode())],
          body = callbackBody)
        callbackValue = if i == 0 and not callbackType.isNil:
          newCall(bindSym"vHostFuncWithType", hostCallback, callbackTypeSym)
        else:
          newCall(bindSym"vHostFunc", hostCallback)
      if not callbackTypeSym.isNil:
        return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
          newLetStmt(callbackTypeSym, callbackType), callbackValue))
      return callbackValue
    var encodedArgs = newNimNode(nnkBracket)
    var formal: seq[NimNode] = @[resultNimType]
    var callbackIndexOverrides = indexOverrides
    for i, argType in procParts.argTypes:
      let encodedArg = runtimeValueConversionExpr(argType, argNimTypes[i],
        argSyms[i], true, mappings, records, globals, allowDependentSigma,
        callbackIndexOverrides)
      if encodedArg.isNil: return nil
      encodedArgs.add(encodedArg)
      formal.add(newIdentDefs(argSyms[i], argNimTypes[i], newEmptyNode()))
      callbackIndexOverrides.add((procParts.argNames[i], argSyms[i]))
    let applied = newCall(bindSym"callRuntimeValue", value,
      newTree(nnkPrefix, ident"@", encodedArgs))
    let decodedResult = runtimeValueConversionExpr(procParts.resultType,
      resultNimType, applied, false, mappings, records, globals,
      allowDependentSigma, callbackIndexOverrides)
    if decodedResult.isNil: return nil
    return newProc(params = formal, body = newStmtList(decodedResult))
  let typeHead = runtimeTypeHead(eponymType)
  if typeHead.kind == nnkIdent:
    for mapping in mappings:
      if mapping.isRuntimeCodec and mapping.eponymName == $typeHead:
        let codec = copyNimTree(if toValue: mapping.encoder else: mapping.decoder)
        return newCall(codec, value, globals)
      if mapping.isRuntimeIndexedNat and mapping.eponymName == $typeHead:
        let indexAst = runtimeIndexedNatIndexAst(eponymType,
          mapping.eponymName)
        if indexAst.isNil: return nil
        let expectedIndex = runtimeNatIndexExpr(indexAst, indexOverrides)
        if expectedIndex.isNil: return nil
        let familyName = newLit(mapping.eponymName)
        if mapping.isRuntimeIndexedNatRecursive:
          let codec = newTree(nnkBracketExpr,
            bindSym"runtimeIndexedNatRecursiveToValue",
            newLit(mapping.runtimeFamilyKey))
          if toValue:
            return newCall(codec, value, globals, familyName, expectedIndex)
          let decode = newTree(nnkBracketExpr,
            bindSym"valueToRuntimeIndexedNatRecursive",
            newLit(mapping.runtimeFamilyKey))
          return newCall(decode, value, globals, familyName, expectedIndex)
        let dynamicConstructorName = newLit(mapping.runtimeConstructorName)
        let fixedConstructorName = newLit(mapping.runtimeFixedConstructorName)
        let codecSym = if mapping.runtimeIndexedNatHasVecPayload:
          bindSym"runtimeIndexedNatVecToValue"
        else:
          bindSym"runtimeIndexedNatToValue"
        if toValue:
          let codec = newTree(nnkBracketExpr, codecSym,
            newLit(mapping.runtimeFamilyKey))
          return newCall(codec, value, globals,
            familyName, dynamicConstructorName, fixedConstructorName,
            expectedIndex)
        let decodeSym = if mapping.runtimeIndexedNatHasVecPayload:
          bindSym"valueToRuntimeIndexedNatVec"
        else:
          bindSym"valueToRuntimeIndexedNat"
        let initSym = if mapping.runtimeIndexedNatHasVecPayload:
          bindSym"initRuntimeIndexedNatVecVariant"
        else:
          bindSym"initRuntimeIndexedNatVariant"
        let codec = newTree(nnkBracketExpr, decodeSym,
          newLit(mapping.runtimeFamilyKey))
        let prototype = newCall(newTree(nnkBracketExpr, initSym,
          newLit(mapping.runtimeFamilyKey)), newLit(0), newLit(0))
        if mapping.runtimeIndexedNatHasVecPayload:
          prototype.add(newCall(newTree(nnkBracketExpr, bindSym"newSeq",
            ident"float64"), newLit(0)))
        return newCall(codec, value, prototype, globals,
          familyName, dynamicConstructorName, fixedConstructorName,
          expectedIndex)
      if mapping.isRuntimeIndexedFamily and
          mapping.eponymName == $typeHead:
        return indexedFamilyCodecExpr(eponymType, value, toValue, mapping,
          mappings, records, globals, allowDependentSigma, indexOverrides)
      if mapping.isRuntimeVariant and mapping.eponymName == $typeHead:
        let familyName = newLit(mapping.eponymName)
        let constructors = newCall(bindSym"runtimeVariantConstructorNames",
          globals, familyName)
        if toValue:
          return newCall(bindSym"runtimeVariantToValue", value, globals,
            familyName, constructors)
        return newCall(bindSym"valueToRuntimeVariant", value, globals,
          familyName, constructors)
  # Built-in scalar Eponym types keep their value-level encoding even when
  # runtimeType(Nat, int) (or the corresponding Int/Bool mapping) supplies
  # the Nim boundary type. Treating these mappings as opaque host boxes makes
  # checked definitions see a host value where they expect a scalar Eponym
  # value; e.g. natElim over a wrapped int becomes stuck at runtime.
  let scalarCodec = simpleRuntimeCodec(eponymType)
  if scalarCodec == "int":
    if toValue: return newCall(bindSym"intToValue", value)
    return newCall(bindSym"valueToInt", value)
  elif scalarCodec == "nat":
    if toValue:
      return newCall(bindSym"natToValue", value, globals)
    return newCall(bindSym"valueToNat", value, globals)
  elif scalarCodec == "bool":
    if not nimType.isNil and nimType.kind in {nnkIdent, nnkSym} and
        $nimType == "int":
      # Bool-as-int carrier (#805 Gate 1 row 3): a record field (or
      # a container element under one) whose recorded host carrier
      # is the canonical `int`, not the surface `bool`. Encoding
      # validates canonicality before converting, so a forged `2`
      # rejects instead of encoding as true; decoding produces the
      # canonical encoding.
      if toValue:
        let valueSym = genSym(nskLet, "runtimeBoolIntField")
        return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
          newLetStmt(valueSym, copyNimTree(value)),
          newCall(bindSym"validateRuntimeBoolIntPayload",
            copyNimTree(valueSym)),
          newCall(bindSym"boolToValue",
            newTree(nnkInfix, ident"!=", copyNimTree(valueSym),
              newLit(0)),
            globals)))
      return newCall(ident"ord",
        newCall(bindSym"valueToBool", value, globals))
    if toValue: return newCall(bindSym"boolToValue", value, globals)
    return newCall(bindSym"valueToBool", value, globals)
  elif scalarCodec == "unit":
    if toValue: return newCall(bindSym"unitToValue", value)
    return newCall(bindSym"valueToUnit", value)
  if not typeHead.isNil and typeHead.kind in {nnkIdent, nnkSym}:
    for mapping in mappings:
      if mapping.isRuntimeCExpr and mapping.eponymName == $typeHead:
        if toValue:
          return newCall(bindSym"runtimeCExprToValue", value, globals,
            newLit(mapping.eponymName),
            newLit(mapping.runtimeCExprLogSumConstructorName),
            newLit(mapping.runtimeCExprAddConstructorName),
            newLit(mapping.runtimeCExprFamilyName),
            newLit(mapping.runtimeCExprConstantConstructorName),
            newLit(mapping.runtimeCExprScaleConstructorName))
        let decode = newTree(nnkBracketExpr,
          bindSym"valueToRuntimeCExpr", newLit(mapping.runtimeFamilyKey))
        return newCall(decode, value, globals, newLit(mapping.eponymName),
          newLit(mapping.runtimeCExprLogSumConstructorName),
          newLit(mapping.runtimeCExprAddConstructorName),
          newLit(mapping.runtimeCExprFamilyName),
          newLit(mapping.runtimeCExprConstantConstructorName),
          newLit(mapping.runtimeCExprScaleConstructorName))
  # The opaque Mat mapping selects a host carrier only. The recursive codec
  # separately validates both indices and nested sequence dimensions.
  if not typeHead.isNil and typeHead.kind in {nnkIdent, nnkSym} and
      $typeHead == "Mat":
    var indexedMatPayload = false
    for familyMapping in mappings:
      if familyMapping.isRuntimeIndexedNatRecursive and
          familyMapping.runtimeIndexedNatRecursiveHasMatVec:
        indexedMatPayload = true
        break
      if familyMapping.isRuntimeIndexedFamily and
          familyMapping.runtimeIndexedFamilyMatrixPayloadArguments.anyIt(
            it.len > 0):
        indexedMatPayload = true
        break
    if indexedMatPayload:
      for mapping in mappings:
        if mapping.eponymName != "Mat" or mapping.isRuntimeCodec or
            mapping.isRuntimeVector or mapping.isRuntimeList or
            mapping.isRuntimeOption or mapping.isRuntimeVariant or
            mapping.isRuntimeIndexedNat:
          continue
        let indices = runtimeIndexedNatMatrixArgsAst(eponymType, "Mat")
        if indices.len != 2: return nil
        let rows = runtimeNatIndexExpr(indices[0], indexOverrides)
        let cols = runtimeNatIndexExpr(indices[1], indexOverrides)
        if rows.isNil or cols.isNil: return nil
        var typeIndexOverrides = indexOverrides
        for override in typeIndexOverrides.mitems:
          # Matrix indices arrive here as host Nat values used for dimension
          # checks. The Eponym type constructor expects Nat Values instead.
          override.value = newCall(bindSym"natToValue",
            copyNimTree(override.value), globals)
        let representedType = runtimeTypeValueExpr(eponymType, globals,
          typeIndexOverrides)
        if representedType.isNil: return nil
        if toValue:
          let checkDimensions = newCall(bindSym"validateRuntimeMatrixDimensions",
            value, rows, cols)
          let encoded = newCall(bindSym"toHostValueWithType", value,
            representedType)
          return newTree(nnkBlockExpr, newEmptyNode(),
            newStmtList(checkDimensions, encoded))
        let decoded = newCall(newTree(nnkBracketExpr, bindSym"valueToHost",
          copyNimTree(mapping.nimType)), value)
        let checked = newCall(bindSym"validateRuntimeValueAgainstType", value,
          representedType, globals)
        let decodedSym = genSym(nskLet, "runtimeMat")
        let checkDimensions = newCall(bindSym"validateRuntimeMatrixDimensions",
          decodedSym, rows, cols)
        return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(checked,
          newLetStmt(decodedSym, decoded), checkDimensions, decodedSym))
  # `VectorData[n]` is an opaque host-mapped family in the logistic example.
  # Its indexed-family codec supplies the full type witness and separately
  # checks that the FVec length equals n; this branch lets typed wrappers
  # carry that mapped value through the Value fallback as well.
  if not typeHead.isNil and typeHead.kind in {nnkIdent, nnkSym} and
      $typeHead == "VectorData":
    var indexedPayloadMapping = false
    for familyMapping in mappings:
      if familyMapping.isRuntimeIndexedNat and
          familyMapping.runtimeIndexedNatHasVectorDataPayload:
        indexedPayloadMapping = true
        break
    if indexedPayloadMapping:
      for mapping in mappings:
        if mapping.eponymName != "VectorData" or mapping.isRuntimeCodec or
            mapping.isRuntimeVector or mapping.isRuntimeList or
            mapping.isRuntimeOption or mapping.isRuntimeVariant or
            mapping.isRuntimeIndexedNat:
          continue
        let indexAst = runtimeIndexedNatIndexAst(eponymType, "VectorData")
        if indexAst.isNil: return nil
        let expectedLength = runtimeNatIndexExpr(indexAst, indexOverrides)
        if expectedLength.isNil: return nil
        let representedType = newCall(bindSym"callRuntimeValue",
          newCall(bindSym"runtimeGlobalValue", globals,
            newLit("VectorData")),
          newTree(nnkBracket, newCall(bindSym"natToValue", expectedLength,
            globals)))
        if toValue:
          let checkLength = newCall(bindSym"validateRuntimeVectorDataLength",
            value, expectedLength)
          let encoded = newCall(bindSym"toHostValueWithType", value,
            representedType)
          return newTree(nnkBlockExpr, newEmptyNode(),
            newStmtList(checkLength, encoded))
        let decoded = newCall(newTree(nnkBracketExpr, bindSym"valueToHost",
          copyNimTree(mapping.nimType)), value)
        let checked = newCall(bindSym"validateRuntimeValueAgainstType", value,
          representedType, globals)
        let decodedSym = genSym(nskLet, "runtimeVectorData")
        let checkLength = newCall(bindSym"validateRuntimeVectorDataLength",
          decodedSym, expectedLength)
        return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(checked,
          newLetStmt(decodedSym, decoded), checkLength, decodedSym))
  if toValue and eponymType.kind in {nnkIdent, nnkSym}:
    for mapping in mappings:
      if mapping.eponymName == $typeHead and
          not isSyntheticGenericRuntimeType(mapping) and
          not mapping.isRuntimeCodec and not mapping.isRuntimeVariant and
          not mapping.isRuntimeIndexedNat and
          not mapping.isRuntimeVector and not mapping.isRuntimeList and
          not mapping.isRuntimeOption and
          findHostRecord(records, mapping.eponymName) < 0:
        return newCall(bindSym"toHostValueWithType", value,
          runtimeTypeValueExpr(eponymType, globals, indexOverrides))
  if eponymType.kind in {nnkIdent, nnkSym}:
    var isGenericTypeParameter = false
    for mapping in mappings:
      if mapping.eponymName == $eponymType and
          isSyntheticGenericRuntimeType(mapping):
        isGenericTypeParameter = true
        break
    if isGenericTypeParameter:
      var fallback: NimNode
      if toValue:
        # A generic host value stays opaque unless an exact witness
        # branch above selected its recursive codec, but the opaque
        # box still carries the witness type when one matches (a leaf
        # mapping such as Channel): dropping it left runtime type
        # inference with unitTy for a mapped generic value once any
        # witness branch existed in the dispatch (#581). A speculative
        # type expression for an unmatched generic could mention an
        # Eponym binder (for example A) that does not exist as a
        # runtime global, so only the witness dispatch -- nil when
        # unmatched -- is safe here.
        let witness = runtimeGenericTypeWitnessExpr(eponymType, globals,
          mappings)
        fallback = if witness.isNil:
          newCall(newTree(nnkBracketExpr,
            bindSym"toHostValue", copyNimTree(nimType)), value)
        else:
          newCall(bindSym"toHostValueWithType", value, witness)
      else:
        fallback = newCall(newTree(nnkBracketExpr,
          bindSym"valueToHost", copyNimTree(nimType)), value)
      let genericCodec = runtimeGenericCodecConversionExpr(eponymType,
        nimType, value, toValue, globals, mappings, records, fallback)
      if not genericCodec.isNil: return genericCodec
  for mapping in mappings:
    if mapping.isRuntimeVector:
      let vector = runtimeVectorComponents(eponymType, mapping.eponymName)
      if not vector.elementType.isNil:
        # Lower the original supported Nat grammar while substituting named
        # Sigma/record indices as Nim operands. This keeps Eponym `add`/`mul`
        # mapped to checked integer helpers even when an operand is a host
        # field or tuple projection.
        let expectedLength = runtimeNatIndexExpr(vector.length, indexOverrides)
        var elementNimType = runtimeHostContainerElementType(nimType, false)
        if elementNimType.isNil:
          elementNimType = runtimeNimType(vector.elementType, mappings,
            records, allowDependentSigma)
        if expectedLength.isNil or elementNimType.isNil: return nil
        let itemSym = genSym(nskParam, "runtimeVectorItem")
        let codecGlobalsSym = genSym(nskParam, "runtimeVectorGlobals")
        if toValue:
          let encodedItem = runtimeValueConversionExpr(vector.elementType,
            elementNimType, itemSym, true, mappings, records,
            codecGlobalsSym, allowDependentSigma, indexOverrides)
          if encodedItem.isNil: return nil
          let encoder = newProc(params = @[bindSym"RuntimeValue",
            newIdentDefs(itemSym, elementNimType, newEmptyNode()),
            newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
            body = newStmtList(encodedItem))
          let elementTypeValue = runtimeRepresentedTypeValueExpr(
            vector.elementType, globals, mappings, indexOverrides)
          if not elementTypeValue.isNil:
            return newCall(bindSym"seqToVecValue", value, expectedLength,
              globals, newLit(mapping.eponymName), encoder, elementTypeValue)
          return newCall(bindSym"seqToVecValue", value, expectedLength,
            globals, newLit(mapping.eponymName), encoder)
        let decodedItem = runtimeValueConversionExpr(vector.elementType,
          elementNimType, itemSym, false, mappings, records,
          codecGlobalsSym, allowDependentSigma, indexOverrides)
        if decodedItem.isNil: return nil
        let decoder = newProc(params = @[elementNimType,
          newIdentDefs(itemSym, bindSym"RuntimeValue", newEmptyNode()),
          newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
          body = newStmtList(decodedItem))
        return newCall(bindSym"vecValueToSeq", value, expectedLength,
          globals, newLit(mapping.eponymName), decoder)
    elif mapping.isRuntimeList:
      let elementType = runtimeListElementType(eponymType, mapping.eponymName)
      if not elementType.isNil:
        var elementNimType = runtimeHostContainerElementType(nimType, false)
        if elementNimType.isNil:
          elementNimType = runtimeNimType(elementType, mappings, records,
            allowDependentSigma)
        if elementNimType.isNil: return nil
        let itemSym = genSym(nskParam, "runtimeListItem")
        let codecGlobalsSym = genSym(nskParam, "runtimeListGlobals")
        if toValue:
          let encodedItem = runtimeValueConversionExpr(elementType,
            elementNimType, itemSym, true, mappings, records,
            codecGlobalsSym, allowDependentSigma, indexOverrides)
          if encodedItem.isNil: return nil
          let encoder = newProc(params = @[bindSym"RuntimeValue",
            newIdentDefs(itemSym, elementNimType, newEmptyNode()),
            newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
            body = newStmtList(encodedItem))
          let elementTypeValue = runtimeRepresentedTypeValueExpr(
            elementType, globals, mappings, indexOverrides)
          if not elementTypeValue.isNil:
            return newCall(bindSym"seqToListValue", value, globals,
              newLit(mapping.eponymName), encoder, elementTypeValue)
          return newCall(bindSym"seqToListValue", value, globals,
            newLit(mapping.eponymName), encoder)
        let decodedItem = runtimeValueConversionExpr(elementType,
          elementNimType, itemSym, false, mappings, records,
          codecGlobalsSym, allowDependentSigma, indexOverrides)
        if decodedItem.isNil: return nil
        let decoder = newProc(params = @[elementNimType,
          newIdentDefs(itemSym, bindSym"RuntimeValue", newEmptyNode()),
          newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
          body = newStmtList(decodedItem))
        return newCall(bindSym"listValueToSeq", value, globals,
          newLit(mapping.eponymName), decoder)
    elif mapping.isRuntimeOption:
      let elementType = runtimeOptionElementType(eponymType,
        mapping.eponymName)
      if not elementType.isNil:
        var elementNimType = runtimeHostContainerElementType(nimType, true)
        if elementNimType.isNil:
          elementNimType = runtimeNimType(elementType, mappings, records,
            allowDependentSigma)
        if elementNimType.isNil: return nil
        let itemSym = genSym(nskParam, "runtimeOptionItem")
        let codecGlobalsSym = genSym(nskParam, "runtimeOptionGlobals")
        if toValue:
          let encodedItem = runtimeValueConversionExpr(elementType,
            elementNimType, itemSym, true, mappings, records,
            codecGlobalsSym, allowDependentSigma, indexOverrides)
          if encodedItem.isNil: return nil
          let encoder = newProc(params = @[bindSym"RuntimeValue",
            newIdentDefs(itemSym, elementNimType, newEmptyNode()),
            newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
            body = newStmtList(encodedItem))
          let elementTypeValue = runtimeRepresentedTypeValueExpr(
            elementType, globals, mappings, indexOverrides)
          if not elementTypeValue.isNil:
            return newCall(bindSym"optionToValue", value, globals,
              newLit(mapping.eponymName), encoder, elementTypeValue)
          return newCall(bindSym"optionToValue", value, globals,
            newLit(mapping.eponymName), encoder)
        let decodedItem = runtimeValueConversionExpr(elementType,
          elementNimType, itemSym, false, mappings, records,
          codecGlobalsSym, allowDependentSigma, indexOverrides)
        if decodedItem.isNil: return nil
        let decoder = newProc(params = @[elementNimType,
          newIdentDefs(itemSym, bindSym"RuntimeValue", newEmptyNode()),
          newIdentDefs(codecGlobalsSym, bindSym"Globals", newEmptyNode())],
          body = newStmtList(decodedItem))
        return newCall(bindSym"valueToOption", value, globals,
          newLit(mapping.eponymName), decoder)
  let sigma = runtimeSigmaComponentsForCodec(eponymType, mappings,
    allowDependentSigma)
  if not sigma.first.isNil:
    if nimType.kind notin {nnkTupleConstr, nnkTupleTy} or nimType.len != 2:
      return nil
    # Named tuple carriers (`tuple[first: int, second: bool]`, the
    # manual/derived witness spelling) wrap each field type in an
    # IdentDefs; the recursive codec needs the field type itself,
    # or a nested Sigma component reads as no codec (#581).
    let firstNimType = runtimeHostSigmaFieldType(nimType, 0)
    let secondNimType = runtimeHostSigmaFieldType(nimType, 1)
    if firstNimType.isNil or secondNimType.isNil: return nil
    if toValue:
      let firstValue = newTree(nnkBracketExpr, value, newLit(0))
      let first = runtimeValueConversionExpr(sigma.first, firstNimType,
        firstValue, true, mappings, records,
        globals, allowDependentSigma, indexOverrides)
      var secondOverrides = indexOverrides
      if sigma.binder.len > 0:
        secondOverrides.add((sigma.binder, firstValue))
      let second = runtimeValueConversionExpr(sigma.second, secondNimType,
        newTree(nnkBracketExpr, value, newLit(1)), true, mappings, records,
        globals, allowDependentSigma, secondOverrides)
      if first.isNil or second.isNil: return nil
      return newCall(bindSym"pairValue", first, second)
    let firstValue = newCall(bindSym"runtimePairFirst", value)
    let secondValue = newCall(bindSym"runtimePairSecond", value)
    let first = runtimeValueConversionExpr(sigma.first, firstNimType,
      firstValue, false, mappings, records, globals, allowDependentSigma,
      indexOverrides)
    var secondOverrides = indexOverrides
    if sigma.binder.len > 0:
      secondOverrides.add((sigma.binder, first))
    let second = runtimeValueConversionExpr(sigma.second, secondNimType,
      secondValue, false, mappings, records, globals, allowDependentSigma,
      secondOverrides)
    if first.isNil or second.isNil: return nil
    return newTree(nnkTupleConstr, first, second)
  if eponymType.kind == nnkIdent:
    var isDeclaredType = $eponymType in ["Int", "Nat", "Bool"] or
      findHostRecord(records, $eponymType) >= 0
    for mapping in mappings:
      if mapping.eponymName == $eponymType and
          not isSyntheticGenericRuntimeType(mapping): isDeclaredType = true
    if toValue and not isDeclaredType:
      let representedType = runtimeRepresentedTypeValueExpr(eponymType,
        globals, mappings, indexOverrides)
      if not representedType.isNil:
        return newCall(bindSym"toHostValueWithType", value, representedType)
    let recordIndex = findHostRecord(records, $eponymType)
    if recordIndex >= 0:
      let record = records[recordIndex]
      if record.isVariant:
        if record.hasDependentField or record.constructors.len == 0:
          return nil
        var constructorNames = newNimNode(nnkBracket)
        for constructor in record.constructors:
          constructorNames.add(newLit(constructor))
        let namesSeq = newTree(nnkPrefix, ident"@", constructorNames)
        if toValue:
          return newCall(bindSym"enumToValue", value, globals, namesSeq)
        return newCall(newTree(nnkBracketExpr, bindSym"valueToEnum", nimType),
                       value, globals, namesSeq)
      let dependenciesCodecChecked =
        runtimeRecordDependenciesCodecSupported(record, mappings)
      if (record.hasDependentField and not record.trustDependentFields and
          not dependenciesCodecChecked) or record.fields.len == 0:
        return nil
      let recordAllowsDependentFields = allowDependentSigma or
        record.trustDependentFields
      if toValue:
        var convertedFields: seq[NimNode] = @[]
        var indexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
        for field in record.fields:
          # The recorded plan carrier (#805 Gate 1 row 3), not the
          # surface walk's spelling: a Bool-as-int field's host
          # carrier is `int`, where the walk spelled `bool`.
          let fieldType = if not field.hostType.isNil:
              copyNimTree(field.hostType)
            else:
              runtimeNimType(field.eponymType, mappings, records,
                             recordAllowsDependentFields)
          if fieldType.isNil: return nil
          let fieldValue = newTree(nnkDotExpr, value, ident(field.name))
          let converted = runtimeValueConversionExpr(field.eponymType,
            fieldType, fieldValue, true, mappings, records, globals,
            recordAllowsDependentFields, indexOverrides)
          if converted.isNil: return nil
          convertedFields.add(converted)
          indexOverrides.add((field.name, fieldValue))
        var tail = newCall(bindSym"unitValue")
        for i in countdown(convertedFields.high, 0):
          tail = newCall(bindSym"pairValue", convertedFields[i], tail)
        return tail
      var current = value
      var fields = newNimNode(nnkObjConstr)
      fields.add(nimType)
      var decodeBody = newStmtList()
      var indexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
      for field in record.fields:
        let fieldType = if not field.hostType.isNil:
            copyNimTree(field.hostType)
          else:
            runtimeNimType(field.eponymType, mappings, records,
                           recordAllowsDependentFields)
        if fieldType.isNil: return nil
        let fieldSym = genSym(nskLet, field.name)
        let converted = runtimeValueConversionExpr(field.eponymType,
          fieldType, newCall(bindSym"runtimePairFirst", current), false,
          mappings, records, globals, recordAllowsDependentFields,
          indexOverrides)
        if converted.isNil: return nil
        decodeBody.add(newLetStmt(fieldSym, converted))
        fields.add(newTree(nnkExprColonExpr, ident(field.name), fieldSym))
        indexOverrides.add((field.name, fieldSym))
        current = newCall(bindSym"runtimePairSecond", current)
      decodeBody.add(fields)
      return newBlockStmt(decodeBody)
  let valueFn = runtimeValueConverter(eponymType, nimType, toValue, records)
  if valueFn.isNil: return nil
  if simpleRuntimeCodec(eponymType) == "bool" or
      (simpleRuntimeCodec(eponymType) == "nat" and not toValue):
    return newCall(valueFn, value, globals)
  if simpleRuntimeCodec(eponymType) == "nat" and toValue:
    return newCall(bindSym"natToValue", value, globals)
  if simpleRuntimeCodec(eponymType) == "nat" and not toValue:
    return newCall(bindSym"valueToNat", value, globals)
  newCall(valueFn, value)

type BinderClassification = ref object
  ## Recorded classification of a definition's generic (bracket) binders:
  ## computed once per (declaration, mappings, records, flags) by
  ## `classifyBinders` and read by every wrapper/boundary site, instead of
  ## each site recomputing `genericRuntimeInfo` with its own flag set
  ## (issue #805). The flags that produced the classification are fields of
  ## the record, so a site can verify it is reading the variant it asked
  ## for; flag variants are semantic (e.g. the dynamic wrapper admits
  ## value binders the typed wrapper rejects), so they remain distinct
  ## recorded classifications rather than one union classification.
  allowGenericValues: bool
  allowUnmappedValues: bool
  allowDependentSigma: bool
  allowGenericFunctionValues: bool
  allowGenericTypeBodyUse: bool
  genericParams: NimNode
  typeNames: seq[string]
  genericNames: seq[NimNode]
  genericNatArgs: seq[bool]
  genericBoolArgs: seq[bool]
  genericIntArgs: seq[bool]
  genericValueArgs: seq[bool]
  genericValueTypes: seq[NimNode]
  genericValueTypeNames: seq[string]
  genericValueTypeExprs: seq[NimNode]
  genericMappedTypes: seq[NimNode]
  genericMappedNimTypes: seq[NimNode]
  codecMappings: seq[HostRuntimeType]
  error: string

type BinderClassificationCache = ref object
  ## Per-block record of binder classifications, created once in
  ## `eponymBlockExpansion` and threaded to the wrapper emitters.
  ## Entries keyed by declaration node identity plus the
  ## mapping/record environment stamp and flags (#581): hashing
  ## a repr key per classification exhausted the macro VM
  ## iteration budget on container-of-HO blocks. The environment
  ## only grows during a block expansion, so its length plus
  ## last names identify it.
  entries: seq[tuple[decl: NimNode, stamp: string, flags: int,
    classification: BinderClassification]]

proc genericRuntimeInfo(decl: NimNode,
                        mappings: seq[HostRuntimeType],
                        records: seq[HostRecord],
                        allowGenericValues = false,
                        allowUnmappedValues = false,
                        allowDependentSigma = false,
                        allowGenericFunctionValues = false,
                        allowGenericTypeBodyUse = false):
    BinderClassification =
  result = BinderClassification()
  result.allowGenericValues = allowGenericValues
  result.allowUnmappedValues = allowUnmappedValues
  result.allowDependentSigma = allowDependentSigma
  result.allowGenericFunctionValues = allowGenericFunctionValues
  result.allowGenericTypeBodyUse = allowGenericTypeBodyUse
  result.genericParams = newEmptyNode()
  result.codecMappings = mappings
  if decl[2].kind == nnkEmpty:
    return
  result.genericParams = newNimNode(nnkGenericParams)
  for param in decl[2]:
    if param.kind != nnkIdentDefs or param[^2].kind == nnkEmpty:
      result.error = "runtime wrappers require explicitly typed generic binders"
      return
    let binderType = nimTypeToEponym(param[^2])
    let binderTypeHead = runtimeTypeHead(param[^2])
    let binderTypeHeadName = if binderTypeHead.kind == nnkIdent:
      $binderTypeHead else: ""
    let hostRecordIndex = findHostRecord(records, binderTypeHeadName)
    let hasRecordValueCodec = hostRecordIndex >= 0 and
      not records[hostRecordIndex].isVariant and
      not runtimeNimType(param[^2], mappings, records,
        allowDependentSigma).isNil
    var mappedBinder: HostRuntimeType
    var hasMappedBinder = false
    var hasStructuralValueCodec =
      not runtimeSigmaComponentsForCodec(param[^2], mappings,
        allowDependentSigma).first.isNil
    if hasRecordValueCodec:
      hasStructuralValueCodec = true
    if allowGenericFunctionValues and
        containsEponymPiType(param[^2]):
      hasStructuralValueCodec = true
    for mapping in mappings:
      # Witness mappings carry no Eponym name; without this skip an
      # empty binderType (Pi/Sigma binder) matches the first witness
      # and the binder is misclassified as mapped to its carrier.
      if mapping.isRuntimeTypeWitness: continue
      if mapping.eponymName == binderType:
        if hasRecordValueCodec:
          hasStructuralValueCodec = true
        else:
          mappedBinder = mapping
          hasMappedBinder = true
          break
      if mapping.eponymName == binderTypeHeadName:
        if mapping.isRuntimeVector:
          hasStructuralValueCodec = true
        elif mapping.isRuntimeList and
            not runtimeListElementType(param[^2], mapping.eponymName).isNil:
          hasStructuralValueCodec = true
        elif mapping.isRuntimeOption and
            not runtimeOptionElementType(param[^2], mapping.eponymName).isNil:
          hasStructuralValueCodec = true
        elif hasRecordValueCodec:
          hasStructuralValueCodec = true
        else:
          mappedBinder = mapping
          hasMappedBinder = true
          break
    if binderType notin ["Univ", "Nat", "Bool", "Int"] and
        not hasMappedBinder and
        not (allowGenericValues and hasStructuralValueCodec) and
        not allowUnmappedValues:
      result.error = "runtime wrappers currently support only type-level " &
        "binders annotated with Univ, primitive value indices, or values " &
        "with an explicit runtimeType mapping"
      return
    for i in 0 ..< param.len - 2:
      let name = $param[i]
      if name in result.genericNames.mapIt($it):
        result.error = "duplicate generic runtime parameter '" & name & "'"
        return
      if binderType == "Univ" and not allowGenericTypeBodyUse and
          decl.len > 6 and not decl[6].isNil and
          mentionsName(decl[6], name):
        result.error = "generic type parameter '" & name &
          "' is used by the runtime body; an explicit runtime type " &
          "representation is required"
        return
      let genericName = copyNimTree(param[i])
      result.genericNames.add(genericName)
      result.genericMappedTypes.add(nil)
      result.genericMappedNimTypes.add(nil)
      result.genericValueArgs.add(false)
      result.genericValueTypes.add(nil)
      result.genericValueTypeNames.add("")
      result.genericValueTypeExprs.add(copyNimTree(param[^2]))
      if binderType == "Univ":
        result.typeNames.add(name)
        result.genericParams.add(newIdentDefs(copyNimTree(param[i]),
          newEmptyNode(), newEmptyNode()))
        result.genericNatArgs.add(false)
        result.genericBoolArgs.add(false)
        result.genericIntArgs.add(false)
        result.codecMappings.add(HostRuntimeType(eponymName: name,
          nimType: copyNimTree(param[i])))
      elif binderType == "Nat":
        let staticInt = newTree(nnkBracketExpr, ident"static", ident"int")
        result.genericParams.add(newIdentDefs(copyNimTree(param[i]), staticInt,
          newEmptyNode()))
        result.genericNatArgs.add(true)
        result.genericBoolArgs.add(false)
        result.genericIntArgs.add(false)
      elif binderType == "Bool":
        let staticBool = newTree(nnkBracketExpr, ident"static", ident"bool")
        result.genericParams.add(newIdentDefs(copyNimTree(param[i]), staticBool,
          newEmptyNode()))
        result.genericNatArgs.add(false)
        result.genericBoolArgs.add(true)
        result.genericIntArgs.add(false)
      else:
        if allowGenericValues and hasStructuralValueCodec:
          result.genericParams.add(newIdentDefs(copyNimTree(param[i]),
            bindSym"RuntimeValue", newEmptyNode()))
          result.genericNatArgs.add(false)
          result.genericBoolArgs.add(false)
          result.genericIntArgs.add(false)
          result.genericValueArgs[^1] = true
          result.genericValueTypes[^1] = copyNimTree(param[^2])
          continue
        if hasMappedBinder:
          let staticMapped = newTree(nnkBracketExpr, ident"static",
                                     copyNimTree(mappedBinder.nimType))
          result.genericParams.add(newIdentDefs(copyNimTree(param[i]),
            staticMapped, newEmptyNode()))
          result.genericNatArgs.add(false)
          result.genericBoolArgs.add(false)
          result.genericIntArgs.add(false)
          result.genericMappedTypes[^1] = copyNimTree(param[^2])
          result.genericMappedNimTypes[^1] = copyNimTree(mappedBinder.nimType)
          continue
        if binderType == "Int":
          let staticInt = newTree(nnkBracketExpr, ident"static", ident"int")
          result.genericParams.add(newIdentDefs(copyNimTree(param[i]), staticInt,
            newEmptyNode()))
          result.genericNatArgs.add(false)
          result.genericBoolArgs.add(false)
          result.genericIntArgs.add(true)
          continue
        if allowUnmappedValues:
          result.genericParams.add(newIdentDefs(copyNimTree(param[i]),
            bindSym"RuntimeValue", newEmptyNode()))
          result.genericNatArgs.add(false)
          result.genericBoolArgs.add(false)
          result.genericIntArgs.add(false)
          result.genericValueArgs[^1] = true
          if param[^2].kind == nnkIdent:
            result.genericValueTypeNames[^1] = binderType
          continue
        let staticInt = newTree(nnkBracketExpr, ident"static", ident"int")
        result.genericParams.add(newIdentDefs(copyNimTree(param[i]), staticInt,
          newEmptyNode()))
        result.genericNatArgs.add(false)
        result.genericBoolArgs.add(false)
        result.genericIntArgs.add(true)

proc classifyBinders(cache: BinderClassificationCache, decl: NimNode,
                     mappings: seq[HostRuntimeType],
                     records: seq[HostRecord],
                     allowGenericValues = false,
                     allowUnmappedValues = false,
                     allowDependentSigma = false,
                     allowGenericFunctionValues = false,
                     allowGenericTypeBodyUse = false):
    BinderClassification =
  ## Read the recorded binder classification for `decl` under these flags,
  ## computing and recording it on first use within the block. A nil cache
  ## (callers outside a block expansion) computes directly.
  if cache.isNil:
    return genericRuntimeInfo(decl, mappings, records, allowGenericValues,
      allowUnmappedValues, allowDependentSigma, allowGenericFunctionValues,
      allowGenericTypeBodyUse)
  let stamp = $mappings.len & "|" & $records.len & "|" &
    (if mappings.len > 0: mappings[^1].eponymName else: "") &
    "|" & (if records.len > 0: records[^1].name else: "")
  var flags = 0
  for flag in [allowGenericValues, allowUnmappedValues,
      allowDependentSigma, allowGenericFunctionValues,
      allowGenericTypeBodyUse]:
    flags = flags * 2 + (if flag: 1 else: 0)
  for entry in cache.entries:
    if entry.decl == decl and entry.stamp == stamp and
        entry.flags == flags:
      return entry.classification
  result = genericRuntimeInfo(decl, mappings, records, allowGenericValues,
    allowUnmappedValues, allowDependentSigma, allowGenericFunctionValues,
    allowGenericTypeBodyUse)
  cache.entries.add((decl: decl, stamp: stamp, flags: flags,
    classification: result))

proc callbackCanDeferGenericInference(params: NimNode, paramIndex: int,
    typeNames: seq[string]): bool =
  ## Nim does not revisit an earlier callback argument after it infers a
  ## generic type from a later value argument. Leave that callback untyped in
  ## the generated wrapper; invoking it in the wrapper body still checks its
  ## concrete argument and result types.
  if paramIndex <= 0 or paramIndex >= params.len or
      params[paramIndex].kind != nnkIdentDefs:
    return false
  let callbackType = params[paramIndex][^2]
  if runtimeProcParts(callbackType).resultType.isNil:
    return false
  for genericName in typeNames:
    if not mentionsName(callbackType, genericName):
      continue
    for otherIndex in 1 ..< params.len:
      if otherIndex == paramIndex or params[otherIndex].kind != nnkIdentDefs:
        continue
      let otherType = params[otherIndex][^2]
      if runtimeProcParts(otherType).resultType.isNil and
          mentionsName(otherType, genericName):
        return true

proc genericRuntimeValueArgs(generic: BinderClassification,
    globals: NimNode, mappings: seq[HostRuntimeType],
    records: seq[HostRecord]): seq[NimNode] =
  for i, genericName in generic.genericNames:
    if generic.genericNatArgs[i]:
      result.add(newCall(bindSym"natToValue", copyNimTree(genericName),
                         globals))
    elif generic.genericBoolArgs[i]:
      result.add(newCall(bindSym"boolToValue", copyNimTree(genericName),
                         globals))
    elif generic.genericIntArgs[i]:
      result.add(newCall(bindSym"intToValue", copyNimTree(genericName)))
    elif not generic.genericMappedTypes[i].isNil:
      let encoded = runtimeValueConversionExpr(
        generic.genericMappedTypes[i], generic.genericMappedNimTypes[i],
        copyNimTree(genericName), true, mappings, records, globals)
      if encoded.isNil:
        error("generic runtime value needs a codec for Eponym type '" &
          repr(generic.genericMappedTypes[i]) & "'")
      result.add(encoded)
    else:
      let typeWitness = runtimeGenericTypeWitnessExpr(genericName, globals,
        mappings)
      if typeWitness.isNil:
        result.add(newCall(bindSym"vType", newLit(0)))
      else:
        result.add(newCall(bindSym"runtimeTypeWitnessOrUniverse", typeWitness))

proc isOpaqueNullaryBinding(binding: HostPostulateBinding,
                            checkedGlobals: Globals): bool =
  if binding.eponymTypes.len != 1: return false
  try:
    discard validateHostOpaqueNullaryType(checkedGlobals,
      binding.postulateName, binding.eponymTypes[0])
    true
  except ValueError:
    false

proc bindingCall(binding: HostPostulateBinding, bindingsSym, globalsSym: NimNode,
                 mappings: seq[HostRuntimeType], records: seq[HostRecord],
                 checkedGlobals: Globals): NimNode =
  let nameLit = newLit(binding.postulateName)
  if binding.rawValue:
    return newCall(bindSym"bindHostValueNary", bindingsSym, globalsSym,
                   nameLit, binding.implementation)
  if binding.eponymTypes.len == 2 and
      isCheckedIntType(checkedGlobals, binding.eponymTypes[0]) and
      isCheckedNatType(checkedGlobals, binding.eponymTypes[1]):
    return newCall(bindSym"bindHostIntToNat", bindingsSym, globalsSym,
                   nameLit, binding.implementation)
  # A dependent callback can have a quantity-1 handle binder while its
  # host representation is the ordinary closure type.  The typed binding
  # names remain useful for the representation forwarder, but the fallback
  # Value binding must derive its codecs from the postulate's actual Pi
  # domain rather than treating the callback as an opaque atom.
  if binding.eponymTypes.len == 2 and binding.postulateName in checkedGlobals:
    let entry = checkedGlobals[binding.postulateName]
    if not entry.ty.isNil and entry.ty.kind == tPi and
        not entry.ty.dom.isNil and entry.ty.dom.kind == tPi:
      var refNames = initTable[int, string]()
      for gname, gentry in checkedGlobals:
        if not gentry.tm.isNil and gentry.tm.kind == tR:
          refNames[gentry.tm.refId] = gname
      let callbackType = runtimeTermTypeAst(entry.ty.dom, @[], refNames)
      let resultType = runtimeTermTypeAst(entry.ty.scope.bdy, @[], refNames)
      let callbackNimType = if callbackType.isNil: nil else:
        runtimeNimType(callbackType, mappings, records)
      let resultNimType = if resultType.isNil: nil else:
        runtimeNimType(resultType, mappings, records)
      if not callbackNimType.isNil and not resultNimType.isNil:
        let runtimeArg = ident"runtimeCallbackArgument"
        let decoded = runtimeValueConversionExpr(callbackType,
          callbackNimType, runtimeArg, false, mappings, records,
          ident"runtimeGlobals")
        if not decoded.isNil:
          let hostResult = newCall(binding.implementation, decoded)
          let encoded = runtimeValueConversionExpr(resultType, resultNimType,
            hostResult, true, mappings, records, ident"runtimeGlobals")
          if not encoded.isNil:
            let adapter = newProc(params = @[bindSym"RuntimeValue",
              newIdentDefs(runtimeArg, bindSym"RuntimeValue", newEmptyNode())],
              body = newStmtList(encoded))
            return newCall(bindSym"bindHostValue", bindingsSym, globalsSym,
              nameLit, newCall(bindSym"vHostFunc", adapter))
  if isOpaqueNullaryBinding(binding, checkedGlobals):
    var nimType: NimNode = nil
    for mapping in mappings:
      if mapping.eponymName == binding.eponymTypes[0]:
        nimType = mapping.nimType
        break
    if nimType.isNil:
      error("bindPostulate for '" & binding.postulateName &
        "' needs runtimeType(" & binding.eponymTypes[0] & ", NimType)")
    var genericAdapter = newNimNode(nnkBracketExpr)
    genericAdapter.add(bindSym"bindHostOpaqueNullary")
    genericAdapter.add(nimType)
    return newCall(genericAdapter, bindingsSym, globalsSym, nameLit,
      newLit(binding.eponymTypes[0]), binding.implementation)
  if binding.pairResult:
    let bindingForm = if binding.trustedPairIndex:
      "bindPostulatePairTrusted"
    else:
      "bindPostulatePair"
    let pairType = if not binding.pairResultType.isNil:
      copyNimTree(binding.pairResultType)
    else:
      newCall(ident"Sig",
        ident(binding.eponymTypes[binding.pairArgCount]),
        ident(binding.eponymTypes[binding.pairArgCount + 1]))
    let pairNimType = runtimeNimType(pairType, mappings, records,
                                    binding.trustedPairIndex)
    if pairNimType.isNil:
      error(bindingForm & " needs runtime codecs for both pair fields")
    var runtimeArgs: seq[NimNode] = @[]
    var decodedArgs: seq[NimNode] = @[]
    var adapterBody = newStmtList()
    var pairIndexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
    for i in 0 ..< binding.pairArgCount:
      let eponymArgType = ident(binding.eponymTypes[i])
      let nimArgType = runtimeNimType(eponymArgType, mappings, records)
      if nimArgType.isNil:
        error(bindingForm & " needs a runtime codec for argument '" &
          binding.eponymTypes[i] & "'")
      let runtimeArg = genSym(nskParam, "runtimeArgument")
      runtimeArgs.add(runtimeArg)
      let decoded = runtimeValueConversionExpr(eponymArgType, nimArgType,
        runtimeArg, false, mappings, records, globalsSym)
      if decoded.isNil:
        error(bindingForm & " could not build an argument codec")
      let decodedArg = genSym(nskLet, "hostPairArgument")
      adapterBody.add(newLetStmt(decodedArg, decoded))
      decodedArgs.add(decodedArg)
      if i < binding.pairResultArgNames.len and
          binding.pairResultArgNames[i].len > 0:
        pairIndexOverrides.add((binding.pairResultArgNames[i], decodedArg))
    let hostResult = genSym(nskLet, "hostPairResult")
    let encodedResult = runtimeValueConversionExpr(pairType, pairNimType,
      hostResult, true, mappings, records, globalsSym,
      binding.trustedPairIndex, pairIndexOverrides)
    if encodedResult.isNil:
      error(bindingForm & " could not build a value codec")
    var implementationCall = newCall(binding.implementation)
    for decodedArg in decodedArgs:
      implementationCall.add(decodedArg)
    adapterBody.add(newLetStmt(hostResult, implementationCall))
    adapterBody.add(encodedResult)
    var adapterValue = newCall(bindSym"vHostFunc",
      newProc(params = @[bindSym"RuntimeValue",
        newIdentDefs(runtimeArgs[^1], bindSym"RuntimeValue", newEmptyNode())],
        body = adapterBody))
    if binding.pairArgCount > 1:
      for i in countdown(binding.pairArgCount - 2, 0):
        let partialBody = newStmtList(adapterValue)
        let partialProc = newProc(params = @[bindSym"RuntimeValue",
          newIdentDefs(runtimeArgs[i], bindSym"RuntimeValue", newEmptyNode())],
          body = partialBody)
        adapterValue = newCall(bindSym"vHostFunc", partialProc)
    return newCall(bindSym"bindHostValue", bindingsSym, globalsSym,
                   nameLit, adapterValue)
  var adapterTypes = binding.eponymTypes
  var usesCustomCodec = false
  for typeName in binding.eponymTypes:
    for mapping in mappings:
      if mapping.eponymName == typeName and mapping.isRuntimeCodec:
        usesCustomCodec = true
  if binding.eponymTypes.len == 1 and usesCustomCodec:
    adapterTypes = @[binding.eponymTypes[0], binding.eponymTypes[0]]
  if binding.eponymTypes.len >= 7 or usesCustomCodec or binding.mutableArgs:
    let argumentCount = adapterTypes.len - 1
    var decodedArgs: seq[NimNode] = @[]
    var decodedArgDecls = newStmtList()
    for i in 0 ..< argumentCount:
      let eponymType = ident(adapterTypes[i])
      let nimType = runtimeNimType(eponymType, mappings, records)
      if nimType.isNil:
        error("bindPostulate for '" & binding.postulateName &
          "' needs a runtime codec for argument type '" &
          adapterTypes[i] & "'")
      let decoded = runtimeValueConversionExpr(eponymType, nimType,
        newTree(nnkBracketExpr, ident"runtimeArguments", newLit(i)), false,
        mappings, records, ident"runtimeGlobals")
      if decoded.isNil:
        error("bindPostulate could not build a runtime codec for argument '" &
          adapterTypes[i] & "'")
      if binding.mutableArgs:
        let decodedArg = genSym(nskVar, "hostArgument")
        decodedArgs.add(decodedArg)
        decodedArgDecls.add(newVarStmt(decodedArg, decoded))
      else:
        decodedArgs.add(decoded)
    let resultEponymType = ident(adapterTypes[^1])
    let resultNimType = runtimeNimType(resultEponymType, mappings, records)
    if resultNimType.isNil:
      error("bindPostulate for '" & binding.postulateName &
        "' needs a runtime codec for result type '" &
        adapterTypes[^1] & "'")
    var implementationCall = newCall(binding.implementation)
    for decodedArg in decodedArgs:
      implementationCall.add(decodedArg)
    let encodedResult = runtimeValueConversionExpr(resultEponymType,
      resultNimType, implementationCall, true, mappings, records,
      ident"runtimeGlobals")
    if encodedResult.isNil:
      error("bindPostulate could not build a runtime codec for result '" &
        adapterTypes[^1] & "'")
    let runtimeArgsSym = ident"runtimeArguments"
    let runtimeGlobalsSym = ident"runtimeGlobals"
    var adapterBody = decodedArgDecls
    adapterBody.add(encodedResult)
    let adapter = newProc(params = @[bindSym"RuntimeValue",
      newIdentDefs(runtimeArgsSym,
        newTree(nnkBracketExpr, ident"seq", bindSym"RuntimeValue"), newEmptyNode()),
      newIdentDefs(runtimeGlobalsSym, bindSym"Globals", newEmptyNode())],
      body = adapterBody)
    return newCall(bindSym"bindHostValueNary", bindingsSym, globalsSym,
      nameLit, adapter)
  if binding.eponymTypes.len == 0:
    return newCall(bindSym"bindHostIntUnary", bindingsSym, globalsSym,
                   nameLit, binding.implementation)
  var typeIndexes: seq[int] = @[]
  let isNatType = proc(typeIndex: int): bool =
    if typeIndex < 0 or typeIndex >= binding.eponymTypes.len: return false
    let typeName = binding.eponymTypes[typeIndex]
    isCheckedNatType(checkedGlobals, typeName)
  if binding.eponymTypes.len == 2 and isNatType(1):
    typeIndexes = @[0]
  elif binding.eponymTypes.len == 2:
    typeIndexes = @[0, 1]
  elif binding.eponymTypes.len == 3 and isNatType(0):
    typeIndexes = @[1, 2]
  else:
    for i in 0 ..< binding.eponymTypes.len:
      typeIndexes.add(i)
  var typeArgs: seq[NimNode] = @[]
  for typeIndex in typeIndexes:
    let eponymName = binding.eponymTypes[typeIndex]
    var nimType: NimNode = nil
    for mapping in mappings:
      if mapping.eponymName == eponymName:
        nimType = mapping.nimType
        break
    if nimType.isNil:
      error("bindPostulate for '" & binding.postulateName &
        "' needs runtimeType(" & eponymName & ", NimType)")
    typeArgs.add(nimType)
  let natOpaqueHomogeneous = binding.eponymTypes.len == 3 and
    isNatType(0) and typeArgs[0].repr == typeArgs[1].repr
  let adapter =
    if binding.eponymTypes.len == 1: bindSym"bindHostOpaqueUnary"
    elif binding.eponymTypes.len == 2 and isNatType(1):
      bindSym"bindHostOpaqueNatUnary"
    elif binding.eponymTypes.len == 2: bindSym"bindHostOpaqueMapUnary"
    elif binding.eponymTypes.len == 3 and isNatType(0):
      if natOpaqueHomogeneous: bindSym"bindHostNatOpaqueBinary"
      else: bindSym"bindHostNatOpaqueMapBinary"
    elif binding.eponymTypes.len == 3: bindSym"bindHostOpaqueBinary"
    elif binding.eponymTypes.len == 4: bindSym"bindHostOpaqueTernary"
    elif binding.eponymTypes.len == 5: bindSym"bindHostOpaqueQuaternary"
    elif binding.eponymTypes.len == 6: bindSym"bindHostOpaqueQuinary"
    else:
      error("unsupported bindPostulate codec combination for '" &
            binding.postulateName & "'")
  var genericAdapter = newNimNode(nnkBracketExpr)
  genericAdapter.add(adapter)
  let genericTypeArgs = if natOpaqueHomogeneous: typeArgs[0 .. 0] else: typeArgs
  for typeArg in genericTypeArgs:
    genericAdapter.add(typeArg)
  var call = newCall(genericAdapter, bindingsSym, globalsSym, nameLit)
  if binding.eponymTypes.len == 2 and isNatType(1):
    call.add(newLit(binding.eponymTypes[0]))
  elif binding.eponymTypes.len == 3 and isNatType(0):
    call.add(newLit(binding.eponymTypes[1]))
    call.add(newLit(binding.eponymTypes[2]))
  else:
    for eponymName in binding.eponymTypes:
      call.add(newLit(eponymName))
  call.add(binding.implementation)
  call

proc unsupportedRuntimeWrapper(decl: NimNode, defName: string,
                               mappings: seq[HostRuntimeType],
                               records: seq[HostRecord],
                               allowDependentSigma = false,
                               gateMessage = "",
                               failureReason = ""): NimNode =
  let params = decl[3]
  # Issue #805: when the typed-wrapper analysis already pinpointed the
  # rejected shape, report that reason instead of re-deriving a cruder one.
  var reason = if failureReason.len > 0: failureReason
    else: "unsupported generic or higher-order signature"
  if failureReason.len > 0:
    discard
  elif decl[2].kind != nnkEmpty:
    reason = "generic Eponym procedures do not yet have runtime wrappers"
  elif params.len == 0 or params[0].kind == nnkEmpty:
    reason = "Eponym procedure has no explicit runtime result type"
  elif not runtimeProcParts(params[0]).resultType.isNil and
      not hasClosurePragma(params[0]):
    reason = "Nim function results require {.closure.} because checked " &
      "Eponym functions may capture runtime state"
  elif runtimeNimType(params[0], mappings, records,
                      allowDependentSigma).isNil:
    reason = "no runtime codec for Eponym result type '" & repr(params[0]) & "'"
  else:
    for i in 1 ..< params.len:
      let p = params[i]
      if p.kind != nnkIdentDefs:
        reason = "unsupported Nim parameter declaration for Eponym procedure '" &
          defName & "'"
        break
      if runtimeNimType(p[^2], mappings, records,
                        allowDependentSigma).isNil:
        reason = "no runtime codec for Eponym parameter type '" & repr(p[^2]) & "'"
        break
  let name = ident(defName)
  # Issue #478: a gated def that cannot get a typed wrapper still reports
  # the gating reason, not the wrapper-support reason.
  let message = if gateMessage.len > 0: newLit(gateMessage)
    else: newLit("eponymBlock wrapper '" & defName & "': " & reason &
    "; add runtimeType for an opaque postulated type or use a supported primitive")
  result = quote do:
    template `name`*(args: varargs[untyped]): untyped =
      {.error: `message`.}

proc unreconstructableRuntimeWrapper(defName: string,
                                     gateMessage = ""): NimNode =
  let name = ident(defName)
  # Issue #478: see unsupportedRuntimeWrapper's gateMessage.
  let message = if gateMessage.len > 0: newLit(gateMessage)
    else: newLit("eponymBlock wrapper '" & defName &
    "' checked successfully, but no supported Nim runtime representation " &
    "exists; cannot reconstruct a supported Nim signature from the checked " &
    "Eponym type. Add an explicit Nim proc signature or use runtimeValue(" &
    defName & ")")
  result = quote do:
    template `name`*(args: varargs[untyped]): untyped =
      {.error: `message`.}

proc runtimePiValueSlots(globals: Globals, defName: string,
                         wrapperNames: seq[string]):
                         tuple[slots: seq[bool], aligned: bool,
                               prefixAligned: bool] =
  ## Whether each checked Pi binder needs a runtime argument. Also verify
  ## that wrapper values correspond to binders in the same order. A checked
  ## suffix after the wrapper telescope can be a function-valued result;
  ## `prefixAligned` records that case without claiming the whole telescope
  ## is aligned.
  result.aligned = defName in globals
  result.prefixAligned = result.aligned
  if not result.aligned: return
  var ty = globals[defName].ty
  var i = 0
  while not ty.isNil and ty.kind == tPi:
    if i < wrapperNames.len and ty.scope.adv.len > 0 and
        ty.scope.adv != "_" and
        cmpIgnoreStyle(ty.scope.adv, wrapperNames[i]) != 0:
      result.prefixAligned = false
      result.aligned = false
    elif i >= wrapperNames.len:
      result.aligned = false
    result.slots.add(ty.qty != q0)
    ty = ty.scope.bdy
    inc i
  if i < wrapperNames.len:
    result.prefixAligned = false
  if i != wrapperNames.len:
    result.aligned = false

proc runtimePiValueSlotsForDecl(globals: Globals, defName: string,
    genericNames: seq[NimNode], params: NimNode):
    tuple[slots: seq[bool], aligned: bool, prefixAligned: bool] =
  ## Keep the checked Pi quantities aligned to the source declaration even
  ## when an erased binder has no Nim runtime type and therefore no wrapper
  ## formal. The quantity list is the authority for which declared binders
  ## may be omitted before looking up a host representation.
  var names = genericNames.mapIt($it)
  if params.len > 1:
    for i in 1 ..< params.len:
      let p = params[i]
      if p.kind != nnkIdentDefs:
        result.aligned = false
        result.prefixAligned = false
        return
      for j in 0 ..< p.len - 2:
        let name = if p[j].kind == nnkPragmaExpr: p[j][0] else: p[j]
        names.add($name)
  runtimePiValueSlots(globals, defName, names)

proc alignedPlanSlots(checkedGlobals: Globals, defName: string,
    genericNames: seq[NimNode], params: NimNode,
    analyzedReprTypes: seq[ReprType]): seq[bool] =
  ## The Pi value slots when the direct representation plan aligns with
  ## the source telescope, so a wrapper may spell its runtime positions
  ## from the plan nodes (`nimSurfaceType`, #805 roadmap (4)); empty
  ## when there is no plan or it does not align, and the wrapper keeps
  ## the surface walk for every position. Generic binders and q0
  ## binders have no plan position: the plan covers exactly the
  ## runtime source arguments, in order, plus the result last.
  if analyzedReprTypes.len == 0: return @[]
  var sourceArgCount = 0
  if params.len > 1:
    for i in 1 ..< params.len:
      if params[i].kind == nnkIdentDefs:
        sourceArgCount += params[i].len - 2
  let piValueSlots = runtimePiValueSlotsForDecl(checkedGlobals, defName,
    genericNames, params)
  if not piValueSlots.aligned or
      piValueSlots.slots.len != genericNames.len + sourceArgCount:
    return @[]
  var runtimeArgSlots = 0
  for slot in genericNames.len ..< piValueSlots.slots.len:
    if piValueSlots.slots[slot]: inc runtimeArgSlots
  if runtimeArgSlots != analyzedReprTypes.len - 1: return @[]
  piValueSlots.slots

proc planSurfaceSpelling(plan: ReprType, surfaceType, walkType: NimNode):
    NimNode =
  ## One aligned runtimeValue/dynamic wrapper position's surface spelling.
  ## The plan is authoritative for admission and spelling; an unsupported
  ## plan node must not fall back to a carrier admitted by the legacy walk.
  ## A Nim-written proc type remains a bounded exception because its
  ## pragmas and parameter grouping are source facts the plan does not record.
  if containsProcType(surfaceType): return walkType
  nimSurfaceType(plan, allowArray = false)

proc q0RecordedSpelling(analyzedQ0Types: seq[Q0SlotPlan], slot: int,
                        allowArray: bool,
                        staticArrayNames: seq[string] = @[]): NimNode =
  ## The q0 witness formal's spelling from the recorded slot
  ## classification (#805 Gate 1 row 3), or nil when the recorded
  ## classification says the erased binder has no formal (a proof or
  ## other domain outside the representation fragment) or the plan
  ## node cannot spell a carrier. A symbolic array whose length
  ## binder the wrapper does not declare static spells as the seq
  ## witness the surface walk produced; `array[n, T]` only when the
  ## wrapper declares that static generic.
  if slot < 0 or slot >= analyzedQ0Types.len or
      not analyzedQ0Types[slot].present:
    return nil
  result = nimSurfaceType(analyzedQ0Types[slot].rt,
    allowArray = allowArray, staticArrayNames = staticArrayNames)
  if result.isNil and allowArray:
    result = nimSurfaceType(analyzedQ0Types[slot].rt,
      allowArray = false, staticArrayNames = staticArrayNames)

proc boolToIntRepr(value: NimNode): NimNode =
  newTree(nnkIfExpr,
    newTree(nnkElifBranch, value, newStmtList(newLit(1))),
    newTree(nnkElse, newStmtList(newLit(0))))

proc intReprToBool(value: NimNode): NimNode =
  newTree(nnkInfix, ident"!=", value, newLit(0))

type
  BoundaryAdapterKind = enum
    bakIdentity, bakBoolInt, bakSigma, bakList, bakOption, bakVector,
    bakArray, bakFunc

  BoundaryAdapterPlan = ref object
    ## A boundary decision without emitted temporary AST. The wrapper uses
    ## this same recursive plan both to accept a repr path and emit its
    ## conversion, so nested adapters are analyzed only once.
    kind: BoundaryAdapterKind
    toRepr: bool
    invocationAdapter: bool
      # Shared plan decision (#805): this position contains a callback
      # the direct entry wraps in an invocation adapter. An identity
      # typed plan here delegates that wrapping; it is not a second
      # decision that no obligation exists.
    first, second: BoundaryAdapterPlan
    sigmaBinderSym: NimNode
      # bakSigma dependent tail (#805): placeholder the second
      # component's plan records length indices against, so plan
      # construction can prove the index denotes against the first
      # component. It is not emitted: the direct entry discharges the
      # length obligation (see bakVector below).
    outputElementType: NimNode
    outputLength: NimNode
      # bakArray (#805): the output array's length expression, derived
      # from the plan node in both directions -- the recorded literal,
      # or the recorded source binder name for a symbolic length (the
      # repr descriptor's internal name is not in wrapper scope). The
      # length is static, so the elementwise rebuild creates no
      # length obligation and no seq coercion.
    lengthDenotation: NatIndexPlan
      # bakVector (#805): the length obligation this position carries,
      # recorded so plan construction proves the index denotes at the
      # typed boundary. The check itself is not emitted here -- the
      # direct entry is the one validation authority (see
      # emitBoundaryAdapter).
    # bakFunc: flattened callback signature on both sides of the boundary.
    # Argument plans convert in the opposite direction to the callable
    # itself; the result plan converts in the same direction.
    argPlans: seq[BoundaryAdapterPlan]
    argBinderSyms: seq[NimNode]
      # bakFunc (#805): placeholder per flattened binder, bound as the
      # emitted closure's parameter. Later argument/result plans record
      # Vec-length obligations against earlier binders through these
      # (the dependent `Pi(k: Nat, Pi(xs: Vec[A, k], Vec[B, k]))`
      # telescope), shadowing any outer override of the same name, so
      # the obligation denotes the callback's own argument -- the same
      # value the direct entry's invocation adapter validates against.
    resultPlan: BoundaryAdapterPlan
    surfaceArgTypes: seq[NimNode]
    surfaceResultType: NimNode
    reprArgTypes: seq[ReprType]
    reprResultType: ReprType

proc adapterPlanConvertsBoolData(plan: BoundaryAdapterPlan): bool =
  ## The plan converted a Bool leaf `bool -> 0/1` in a data position
  ## (#805), so the value reaching the direct entry is canonical by
  ## construction and the wrapper may call the private body entry, which
  ## omits the redundant canonicality check. Callback-internal
  ## conversions do not count: they run per invocation, in the other
  ## direction or not at all, and the invocation adapter validates
  ## those leaves.
  if plan.isNil: return false
  case plan.kind
  of bakBoolInt:
    plan.toRepr
  of bakSigma:
    adapterPlanConvertsBoolData(plan.first) or
      adapterPlanConvertsBoolData(plan.second)
  of bakList, bakOption, bakVector, bakArray:
    adapterPlanConvertsBoolData(plan.first)
  else:
    false

proc adapterPlanScalarBoolCallback(plan: BoundaryAdapterPlan): bool =
  ## The plan is a callback conversion whose every leaf converts
  ## scalar-wise (Bool-as-int or identity): the shape the
  ## surface-callback entry inlines at invoke sites (#581
  ## Gate 4), so the wrapper passes the host callback through
  ## unwrapped instead of allocating its conversion closure.
  if plan.isNil or plan.kind != bakFunc:
    return false
  for argPlan in plan.argPlans:
    if argPlan.isNil or
        argPlan.kind notin {bakIdentity, bakBoolInt}:
      return false
  not plan.resultPlan.isNil and
    plan.resultPlan.kind in {bakIdentity, bakBoolInt}

proc adapterPlanContainsFunc(plan: BoundaryAdapterPlan): bool =
  if plan.isNil:
    return false
  case plan.kind
  of bakFunc:
    true
  of bakSigma:
    adapterPlanContainsFunc(plan.first) or
      adapterPlanContainsFunc(plan.second)
  of bakList, bakOption, bakVector, bakArray:
    adapterPlanContainsFunc(plan.first)
  else:
    false

proc adapterPlanRebuilds(plan: BoundaryAdapterPlan): bool =
  ## The one identity decision for data positions (#805): a container
  ## plan rebuilds its value only when some contained plan converts.
  ## Identity-layout subtrees pass through unchanged -- the direct
  ## entry validates them -- so a container whose children are all
  ## identity collapses to bakIdentity instead of rebuilding
  ## elementwise into an identical carrier.
  not plan.isNil and plan.kind != bakIdentity

proc substIndexTemplateIdents(node: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  ## Substitute binder-name/marker placeholder idents inside a
  ## recorded condition or canonical Bool leaf template (#805
  ## Gate 1) with the placeholder the adapter descent registered.
  if node.isNil: return nil
  if node.kind == nnkIdent:
    for i in countdown(overrides.high, 0):
      if $node == overrides[i].name:
        return copyNimTree(overrides[i].value)
    return copyNimTree(node)
  result = copyNimNode(node)
  for child in node:
    result.add(substIndexTemplateIdents(child, overrides))

proc resolveIndexPlanTemplate(plan: NatIndexPlan,
    overrides: seq[tuple[name: string, value: NimNode]]): NatIndexPlan =
  ## Resolve a recorded index-plan template's leaves against the
  ## adapter's binder overrides (#805 Gate 1): Sigma/Pi marker
  ## placeholders and shadowed binder names become the placeholder
  ## the descent registered; an unshadowed binder leaf denotes the
  ## wrapper's own formal under its recorded name. A conditional
  ## resolves its recorded condition template the same way; a
  ## defined-function call resolves its recorded callee definition
  ## to the helper's compiled representation proc, converting Bool
  ## arguments by their recorded kinds -- the resolution the typed
  ## surface classifier used to perform from the Vec syntax.
  if plan.isNil: return nil
  case plan.kind
  of nipLeaf:
    return leafNatIndexPlan(
      substIndexTemplateIdents(plan.hostExpr, overrides))
  of nipLiteral:
    return litNatIndexPlan(plan.literal)
  of nipSucc:
    let operand = resolveIndexPlanTemplate(plan.operand, overrides)
    if operand.isNil: return nil
    return NatIndexPlan(kind: nipSucc, operand: operand)
  of nipAdd, nipMul, nipMin:
    let left = resolveIndexPlanTemplate(plan.left, overrides)
    let right = resolveIndexPlanTemplate(plan.right, overrides)
    if left.isNil or right.isNil: return nil
    if plan.kind == nipAdd:
      return NatIndexPlan(kind: nipAdd, left: left, right: right)
    if plan.kind == nipMul:
      return NatIndexPlan(kind: nipMul, left: left, right: right)
    return NatIndexPlan(kind: nipMin, left: left, right: right)
  of nipProject:
    let base = resolveIndexPlanTemplate(plan.base, overrides)
    if base.isNil: return nil
    return NatIndexPlan(kind: nipProject, base: base,
      component: plan.component)
  of nipNatElim:
    let zero = resolveIndexPlanTemplate(plan.elimZero, overrides)
    let scrut = resolveIndexPlanTemplate(plan.elimScrut, overrides)
    # Step placeholder leaves are the fold's own binders, never
    # adapter overrides of the same spelling.
    var stepOverrides: seq[tuple[name: string, value: NimNode]] = @[]
    for entry in overrides:
      if entry.name notin plan.elimPlaceholderNames and
          not isElimPlaceholderName(entry.name):
        stepOverrides.add(entry)
    let step = resolveIndexPlanTemplate(plan.elimStep, stepOverrides)
    if zero.isNil or step.isNil or scrut.isNil: return nil
    return NatIndexPlan(kind: nipNatElim, elimZero: zero,
      elimStep: step, elimScrut: scrut,
      elimPlaceholderNames: plan.elimPlaceholderNames)
  of nipOptionElim, nipSeqElim:
    let zero = resolveIndexPlanTemplate(plan.elimZero, overrides)
    let scrut = resolveIndexPlanTemplate(plan.elimScrut, overrides)
    var stepOverrides: seq[tuple[name: string, value: NimNode]] = @[]
    for entry in overrides:
      if entry.name notin plan.elimPlaceholderNames and
          not isElimPlaceholderName(entry.name):
        stepOverrides.add(entry)
    let step = resolveIndexPlanTemplate(plan.elimStep, stepOverrides)
    if zero.isNil or step.isNil or scrut.isNil: return nil
    return elimIndexPlan(
      if plan.kind == nipOptionElim: "optionElim" else: "listElim",
      zero, step, scrut, plan.elimElemIsBool,
      plan.elimPlaceholderNames)
  of nipIf:
    let thenPlan = resolveIndexPlanTemplate(plan.thenPlan, overrides)
    let elsePlan = resolveIndexPlanTemplate(plan.elsePlan, overrides)
    if thenPlan.isNil or elsePlan.isNil: return nil
    return NatIndexPlan(kind: nipIf,
      condition: substIndexTemplateIdents(plan.condition, overrides),
      thenPlan: thenPlan, elsePlan: elsePlan)
  of nipCall:
    if not plan.calleeIsDefName:
      # A non-definition callee is a runtime function binder. Resolve
      # its placeholder through the same shadowing map as ordinary
      # index leaves; retaining the source spelling here could call an
      # outer binder when a nested Pi/Sigma field shadows its name.
      let callee = substIndexTemplateIdents(ident(plan.callee), overrides)
      if callee.kind notin {nnkIdent, nnkSym}: return nil
      var resolved = NatIndexPlan(kind: nipCall, callee: $callee,
        calleeIsDefName: false)
      for arg in plan.args:
        let resolvedArg = resolveIndexPlanTemplate(arg, overrides)
        if resolvedArg.isNil: return nil
        resolved.args.add(resolvedArg)
      return resolved
    # A nearer binder of the callee's name shadows the definition
    # in the surface spelling, exactly as the surface classifier
    # treated it; an unregistered helper stays fail-closed.
    for i in countdown(overrides.high, 0):
      if plan.callee == overrides[i].name: return nil
    if plan.callee notin indexHelperReprProcs: return nil
    var resolved = NatIndexPlan(kind: nipCall,
      callee: indexHelperReprProcs[plan.callee])
    for i, arg in plan.args:
      let resolvedArg = resolveIndexPlanTemplate(arg, overrides)
      if resolvedArg.isNil: return nil
      if plan.callee in indexHelperKinds and
          i < indexHelperKinds[plan.callee].argIsBool.len and
          indexHelperKinds[plan.callee].argIsBool[i]:
        # Bool argument: a plain binder/projection template denotes
        # the wrapper's Bool formal, canonicalized through `ord`;
        # a canonical leaf or Bool-result call already carries the
        # carrier. Convert to the callee's Bool representation.
        var lowered = lowerNatIndexPlan(resolvedArg)
        if resolvedArg.kind == nipProject or
            (resolvedArg.kind == nipLeaf and
             resolvedArg.hostExpr.kind in {nnkIdent, nnkSym}):
          lowered = newCall(ident"ord", lowered)
        resolved.args.add(leafNatIndexPlan(definedIndexCallArgCode(
          indexHelperNativeBool, true, lowered)))
      else:
        resolved.args.add(resolvedArg)
    if plan.resultIsBool:
      return leafNatIndexPlan(definedIndexCallResultCode(
        indexHelperNativeBool, true, lowerNatIndexPlan(resolved)))
    return resolved
  else:
    return nil

proc boundaryAdapterPlan(eponymType, surfaceType: NimNode,
    reprType: ReprType, toRepr: bool,
    overrides: seq[tuple[name: string, value: NimNode]] = @[]): BoundaryAdapterPlan =
  ## Derive the typed wrapper's adapter decision from the plan node
  ## (#805): kind, nominal identity, and children are the plan's, so
  ## identity collapse, Bool-as-int conversion, container rebuild,
  ## and callback wrapping are read off the descriptor instead of
  ## re-decided by walking the checked type's surface AST and the
  ## generated Nim spelling in parallel. The surface spelling is
  ## consulted only for genuinely surface facts: carrier-shape
  ## validation where the walk spelled the position (a Nim proc
  ## type's grouping/pragmas; a symbolic-length array's surface
  ## length must agree with the plan's recorded binder name), and
  ## the output element spelling the rebuild must produce. The Vec
  ## length denotation is the plan's
  ## recorded `indexPlan`, classified from the checked index term
  ## against the recorded binder environment at signature-plan
  ## construction and resolved here against the descent's overrides
  ## (Sigma/Pi marker placeholders, recorded binder names); the
  ## check itself is the direct entry's (#879). Conditional and
  ## defined-function indices record their condition template and
  ## callee definition in the plan; only an index outside the
  ## template language or an unannotated internal plan falls back
  ## to classifying the surface Vec syntax, the bounded path the
  ## migration table enumerates.
  ##
  ## A position whose surface shape the plan recursion cannot thread
  ## (a named-field Sigma tuple, a record-shaped Sigma, a telescope
  ## whose surface arity disagrees with the plan) keeps the previous
  ## admission exactly: identity when the surface carrier already
  ## matches the direct carrier, rejected otherwise.
  if eponymType.isNil or surfaceType.isNil: return nil
  if eponymType.kind == nnkPar and eponymType.len == 1:
    return boundaryAdapterPlan(eponymType[0], surfaceType, reprType,
      toRepr, overrides)
  result = BoundaryAdapterPlan(kind: bakIdentity, toRepr: toRepr,
    invocationAdapter: reprPlanNeedsInvocationAdapter(reprType))
  proc identityOrNil(plan: BoundaryAdapterPlan, surface: NimNode,
      repr: ReprType): BoundaryAdapterPlan =
    if nimTypeMatchesRepr(surface, repr): plan else: nil

  case reprType.kind
  of repUnit, repBool, repOpaque, repIndexedNat:
    # Leaf carriers the plan spells identically on both sides; the
    # surface spelling must already be that carrier (a declared
    # non-int scalar carrier, `runtimeType(Int, float)`, fails here
    # exactly as the surface walk's mismatch did).
    return identityOrNil(result, surfaceType, reprType)
  of repInt:
    # The one scalar whose carriers differ: Bool under the plain-int
    # mapping surfaces as `bool`, direct as canonical `int`. The
    # plan's nominal identity decides; a surface already spelled
    # `int` crosses identically.
    if surfaceType.kind in {nnkIdent, nnkSym} and $surfaceType == "int":
      return result
    if reprType.identityName == "Bool" and
        surfaceType.kind in {nnkIdent, nnkSym} and $surfaceType == "bool":
      result.kind = bakBoolInt
      return result
    return nil
  of repSigma:
    if reprType.sigmaFields.len != 2 or
        surfaceType.kind notin {nnkTupleConstr, nnkTupleTy} or
        surfaceType.len != 2 or
        surfaceType[0].kind == nnkIdentDefs or
        surfaceType[1].kind == nnkIdentDefs:
      return identityOrNil(result, surfaceType, reprType)
    let sigma = runtimeSigmaComponents(eponymType, allowDependent = true)
    if sigma.first.isNil:
      return identityOrNil(result, surfaceType, reprType)
    let first = boundaryAdapterPlan(sigma.first, surfaceType[0],
      reprType.sigmaFields[0], toRepr, overrides)
    # Dependent tail: length indices in the second component mention the
    # Sigma binder; bind it to a placeholder the emitter lets to the
    # first component's host value.
    var secondOverrides = overrides
    # The dependent binder name and marker are the plan's recorded
    # facts (#805 Gate 1), not the surface Sigma's: register the
    # placeholder under both so recorded index templates resolve.
    result.sigmaBinderSym = genSym(nskLet, "boundarySigmaIndex")
    if reprType.sigmaBinderName.len > 0:
      secondOverrides.add((reprType.sigmaBinderName,
        result.sigmaBinderSym))
    if reprType.sigmaMarker != 0:
      secondOverrides.add((sigmaMarkerPlanName(reprType.sigmaMarker),
        result.sigmaBinderSym))
    let second = boundaryAdapterPlan(sigma.second, surfaceType[1],
      reprType.sigmaFields[1], toRepr, secondOverrides)
    if first.isNil or second.isNil: return nil
    if not adapterPlanRebuilds(first) and not adapterPlanRebuilds(second):
      return result
    result.kind = bakSigma
    result.first = first
    result.second = second
    return result
  of repOption:
    if reprType.elem.isNil or surfaceType.kind != nnkBracketExpr or
        surfaceType.len != 2 or
        surfaceType[0].kind notin {nnkIdent, nnkSym} or
        $surfaceType[0] != "Option":
      return identityOrNil(result, surfaceType, reprType)
    let elementType = runtimeOptionElementType(eponymType,
      reprType.identityName)
    if elementType.isNil:
      return identityOrNil(result, surfaceType, reprType)
    let child = boundaryAdapterPlan(elementType, surfaceType[1],
      reprType.elem[], toRepr, overrides)
    if child.isNil: return nil
    if not adapterPlanRebuilds(child): return result
    result.kind = bakOption
    result.first = child
    result.outputElementType = if toRepr:
      nimReprType(reprType.elem[])
    else:
      copyNimTree(surfaceType[1])
    return result
  of repFunc:
    # Callback adaptation: the surface closure and the repr closure
    # differ only where a nested component conversion (e.g.
    # Bool-as-int) applies. Wrap the callable so arguments convert
    # against the callable's own direction and the result converts
    # with it, recursively. The dependent Vec callback
    # (`Pi(k: Nat, Pi(xs: Vec[A, k], Vec[B, k]))`,
    # `checkedDependentVecCallback`) is claimed by this same plan
    # (#805): its Vec positions are ordinary bakVector nodes whose
    # recorded length obligation denotes the callback's own binder
    # placeholder, and length validation itself stays with the
    # direct entry's invocation adapter -- the one authority --
    # exactly as for a Vec callback over an outer length binder.
    # Binder names are the plan's recorded `funcBinderName`s; the
    # surface proc type contributes only its argument/result
    # spellings for emission and its arity as carrier validation.
    var reprDoms: seq[ReprType] = @[]
    var binderNames: seq[string] = @[]
    var binderMarkers: seq[int] = @[]
    var reprCod = reprType
    while reprCod.kind == repFunc:
      if reprCod.funcDom.isNil or reprCod.funcCod.isNil:
        return nil
      reprDoms.add(reprCod.funcDom[])
      binderNames.add(reprCod.funcBinderName)
      binderMarkers.add(reprCod.sigmaMarker)
      reprCod = reprCod.funcCod[]
    let eponymPi = runtimeEponymPiParts(eponymType)
    let surfaceProc = runtimeProcParts(surfaceType)
    if eponymPi.resultType.isNil or surfaceProc.resultType.isNil or
        eponymPi.argTypes.len != reprDoms.len or
        surfaceProc.argTypes.len != reprDoms.len:
      return identityOrNil(result, surfaceType, reprType)
    var argPlans: seq[BoundaryAdapterPlan] = @[]
    var argBinderSyms: seq[NimNode] = @[]
    var binderOverrides = overrides
    for i, dom in reprDoms:
      let argPlan = boundaryAdapterPlan(eponymPi.argTypes[i],
        surfaceProc.argTypes[i], dom, toRepr = not toRepr, binderOverrides)
      if argPlan.isNil:
        return nil
      argPlans.add(argPlan)
      let binderSym = genSym(nskParam, "boundaryCallbackArg" & $i)
      argBinderSyms.add(binderSym)
      if binderNames[i] notin ["", "_"]:
        binderOverrides.add((binderNames[i], binderSym))
      if binderMarkers[i] != 0:
        binderOverrides.add((sigmaMarkerPlanName(binderMarkers[i]),
          binderSym))
    let resultPlan = boundaryAdapterPlan(eponymPi.resultType,
      surfaceProc.resultType, reprCod, toRepr, binderOverrides)
    if resultPlan.isNil:
      return nil
    if resultPlan.kind == bakIdentity and
        argPlans.allIt(it.kind == bakIdentity):
      # No component conversion: the callable crosses as-is instead
      # of behind a needless identity closure. A validation
      # obligation the shared plan predicate records
      # (`invocationAdapter`) is delegated to the direct entry,
      # whose invocation adapter wraps the callable on entry (or
      # the returned callable on exit) -- the same delegation an
      # identity-layout data position already made.
      return result
    result.kind = bakFunc
    result.argPlans = argPlans
    result.argBinderSyms = argBinderSyms
    result.resultPlan = resultPlan
    result.surfaceArgTypes = surfaceProc.argTypes
    result.surfaceResultType = surfaceProc.resultType
    result.reprArgTypes = reprDoms
    result.reprResultType = reprCod
    return result
  of repArray:
    # Literal/static-length Vec (#805): elementwise rebuild into an
    # array of the same static length -- no seq coercion, and no
    # length obligation for the direct entry to discharge. The
    # length spelling is the plan's recorded fact: the literal, or
    # for a symbolic length the source binder name the wrapper
    # declares as its static generic (`arrayLenSurfaceName`, Gate 1);
    # the direct proc's internal name (`arrayLenName`) is not in
    # scope here. The surface length is carrier validation only: it
    # must agree with the recorded length, exactly as the literal
    # check below. An unannotated internal plan (no recorded surface
    # name) keeps the surface length expression, the bounded
    # fallback the migration table enumerates.
    if reprType.elem.isNil or surfaceType.kind != nnkBracketExpr or
        surfaceType.len != 3 or
        surfaceType[0].kind notin {nnkIdent, nnkSym} or
        $surfaceType[0] != "array":
      return identityOrNil(result, surfaceType, reprType)
    if reprType.arrayLen >= 0 and
        surfaceType[1].kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit,
          nnkInt32Lit, nnkInt64Lit, nnkUIntLit..nnkUInt64Lit} and
        surfaceType[1].intVal != reprType.arrayLen:
      return nil
    if reprType.arrayLen < 0 and reprType.arrayLenSurfaceName.len > 0 and
        not (surfaceType[1].kind in {nnkIdent, nnkSym} and
          $surfaceType[1] == reprType.arrayLenSurfaceName):
      return nil
    let vector = runtimeVectorComponents(eponymType, reprType.identityName)
    if vector.elementType.isNil:
      return identityOrNil(result, surfaceType, reprType)
    let child = boundaryAdapterPlan(vector.elementType, surfaceType[2],
      reprType.elem[], toRepr, overrides)
    if child.isNil: return nil
    if not adapterPlanRebuilds(child): return result
    result.kind = bakArray
    result.first = child
    result.outputLength = if reprType.arrayLen >= 0:
        newLit(reprType.arrayLen)
      elif reprType.arrayLenSurfaceName.len > 0:
        ident(reprType.arrayLenSurfaceName)
      else:
        copyNimTree(surfaceType[1])
    result.outputElementType = if toRepr:
      nimReprType(reprType.elem[])
    else:
      copyNimTree(surfaceType[2])
    return result
  of repSeq:
    if reprType.elem.isNil or surfaceType.kind != nnkBracketExpr or
        surfaceType.len != 2 or
        surfaceType[0].kind notin {nnkIdent, nnkSym} or
        $surfaceType[0] != "seq":
      return identityOrNil(result, surfaceType, reprType)
    if not reprType.isVector:
      let elementType = runtimeListElementType(eponymType,
        reprType.identityName)
      if elementType.isNil:
        return identityOrNil(result, surfaceType, reprType)
      let child = boundaryAdapterPlan(elementType, surfaceType[1],
        reprType.elem[], toRepr, overrides)
      if child.isNil: return nil
      if not adapterPlanRebuilds(child): return result
      result.kind = bakList
      result.first = child
      result.outputElementType = if toRepr:
        nimReprType(reprType.elem[])
      else:
        copyNimTree(surfaceType[1])
      return result
    let vector = runtimeVectorComponents(eponymType, reprType.identityName)
    if vector.elementType.isNil:
      return identityOrNil(result, surfaceType, reprType)
    let child = boundaryAdapterPlan(vector.elementType, surfaceType[1],
      reprType.elem[], toRepr, overrides)
    if child.isNil: return nil
    if not adapterPlanRebuilds(child): return result
    # Record the length denotation as the shared index plan rather
    # than a prematurely lowered Nim AST. Plan construction proves
    # the index denotes at the typed boundary; the check itself is
    # the direct entry's (#879). An identity-layout Vec needs no
    # proof here: it crosses unchanged and the direct entry checks
    # the length, exactly as before.
    let expectedLength = if not reprType.indexPlan.isNil:
        resolveIndexPlanTemplate(reprType.indexPlan, overrides)
      else:
        runtimeNatIndexPlan(vector.length, overrides)
    if expectedLength.isNil: return nil
    result.kind = bakVector
    result.first = child
    result.lengthDenotation = expectedLength
    result.outputElementType = if toRepr:
      nimReprType(reprType.elem[])
    else:
      copyNimTree(surfaceType[1])
    return result

proc emitBoundaryAdapter(value: NimNode,
    plan: BoundaryAdapterPlan): NimNode =
  if value.isNil or plan.isNil: return nil
  case plan.kind
  of bakIdentity:
    return copyNimTree(value)
  of bakBoolInt:
    return if plan.toRepr: boolToIntRepr(value) else: intReprToBool(value)
  of bakSigma:
    # Bind the input once (#805): copying the value node into each
    # component re-evaluates it, and when the value is itself an
    # adapter block its genSym temporaries are duplicated into
    # scopes that cannot see their definitions.
    let input = genSym(nskLet, "boundarySigmaInput")
    let firstValue = newTree(nnkBracketExpr, copyNimTree(input), newLit(0))
    let secondValue = newTree(nnkBracketExpr, copyNimTree(input), newLit(1))
    let first = emitBoundaryAdapter(firstValue, plan.first)
    let second = emitBoundaryAdapter(secondValue, plan.second)
    if first.isNil or second.isNil: return nil
    result = newNimNode(nnkTupleConstr)
    result.add(first)
    result.add(second)
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newLetStmt(input, copyNimTree(value)), result))
  of bakList, bakVector:
    # Vec length validation has one authority (#805): the direct
    # entry. Every bakVector position reaches it -- data arguments
    # and results through appendBoundaryChecks' shape phase,
    # callback arguments
    # and results through the invocation adapter
    # (adaptVecCallbackValue), which also recurses through Sigma and
    # containers -- and this conversion cannot create a new length
    # obligation: it rebuilds elementwise into a seq of the input's
    # length, so the typed carrier differs only elementwise (e.g.
    # seq[bool] vs seq[int]) and the length the direct entry checks
    # is the length that crossed. Re-checking here paid a second
    # length comparison (and index evaluation) per Vec per call for
    # the same obligation; an identity-layout Vec already paid only
    # the direct check. Wrong lengths still reject at the typed
    # wrapper, raised by the direct entry with the same message.
    let element = genSym(nskForVar,
      if plan.kind == bakList: "boundaryListElement" else: "boundaryElement")
    let convertedElement = emitBoundaryAdapter(element, plan.first)
    if convertedElement.isNil: return nil
    let index = genSym(nskForVar,
      if plan.kind == bakList: "boundaryListIndex" else: "boundaryIndex")
    let converted = genSym(nskVar,
      if plan.kind == bakList: "boundaryList" else: "boundarySequence")
    let actualLength = genSym(nskLet,
      if plan.kind == bakList: "boundaryListLength" else: "boundaryActualLength")
    # Bind the input once (#805): the length read and the loop both
    # consume it, and copying the value node re-evaluates it -- a
    # returned callback's result conversion copied the whole direct
    # call (and its adapter temporaries) into both places.
    let input = genSym(nskLet,
      if plan.kind == bakList: "boundaryListInput" else: "boundaryInput")
    var statements = newStmtList()
    statements.add(newLetStmt(input, copyNimTree(value)))
    statements.add(newLetStmt(actualLength,
      newCall(bindSym"len", copyNimTree(input))))
    let newSeqType = newTree(nnkBracketExpr, ident"newSeq",
      copyNimTree(plan.outputElementType))
    let init = newCall(newSeqType, actualLength)
    let target = newTree(nnkBracketExpr, converted, index)
    let loop = newTree(nnkForStmt, index, element, copyNimTree(input),
      newStmtList(newAssignment(target, convertedElement)))
    statements.add(newVarStmt(converted, init))
    statements.add(loop)
    statements.add(converted)
    return newTree(nnkBlockExpr, newEmptyNode(), statements)
  of bakArray:
    # Elementwise rebuild into an array of the same static length
    # (#805): the carrier differs only elementwise (e.g.
    # array[3, bool] vs array[3, int]), so no length check and no
    # seq coercion; scalar validation of the converted elements is
    # the direct entry's, as for bakVector.
    let element = genSym(nskForVar, "boundaryArrayElement")
    let convertedElement = emitBoundaryAdapter(element, plan.first)
    if convertedElement.isNil: return nil
    let index = genSym(nskForVar, "boundaryArrayIndex")
    let converted = genSym(nskVar, "boundaryArray")
    let arrayType = newTree(nnkBracketExpr, ident"array",
      copyNimTree(plan.outputLength),
      copyNimTree(plan.outputElementType))
    let input = genSym(nskLet, "boundaryArrayInput")
    var statements = newStmtList()
    statements.add(newLetStmt(input, copyNimTree(value)))
    statements.add(newTree(nnkVarSection,
      newIdentDefs(converted, arrayType, newEmptyNode())))
    let target = newTree(nnkBracketExpr, converted, index)
    let loop = newTree(nnkForStmt, index, element, copyNimTree(input),
      newStmtList(newAssignment(target, convertedElement)))
    statements.add(loop)
    statements.add(converted)
    return newTree(nnkBlockExpr, newEmptyNode(), statements)
  of bakFunc:
    # Bind the callable once, then wrap it in a closure over the output
    # signature: convert each argument back across the boundary, call,
    # and convert the result forward.
    let callable = genSym(nskLet, "boundaryCallback")
    var closureParams: seq[NimNode] = @[
      if plan.toRepr: nimReprType(plan.reprResultType)
      else: copyNimTree(plan.surfaceResultType)]
    var call = newCall(callable)
    for i, argPlan in plan.argPlans:
      let argSym = if i < plan.argBinderSyms.len and
          not plan.argBinderSyms[i].isNil:
        plan.argBinderSyms[i]
      else:
        genSym(nskParam, "boundaryCallbackArg" & $i)
      let argType = if plan.toRepr: nimReprType(plan.reprArgTypes[i])
                    else: copyNimTree(plan.surfaceArgTypes[i])
      closureParams.add(newIdentDefs(argSym, argType, newEmptyNode()))
      let convertedArg = emitBoundaryAdapter(argSym, argPlan)
      if convertedArg.isNil: return nil
      call.add(convertedArg)
    let convertedResult = emitBoundaryAdapter(call, plan.resultPlan)
    if convertedResult.isNil: return nil
    let closure = newProc(params = closureParams,
      pragmas = newTree(nnkPragma, ident"closure"),
      body = newStmtList(newTree(nnkReturnStmt, convertedResult)))
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newLetStmt(callable, copyNimTree(value)), closure))
  of bakOption:
    let input = genSym(nskLet, "boundaryOptionInput")
    let item = genSym(nskLet, "boundaryOptionElement")
    let convertedElement = emitBoundaryAdapter(item, plan.first)
    if convertedElement.isNil: return nil
    let converted = newCall(bindSym"some", convertedElement)
    let absent = newCall(bindSym"none",
      copyNimTree(plan.outputElementType))
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newLetStmt(input, copyNimTree(value)),
      newTree(nnkIfExpr,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(input), ident"isSome"),
          newStmtList(newLetStmt(item,
            newDotExpr(copyNimTree(input), ident"get")), converted)),
        newTree(nnkElse, newStmtList(absent)))))

proc runtimeTypeFailureReason(n: NimNode, mappings: seq[HostRuntimeType],
                              records: seq[HostRecord],
                              allowDependentSigma = false): string =
  ## Diagnostic companion to `runtimeNimType`: called only after it
  ## returned nil, to name the sub-shape that has no runtime
  ## representation and why. Mirrors the main branches of
  ## `runtimeNimType`; anything it cannot pinpoint falls back to naming
  ## the whole type, so a missed branch degrades the message, never the
  ## admission decision.
  if n.isNil:
    return "missing type"
  if n.kind == nnkPar and n.len == 1:
    return runtimeTypeFailureReason(n[0], mappings, records,
      allowDependentSigma)
  let procParts = runtimeProcParts(n)
  if not procParts.resultType.isNil:
    if runtimeNimType(procParts.resultType, mappings, records,
        allowDependentSigma).isNil:
      return "callback result type '" & repr(procParts.resultType) & "': " &
        runtimeTypeFailureReason(procParts.resultType, mappings, records,
          allowDependentSigma)
    for i, argType in procParts.argTypes:
      if runtimeNimType(argType, mappings, records,
          allowDependentSigma).isNil:
        return "callback argument " & $i & " of type '" & repr(argType) &
          "': " & runtimeTypeFailureReason(argType, mappings, records,
            allowDependentSigma)
  let eponymPi = runtimeEponymPiParts(n)
  if not eponymPi.resultType.isNil:
    if runtimeNimType(eponymPi.resultType, mappings, records,
        allowDependentSigma).isNil:
      return "function result type '" & repr(eponymPi.resultType) & "': " &
        runtimeTypeFailureReason(eponymPi.resultType, mappings, records,
          allowDependentSigma)
    for i, argType in eponymPi.argTypes:
      if runtimeNimType(argType, mappings, records,
          allowDependentSigma).isNil:
        return "function argument '" & eponymPi.argNames[i] &
          "' of type '" & repr(argType) & "': " &
          runtimeTypeFailureReason(argType, mappings, records,
            allowDependentSigma)
  for mapping in mappings:
    if mapping.isRuntimeVector:
      let vector = runtimeVectorComponents(n, mapping.eponymName)
      if not vector.elementType.isNil:
        if runtimeNatIndexExpr(vector.length).isNil:
          return "Vec length index '" & repr(vector.length) &
            "' has no runtime or static denotation the boundary can check"
        return "Vec element type '" & repr(vector.elementType) & "': " &
          runtimeTypeFailureReason(vector.elementType, mappings, records,
            allowDependentSigma)
    elif mapping.isRuntimeList:
      let listElement = runtimeListElementType(n, mapping.eponymName)
      if not listElement.isNil:
        return "List element type '" & repr(listElement) & "': " &
          runtimeTypeFailureReason(listElement, mappings, records,
            allowDependentSigma)
    elif mapping.isRuntimeOption:
      let elementType = runtimeOptionElementType(n, mapping.eponymName)
      if not elementType.isNil:
        return "Option element type '" & repr(elementType) & "': " &
          runtimeTypeFailureReason(elementType, mappings, records,
            allowDependentSigma)
  let sigma = runtimeSigmaComponentsForCodec(n, mappings, allowDependentSigma)
  if not sigma.first.isNil:
    if runtimeNimType(sigma.first, mappings, records,
        allowDependentSigma).isNil:
      return "Sigma first component type '" & repr(sigma.first) & "': " &
        runtimeTypeFailureReason(sigma.first, mappings, records,
          allowDependentSigma)
    return "Sigma second component type '" & repr(sigma.second) & "': " &
      runtimeTypeFailureReason(sigma.second, mappings, records,
        allowDependentSigma)
  let dependentSigma = runtimeSigmaComponents(n, allowDependent = true)
  if not dependentSigma.first.isNil and dependentSigma.binder.len > 0:
    return "dependent Sigma '" & repr(n) & "' is not admitted at this " &
      "boundary: the bound value '" & dependentSigma.binder & "' is used " &
      "in a position the boundary cannot validate against the first " &
      "component"
  var head = n
  while head.kind in {nnkCall, nnkCommand, nnkBracketExpr} and head.len > 0:
    head = head[0]
  if head.kind == nnkIdent:
    let recordIndex = findHostRecord(records, $head)
    if recordIndex >= 0:
      let record = records[recordIndex]
      if record.isVariant:
        if record.hasDependentField:
          return "record '" & $head & "' is a variant with a dependent " &
            "field, which has no runtime representation"
        if record.constructors.len == 0:
          return "record '" & $head & "' is a variant with no " &
            "constructors the boundary can represent"
        return "variant record '" & $head & "' has no runtimeType mapping"
      if record.fields.len == 0:
        return "record '" & $head & "' declares no fields"
      if record.hasDependentField and not record.trustDependentFields and
          not runtimeRecordDependenciesCodecSupported(record, mappings):
        for i, field in record.fields:
          for earlierIndex in 0 ..< i:
            if mentionsName(field.eponymType,
                record.fields[earlierIndex].name):
              return "record '" & $head & "' field '" & field.name &
                "' of type '" & repr(field.eponymType) & "' depends on " &
                "earlier field '" & record.fields[earlierIndex].name &
                "' in a position the boundary cannot validate; dependent " &
                "record fields need a codec-checked index dependency or " &
                "an explicit trust opt-in"
        return "record '" & $head & "' has a dependent field the " &
          "boundary cannot validate"
      let recordAllowsDependentFields = allowDependentSigma or
        record.trustDependentFields
      for field in record.fields:
        if field.hostType.isNil and
            runtimeNimType(field.eponymType, mappings, records,
                           recordAllowsDependentFields).isNil:
          return "record '" & $head & "' field '" & field.name &
            "' of type '" & repr(field.eponymType) & "': " &
            runtimeTypeFailureReason(field.eponymType, mappings, records,
              recordAllowsDependentFields)
      return "record '" & $head & "' has no runtimeType mapping"
    return "type '" & repr(n) & "' has no runtime representation and no " &
      "runtimeType mapping"
  "type '" & repr(n) & "' has no runtime representation"

proc typedRuntimeWrapper(decl: NimNode, baseDir, src, defName: string,
                         bindings: seq[HostPostulateBinding],
                         mappings: seq[HostRuntimeType],
                         checkedGlobals: Globals,
                         records: seq[HostRecord],
                         allowDependentSigma = false,
                         compiled: Table[string, string],
                         compiledRepr: Table[string, string] =
                           initTable[string, string](),
                         compiledReprTypes: Table[string, seq[ReprType]] =
                           initTable[string, seq[ReprType]](),
                         compiledReprBodySymbol: Table[string, NimNode] =
                           initTable[string, NimNode](),
                         compiledReprSurfaceSymbol:
                           Table[string, NimNode] =
                           initTable[string, NimNode](),
                         compiledReprGenericArgs:
                           Table[string, seq[string]] =
                           initTable[string, seq[string]](),
                         requireCompiled = false,
                         forceValueBackend = false,
                         analyzedReprTypes: seq[ReprType] = @[],
                         analyzedArgPaths: seq[string] = @[],
                         analyzedQ0Types: seq[Q0SlotPlan] = @[],
                         analyzedSinkArgs: seq[bool] = @[],
                         binderCache: BinderClassificationCache = nil):
    tuple[node: NimNode, reason: string] =
  ## Emit concrete Nim wrappers for first-order types, including generic type
  ## variables represented as opaque host boxes. On failure `node` is nil
  ## and `reason` names the rejected type/position/shape, so callers never
  ## report a reasonless "no typed runtime wrapper" (issue #805).
  if decl.kind != nnkProcDef:
    return (nil, "declaration of '" & defName & "' is not a proc definition")
  let generic = classifyBinders(binderCache, decl, mappings, records,
    allowDependentSigma = allowDependentSigma,
    allowGenericTypeBodyUse = defName in compiledRepr)
  if generic.error.len > 0: return (nil, generic.error)
  let codecMappings = generic.codecMappings
  let params = decl[3]
  if params.len == 0 or params[0].kind == nnkEmpty:
    return (nil, "procedure '" & defName &
      "' has no explicit runtime result type")
  var pureLengthNames: seq[string] = @[]
  for i, gname in generic.genericNames:
    let name = $gname
    if i < generic.genericNatArgs.len and generic.genericNatArgs[i] and
        containsStaticVecLength(params, @[name]) and
        (decl.len <= 6 or
          not mentionsNameOutsideIndexArgs(decl[6], name)):
      pureLengthNames.add(name)
  let piValueSlots = runtimePiValueSlotsForDecl(checkedGlobals, defName,
    generic.genericNames, params)
  var sourceArgCount = 0
  if params.len > 1:
    for i in 1 ..< params.len:
      if params[i].kind == nnkIdentDefs:
        sourceArgCount += params[i].len - 2
  let piSlotsAlignedToSource = piValueSlots.aligned and
    piValueSlots.slots.len == generic.genericNames.len + sourceArgCount
  # Type-mapping unification (#805 roadmap (4)): when the direct
  # representation plan aligns with the source telescope, the plan is
  # authoritative for both admission and surface spelling. Keep the
  # surface walk only where there is no aligned checked plan (Value-only
  # wrappers and q0 binders), or where a Nim proc type contributes calling
  # convention/grouping facts that ReprType does not record. In particular,
  # a successful surface walk must not admit a type that the plan cannot
  # spell. Plan spellings include symbolic length names recorded on array
  # plan nodes -- data positions
  # and arrow/Pi callbacks alike (the plan records Pi binder names;
  # anonymous binders spell `runtimeCallbackArg<i>`). The walk also
  # remains the spelling source for positions the plan does not
  # determine (a Nim proc type, whose pragmas/grouping are surface
  # facts), for wrappers with no
  # aligned plan (Value-only). A q0 binder has no runtime plan
  # position, but its witness-formal decision is recorded in the
  # slot classification (`analyzedQ0Types`, #805 Gate 1 row 3):
  # formal spelled from the recorded plan, or no formal when the
  # recorded classification has none. The walk remains only where
  # no classification was recorded (no aligned plan) or the position
  # is written as a Nim proc type.
  let directReprTypes = if analyzedReprTypes.len > 0: analyzedReprTypes
                        else: compiledReprTypes.getOrDefault(defName, @[])
  var runtimeArgSlots = 0
  if piSlotsAlignedToSource:
    for slot in generic.genericNames.len ..< piValueSlots.slots.len:
      if piValueSlots.slots[slot]: inc runtimeArgSlots
  let planAligned = directReprTypes.len > 0 and piSlotsAlignedToSource and
    runtimeArgSlots == directReprTypes.len - 1
  proc missingStaticArrayBinder(rt: ReprType): string =
    case rt.kind
    of repArray:
      if rt.arrayLen < 0 and rt.arrayLenSurfaceName.len > 0 and
          rt.arrayLenSurfaceName notin pureLengthNames:
        return rt.arrayLenSurfaceName
      if not rt.elem.isNil: return missingStaticArrayBinder(rt.elem[])
    of repSigma:
      for field in rt.sigmaFields:
        result = missingStaticArrayBinder(field)
        if result.len > 0: return
    of repSeq, repOption:
      if not rt.elem.isNil: return missingStaticArrayBinder(rt.elem[])
    of repFunc:
      if not rt.funcDom.isNil:
        result = missingStaticArrayBinder(rt.funcDom[])
        if result.len > 0: return
      if not rt.funcCod.isNil: return missingStaticArrayBinder(rt.funcCod[])
    else: discard
  proc planSpellingFailure(rt: ReprType): string =
    let binder = missingStaticArrayBinder(rt)
    if binder.len > 0:
      return "Vec length binder '" & binder &
        "' only appears in Vec length positions, so it compiled as a " &
        "static parameter; declare it with square brackets or use it " &
        "computationally so it stays a runtime value"
    "authoritative runtime plan cannot spell this wrapper position"
  # The plan records the checked binder's source name, but that name is
  # usable in an `array[...]` wrapper signature only when the Nim wrapper
  # declares it as a static generic. Ordinary Nat value binders keep the
  # surface walk's seq spelling.
  let planResultSpelling = planAligned and not containsProcType(params[0])
  var reprResultType: NimNode
  if planResultSpelling:
    reprResultType = nimSurfaceType(directReprTypes[^1],
      allowArray = true, staticArrayNames = pureLengthNames)
  else:
    reprResultType = runtimeNimTypeStaticArrays(params[0], codecMappings,
      records, pureLengthNames)
  var valueResultType: NimNode
  if planResultSpelling:
    valueResultType = nimSurfaceType(directReprTypes[^1],
      allowArray = false, staticArrayNames = pureLengthNames)
  else:
    valueResultType = runtimeNimType(params[0], codecMappings, records,
      allowDependentSigma, allowArray = false)
  if reprResultType.isNil or valueResultType.isNil:
    let reason = "result type '" & repr(params[0]) & "': " &
      (if planResultSpelling:
        planSpellingFailure(directReprTypes[^1])
       else:
        runtimeTypeFailureReason(params[0], codecMappings, records,
          allowDependentSigma))
    let path = if planResultSpelling:
        let nested = nimSurfaceTypeFailurePath(directReprTypes[^1],
          allowArray = true, staticArrayNames = pureLengthNames)
        if nested.len > 0: nested else: directReprTypes[^1].sourcePath
      elif planAligned: directReprTypes[^1].sourcePath
      else: "result"
    return (nil, runtimePathDiagnostic(reason, path))

  var valueFormal = newNimNode(nnkFormalParams)
  valueFormal.add(copyNimTree(valueResultType))
  var reprFormal = newNimNode(nnkFormalParams)
  reprFormal.add(copyNimTree(reprResultType))
  var argSyms: seq[NimNode] = @[]
  var argNames: seq[string] = @[]
  var argEponymTypes: seq[NimNode] = @[]
  var argNimTypes: seq[NimNode] = @[]
  var reprArgNimTypes: seq[NimNode] = @[]
  var argPlanPaths: seq[string] = @[]
  var sourceArgIndex = 0
  var planArgIndex = 0
  for i in 1 ..< params.len:
    let p = params[i]
    if p.kind != nnkIdentDefs:
      return (nil, "unsupported Nim parameter declaration in '" & defName &
        "'")
    for j in 0 ..< p.len - 2:
      let argName = if p[j].kind == nnkPragmaExpr: p[j][0] else: p[j]
      let slot = generic.genericNames.len + sourceArgIndex
      let q0Slot = piSlotsAlignedToSource and slot < piValueSlots.slots.len and
        not piValueSlots.slots[slot]
      inc sourceArgIndex
      # A runtime slot consumes the next plan position; a q0 slot has
      # none, and its witness formal (when the recorded slot
      # classification has one) spells from that record.
      let planArg = if planAligned and not q0Slot:
          directReprTypes[planArgIndex]
        else: ReprType(kind: repFunc)
      if planAligned and not q0Slot: inc planArgIndex
      let planArgSpelling = planAligned and not q0Slot and
        not containsProcType(p[^2])
      let q0Recorded = planAligned and q0Slot and
        not containsProcType(p[^2]) and
        analyzedQ0Types.len == piValueSlots.slots.len
      argPlanPaths.add(if planAligned and not q0Slot:
          planArg.sourcePath else: "arg" & $(sourceArgIndex - 1))
      var reprArgType: NimNode
      var valueArgType: NimNode
      if planArgSpelling:
        reprArgType = nimSurfaceType(planArg, allowArray = true,
          staticArrayNames = pureLengthNames)
        valueArgType = nimSurfaceType(planArg, allowArray = false,
          staticArrayNames = pureLengthNames)
      elif q0Recorded:
        reprArgType = q0RecordedSpelling(analyzedQ0Types, slot,
          allowArray = true, staticArrayNames = pureLengthNames)
        valueArgType = q0RecordedSpelling(analyzedQ0Types, slot,
          allowArray = false, staticArrayNames = pureLengthNames)
      else:
        reprArgType = runtimeNimTypeStaticArrays(p[^2], codecMappings,
          records, pureLengthNames)
        valueArgType = runtimeNimType(p[^2], codecMappings, records,
          allowDependentSigma, allowArray = false)
      let erased = q0Slot and (reprArgType.isNil or valueArgType.isNil)
      if erased:
        # A q0 binder has no Nim value. Use the same unit witness as compiled
        # Value calls, but never inspect its Eponym type for a host mapping.
        argSyms.add(nil)
        argNames.add($argName)
        argEponymTypes.add(p[^2])
        argNimTypes.add(nil)
        reprArgNimTypes.add(nil)
        continue
      if reprArgType.isNil or valueArgType.isNil:
        let reason = "parameter '" & $argName & "' of type '" &
          repr(p[^2]) & "': " &
          (if planArgSpelling:
            planSpellingFailure(planArg)
           else:
            runtimeTypeFailureReason(p[^2], codecMappings, records,
              allowDependentSigma))
        let path = if planArgSpelling:
            let nested = nimSurfaceTypeFailurePath(planArg, allowArray = true,
              staticArrayNames = pureLengthNames)
            if nested.len > 0: nested else: planArg.sourcePath
          elif planAligned and not q0Slot: planArg.sourcePath
          else:
            "arg" & $(sourceArgIndex - 1)
        return (nil, runtimePathDiagnostic(reason, path))
      let argSym = genSym(nskParam, $argName)
      let valueFormalType = if callbackCanDeferGenericInference(params, i,
          generic.typeNames): ident"auto"
        else: valueArgType
      let reprFormalType = if callbackCanDeferGenericInference(params, i,
          generic.typeNames): ident"auto"
        else: reprArgType
      let defaultValue = if p[^1].kind == nnkEmpty: newEmptyNode()
                         else: copyNimTree(p[^1])
      valueFormal.add(newIdentDefs(argSym, valueFormalType,
        copyNimTree(defaultValue)))
      reprFormal.add(newIdentDefs(copyNimTree(argSym), reprFormalType,
        defaultValue))
      argSyms.add(argSym)
      argNames.add($argName)
      argEponymTypes.add(p[^2])
      argNimTypes.add(valueArgType)
      reprArgNimTypes.add(reprArgType)

  let dirLit = newLit(baseDir)
  let srcLit = newLit(src)
  let nameLit = newLit(defName)
  var wrapperBody = newStmtList()
  let globalsSym = genSym(nskLet, "checkedGlobals")
  wrapperBody.add(newLetStmt(globalsSym,
    newCall(bindSym"getGlobalsDir", dirLit, srcLit)))
  var bindingSym: NimNode = nil
  if bindings.len > 0:
    bindingSym = genSym(nskVar, "runtimeBindings")
    wrapperBody.add(newVarStmt(bindingSym,
      newCall(bindSym"initRuntimeBindings")))
    for binding in bindings:
      wrapperBody.add(bindingCall(binding, bindingSym, globalsSym,
                                  codecMappings, records, checkedGlobals))

  var values = newNimNode(nnkBracket)
  for genericArg in genericRuntimeValueArgs(generic, globalsSym,
      codecMappings, records):
    values.add(genericArg)
  var wrapperIndexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
  for genericName in generic.genericNames:
    wrapperIndexOverrides.add(($genericName, ident($genericName)))
  for i, argSym in argSyms:
    if argSym.isNil:
      values.add(newCall(bindSym"unitValue"))
    else:
      values.add(runtimeValueConversionExpr(argEponymTypes[i], argNimTypes[i],
        argSym, true, codecMappings, records, globalsSym,
        allowDependentSigma, wrapperIndexOverrides))
      if values[^1].isNil:
        return (nil, runtimePathDiagnostic(
          "no runtime value conversion for parameter '" & argNames[i] &
          "' of type '" & repr(argEponymTypes[i]) & "'",
          argPlanPaths[i]))
      wrapperIndexOverrides.add((argNames[i], argSym))
  let valuesSeq = newTree(nnkPrefix, ident("@"), values)
  var wrapperValueNames = generic.genericNames.mapIt($it)
  wrapperValueNames.add(argNames)
  let piRuntimeSlots = piValueSlots.slots
  let runtimeValues = newNimNode(nnkBracket)
  let q0Values = newNimNode(nnkBracket)
  let slotAlignmentMatches = piValueSlots.aligned and
    piRuntimeSlots.len == values.len
  let returnedPi = runtimeEponymPiParts(params[0])
  var partialFunctionResult = piValueSlots.prefixAligned and
    piRuntimeSlots.len > values.len and
    returnedPi.argTypes.len == piRuntimeSlots.len - values.len
  if partialFunctionResult:
    for i in values.len ..< piRuntimeSlots.len:
      if not piRuntimeSlots[i]:
        partialFunctionResult = false
        break
  if slotAlignmentMatches:
    for i, value in values:
      if piRuntimeSlots[i]: runtimeValues.add(value)
      else: q0Values.add(value)
  let runtimeValuesSeq = newTree(nnkPrefix, ident("@"), runtimeValues)
  let q0ValuesSeq = newTree(nnkPrefix, ident("@"), q0Values)
  var callArgs = @[dirLit, srcLit, nameLit, valuesSeq]
  if not bindingSym.isNil: callArgs.add(bindingSym)
  let runtimeValue = genSym(nskLet, "runtimeValue")
  var compiledName = compiled.getOrDefault(defName, "")
  let compiledReprName = if forceValueBackend: ""
                         else: compiledRepr.getOrDefault(defName, "")
  if compiledName.len > 0 and not slotAlignmentMatches and
      not partialFunctionResult:
    # The legacy interpreter path re-elaborates omitted implicits. Keep it
    # when the macro-time source telescope cannot be aligned exactly with
    # the checked Pi telescope used by generated code.
    if requireCompiled:
      error("eponymBlock requireCompiled: definition '" & defName &
        "' was checked successfully, but no supported Nim runtime " &
        "representation has wrapper arguments that align with its checked " &
        "type", decl)
    compiledName = ""
  # Issue #330: when the definition has a representation-specialized proc
  # and the wrapper boundary is the identity (every formal and the result
  # are already the host representation — v1: `int`; v3: `int`,
  # `seq[int]`, `Option[int]`; issue #401 adds opaque host types and host
  # tuples for dependent `Sig`), call it directly with the host arguments.
  # No Value is allocated and no codec runs. The declared formals/result
  # are compared structurally against the repr signature threaded through
  # `compileBlockProcs` (`compiledReprTypes`), not just shape-checked, so
  # a wrapper whose surface types disagree with the compiled repr proc
  # keeps the Value path instead of mis-calling it.
  var returnedArgTypes: seq[NimNode] = @[]
  var returnedResultType: NimNode = nil
  # `directReprTypes` (above, where the surface spellings are derived
  # from it): when direct-entry analysis has run, its descriptor is
  # the source of truth for the typed wrapper's ABI checks; the table
  # fallback covers wrappers emitted without an analyzed direct
  # export (for example, a value-only runtime wrapper).
  var useRepr = compiledReprName.len > 0 and
    (slotAlignmentMatches or partialFunctionResult)
  var unsupportedBoundaryPath = ""
  var unsupportedBoundaryPlanPath = ""
  var argAdapterPlans = newSeq[BoundaryAdapterPlan](argNimTypes.len)
  var returnedArgPlans: seq[BoundaryAdapterPlan] = @[]
  var resultAdapterPlan: BoundaryAdapterPlan = nil
  if useRepr:
    # Compare against the runtime slots only: the repr signature erases
    # q0 binders, while the surface formals still declare them.
    let wantTypes = directReprTypes
    if partialFunctionResult:
      for argType in returnedPi.argTypes:
        let nimArgType = runtimeNimType(argType, codecMappings, records,
          allowDependentSigma)
        if nimArgType.isNil:
          useRepr = false
          unsupportedBoundaryPath = "returned function argument " &
            $returnedArgTypes.len
          if returnedArgTypes.len < wantTypes.len - 1:
            unsupportedBoundaryPlanPath =
              wantTypes[returnedArgTypes.len].sourcePath
          break
        returnedArgTypes.add(nimArgType)
      returnedResultType = runtimeNimType(returnedPi.resultType,
        codecMappings, records, allowDependentSigma)
      if returnedResultType.isNil: useRepr = false
    var runtimeTypes: seq[NimNode] = @[]
    for i, at in argNimTypes:
      let slot = generic.genericNames.len + i
      if slot < piRuntimeSlots.len and piRuntimeSlots[slot]:
        runtimeTypes.add(at)
    if wantTypes.len != runtimeTypes.len + returnedArgTypes.len + 1:
      useRepr = false
    else:
      var wantArg = 0
      for i in 0 ..< argNimTypes.len:
        let slot = generic.genericNames.len + i
        if slot >= piRuntimeSlots.len or not piRuntimeSlots[slot]: continue
        let directTypeMatches = nimTypeMatchesRepr(reprArgNimTypes[i],
          wantTypes[wantArg])
        let adapterPlan = if directTypeMatches: nil else:
          boundaryAdapterPlan(argEponymTypes[i], reprArgNimTypes[i],
            wantTypes[wantArg], toRepr = true,
            overrides = wrapperIndexOverrides)
        if not directTypeMatches and adapterPlan.isNil:
          useRepr = false
          if wantArg < analyzedArgPaths.len:
            unsupportedBoundaryPath = "argument '" &
              analyzedArgPaths[wantArg] & "'"
          elif i < argNames.len:
            unsupportedBoundaryPath = "argument '" & argNames[i] & "'"
          unsupportedBoundaryPlanPath = wantTypes[wantArg].sourcePath
          break
        argAdapterPlans[i] = adapterPlan
        inc wantArg
      if useRepr and partialFunctionResult:
        for j, nimArgType in returnedArgTypes:
          let directTypeMatches = nimTypeMatchesRepr(nimArgType,
            wantTypes[wantArg])
          let adapterPlan = if directTypeMatches: nil else:
            boundaryAdapterPlan(returnedPi.argTypes[j], nimArgType,
              wantTypes[wantArg], toRepr = true,
              overrides = wrapperIndexOverrides)
          if not directTypeMatches and adapterPlan.isNil:
            useRepr = false
            unsupportedBoundaryPath = "returned function argument " & $j
            unsupportedBoundaryPlanPath = wantTypes[wantArg].sourcePath
            break
          returnedArgPlans.add(adapterPlan)
          inc wantArg
      let reprResultType = if partialFunctionResult:
        returnedResultType else: reprFormal[0]
      if useRepr:
        let resultEponymType = if partialFunctionResult:
          returnedPi.resultType else: params[0]
        let directTypeMatches = nimTypeMatchesRepr(reprResultType,
          wantTypes[^1])
        resultAdapterPlan = if directTypeMatches: nil else:
          boundaryAdapterPlan(resultEponymType, reprResultType,
            wantTypes[^1], toRepr = false,
            overrides = wrapperIndexOverrides)
        if not directTypeMatches and resultAdapterPlan.isNil:
          useRepr = false
          unsupportedBoundaryPath = "result"
          unsupportedBoundaryPlanPath = wantTypes[^1].sourcePath
  if requireCompiled and not useRepr:
    # Issue #515: a `[n: Nat]`-style static binder used as a runtime value is
    # the classic `[n]`/`(n)` confusion. The wrapper declares the binder
    # `static[int]` (resp. `static[bool]`/`static[mapped]`), but a
    # computationally relevant binder (quantity != 0) survives as a runtime
    # slot in the compiled representation, so the identity boundary can never
    # align the two. Explain the static/runtime distinction instead of the
    # generic representation mismatch.
    if slotAlignmentMatches:
      for i in 0 ..< generic.genericNames.len:
        let isStaticKind = generic.genericNatArgs[i] or
          generic.genericBoolArgs[i] or generic.genericIntArgs[i] or
          not generic.genericMappedTypes[i].isNil
        if not isStaticKind: continue
        if i >= piRuntimeSlots.len or not piRuntimeSlots[i]: continue
        let bname = $generic.genericNames[i]
        let (bracket, nimStatic) =
          if generic.genericNatArgs[i]: ("[" & bname & ": Nat]", "static[int]")
          elif generic.genericIntArgs[i]: ("[" & bname & ": Int]", "static[int]")
          elif generic.genericBoolArgs[i]: ("[" & bname & ": Bool]", "static[bool]")
          else: ("[" & bname & ": <mapped>]", "static[" &
            $generic.genericMappedNimTypes[i] & "]")
        error("eponymBlock: definition '" & defName & "' treats its static " &
          "parameter '" & bname & "' as a runtime value. '" & bracket &
          "' declares a compile-time parameter -- the generated wrapper takes '" &
          bname & "' as Nim '" & nimStatic & "' -- but '" & bname &
          "' is used computationally, so the compiled body needs it as a " &
          "runtime value and the two cannot be reconciled at the boundary. " &
          "Use '(" & bname & ": " &
          (if generic.genericNatArgs[i]: "Nat"
           elif generic.genericIntArgs[i]: "Int"
           elif generic.genericBoolArgs[i]: "Bool"
           else: "<mapped>") &
          ")' for an ordinary runtime parameter, or keep '" & bname &
          "' computationally irrelevant (type-level only) so it erases " &
          "(quantity 0) from the compiled body", decl)
    # Mirror of #515 (issue #564 Step 2): a `(n: Nat)`-style runtime-declared
    # binder that only appears in Vec length positions compiles as a static
    # parameter, so the compiled proc takes an array over it while the
    # wrapper declared a seq. The mismatch shows up positionally: a declared
    # runtime formal whose type disagrees with the compiled formal, where the
    # compiled formal is (or contains) a symbolic array. Name the binder from
    # the plan node's recorded source spelling (`arrayLenSurfaceName`,
    # Gate 1), not by decoding the direct proc's internal `eponymN<i>`
    # parameter name back into a telescope position.
    proc staticBinderName(rt: ReprType): string =
      case rt.kind
      of repArray:
        if rt.arrayLen < 0: return rt.arrayLenSurfaceName
        ""
      of repSigma:
        for f in rt.sigmaFields:
          let name = staticBinderName(f)
          if name.len > 0: return name
        ""
      of repFunc:
        let name = staticBinderName(rt.funcDom[])
        if name.len > 0: return name
        staticBinderName(rt.funcCod[])
      of repSeq, repOption:
        staticBinderName(rt.elem[])
      else: ""
    if slotAlignmentMatches and compiledReprName.len > 0:
      let wantTypes = compiledReprTypes.getOrDefault(defName, @[])
      var wantArg = 0
      var staticName = ""
      for i in 0 ..< argNimTypes.len:
        let slot = generic.genericNames.len + i
        if slot >= piRuntimeSlots.len or not piRuntimeSlots[slot]: continue
        if wantArg >= wantTypes.len - 1: break
        if not nimTypeMatchesRepr(reprArgNimTypes[i], wantTypes[wantArg]):
          staticName = staticBinderName(wantTypes[wantArg])
          break
        inc wantArg
      if staticName.len == 0 and wantTypes.len > 0 and
          not nimTypeMatchesRepr(reprFormal[0], wantTypes[^1]):
        staticName = staticBinderName(wantTypes[^1])
      if staticName.len > 0:
        var bracketHint = ""
        let argIdx = argNames.find(staticName)
        if argIdx >= 0 and argIdx < argEponymTypes.len:
          let tyNode = argEponymTypes[argIdx]
          if tyNode.kind in {nnkIdent, nnkSym}:
            bracketHint = " (e.g. '[" & staticName & ": " & $tyNode & "]')"
        error("eponymBlock: definition '" & defName & "' declares '" &
          staticName & "' as a runtime parameter, but '" & staticName &
          "' only appears in Vec length positions, so it compiled as a " &
          "static parameter -- the compiled proc takes an array over '" &
          staticName & "' while the wrapper declared a seq, and the two " &
          "cannot be reconciled at the boundary. Declare '" &
          staticName & "' as a static parameter with square brackets" &
          bracketHint & ", or use '" & staticName &
          "' computationally so it stays a runtime value", decl)
    error(runtimePathDiagnostic(
      "eponymBlock requireCompiled: definition '" & defName &
      "' was checked successfully, but no supported Nim runtime representation " &
      "matches its compiled representation" &
      (if unsupportedBoundaryPath.len > 0:
        " at " & unsupportedBoundaryPath else: ""),
      unsupportedBoundaryPlanPath), decl)
  if useRepr and analyzedSinkArgs.len > 0:
    # Mirror the direct entry's `sink` formals (#581 Gate 4 nested
    # Vec): when the direct body needs ownership of a seq argument
    # and this wrapper passes it through unadapted, the wrapper
    # formal is `sink` too, so a temporary moves through both
    # entries instead of deep-copying (outer plus one per inner
    # seq) at the wrapper. An lvalue argument still copies exactly
    # once, at wrapper entry, as plain Nim identity does. A
    # read-only direct formal stays borrowed here as well, so
    # fold crossings keep allocating nothing.
    # Plan positions include any generic runtime binders ahead of
    # the source arguments; only mirror when they align exactly.
    var runtimeArgCount = 0
    for i, argSym in argSyms:
      if argSym.isNil: continue
      let slot = generic.genericNames.len + i
      if slot < piRuntimeSlots.len and piRuntimeSlots[slot]:
        inc runtimeArgCount
    var sinkWantArg = 0
    var sinkFormalIdx = 1
    if analyzedSinkArgs.len != runtimeArgCount:
      sinkWantArg = analyzedSinkArgs.len
    for i, argSym in argSyms:
      if argSym.isNil: continue
      let slot = generic.genericNames.len + i
      let isRuntime = slot < piRuntimeSlots.len and piRuntimeSlots[slot]
      if isRuntime:
        if sinkWantArg < analyzedSinkArgs.len and
            analyzedSinkArgs[sinkWantArg] and
            i < argAdapterPlans.len and argAdapterPlans[i].isNil and
            sinkFormalIdx < reprFormal.len:
          let formalDefs = reprFormal[sinkFormalIdx]
          if formalDefs.kind == nnkIdentDefs and formalDefs.len >= 3 and
              formalDefs[^1].kind == nnkEmpty and
              formalDefs[^2].kind == nnkBracketExpr and
              formalDefs[^2].len > 0 and
              $formalDefs[^2][0] == "seq":
            formalDefs[^2] = newTree(nnkCommand, ident"sink",
              formalDefs[^2])
        inc sinkWantArg
      inc sinkFormalIdx
  if useRepr:
    if piRuntimeSlots.len != generic.genericNames.len + argSyms.len:
      if not partialFunctionResult: useRepr = false
    # Checked-entry/body split (#805): the private body entry
    # discharges every boundary check for checked-body callers. This
    # wrapper may select it only when the wrapper itself discharged
    # every obligation in the signature
    # (`reprSigWrapperCanSelectBodyEntry`): its adapter plan
    # converted a Bool data leaf `bool -> 0/1`, or its
    # indexed-family guard walk validated every indexed position
    # (argument and result) -- the same descriptor walk the direct
    # entry runs, so selecting the checked entry would pay it
    # twice per boundary crossing. Any other shape keeps the
    # checked entry, the one authority for the remaining
    # obligations. The body entry is referenced by its genSym
    # symbol, threaded through the cross-block registry when reused.
    let bodyEntrySymbol = compiledReprBodySymbol.getOrDefault(defName)
    let convertsBool = argAdapterPlans.anyIt(
        adapterPlanConvertsBoolData(it)) or
      returnedArgPlans.anyIt(adapterPlanConvertsBoolData(it))
    var indexedGuardDischarged = false
    if not partialFunctionResult and planAligned and
        directReprTypes.anyIt(reprPositionHasIndexedLeaf(it)):
      # Verify the guard was actually emitted for each indexed
      # position: the plan predicate alone does not prove the
      # surface guard threaded (a defined-function index helper
      # absent from the registry leaves it nil, and then the
      # direct entry remains the authority).
      indexedGuardDischarged = true
      var guardArgIndex = 0
      for i, argSym in argSyms:
        let slot = generic.genericNames.len + i
        if slot >= piRuntimeSlots.len or not piRuntimeSlots[slot]:
          continue
        if guardArgIndex < directReprTypes.len - 1 and
            reprPositionHasIndexedLeaf(directReprTypes[guardArgIndex]):
          if argSym.isNil or runtimeIndexedFamilyGuardExpr(
              argEponymTypes[i], argSym, codecMappings, records,
              wrapperIndexOverrides).isNil:
            indexedGuardDischarged = false
        inc guardArgIndex
      if indexedGuardDischarged and directReprTypes.len > 0 and
          reprPositionHasIndexedLeaf(directReprTypes[^1]):
        if runtimeIndexedFamilyGuardExpr(params[0],
            genSym(nskLet, "indexedGuardResultProbe"), codecMappings,
            records, wrapperIndexOverrides).isNil:
          indexedGuardDischarged = false
    let useBodySymbol = not bodyEntrySymbol.isNil and
      (convertsBool or indexedGuardDischarged) and
      reprSigWrapperCanSelectBodyEntry(directReprTypes)
    # Surface-callback entry (#581 Gate 4): a scalar Bool-as-int
    # callback argument otherwise crosses behind a conversion
    # closure the wrapper allocates per call. When codegen
    # emitted the surface entry (the callback only ever invoked,
    # never escaping) and this wrapper's plan for every callback
    # argument is that scalar conversion, select it and pass
    # the host callback through unwrapped; the entry inlines
    # the leaf conversions and the Nat-result validation at
    # each invoke site. Every other obligation must already be
    # wrapper-discharged (`reprSigWrapperCanSelectSurfaceEntry`),
    # an indexed position needs its guard actually emitted, and
    # a result containing a callback keeps the checked entry,
    # whose invocation adapter validates the returned callable.
    let surfaceEntrySymbol =
      compiledReprSurfaceSymbol.getOrDefault(defName)
    var surfaceRawArgs = newSeq[bool](argSyms.len)
    var useSurfaceSymbol = not surfaceEntrySymbol.isNil and
      not partialFunctionResult and planAligned and
      reprSigWrapperCanSelectSurfaceEntry(directReprTypes) and
      not adapterPlanContainsFunc(resultAdapterPlan) and
      (not directReprTypes.anyIt(reprPositionHasIndexedLeaf(it)) or
        indexedGuardDischarged)
    if useSurfaceSymbol:
      var surfaceArgIndex = 0
      for i, argSym in argSyms:
        let slot = generic.genericNames.len + i
        if slot >= piRuntimeSlots.len or not piRuntimeSlots[slot]:
          continue
        if surfaceArgIndex < directReprTypes.len - 1 and
            directReprTypes[surfaceArgIndex].kind == repFunc:
          if i < argAdapterPlans.len and
              adapterPlanScalarBoolCallback(argAdapterPlans[i]):
            surfaceRawArgs[i] = true
          else:
            useSurfaceSymbol = false
        inc surfaceArgIndex
    var entryName = if useSurfaceSymbol:
      surfaceEntrySymbol
    elif useBodySymbol:
      bodyEntrySymbol
    else:
      ident(compiledReprName)
    # Issue #581: a type parameter mentioned only in the body cannot
    # be inferred from the wrapper's call arguments, so instantiate
    # the direct proc explicitly with the wrapper's own generic
    # parameters when codegen recorded them all by wrapper-scope name.
    let reprGenericArgs = compiledReprGenericArgs.getOrDefault(defName)
    if reprGenericArgs.len > 0 and
        reprGenericArgs.allIt(it.len > 0 and
          it in generic.genericNames.mapIt($it)):
      var bracket = newTree(nnkBracketExpr, entryName)
      for argName in reprGenericArgs:
        bracket.add(ident(argName))
      entryName = bracket
    if useRepr and partialFunctionResult:
      var closureParams: seq[NimNode] = @[returnedResultType]
      var closureArgs: seq[NimNode] = @[]
      for i, argType in returnedArgTypes:
        let argSym = genSym(nskParam, "partialResultArg" & $i)
        closureArgs.add(argSym)
        closureParams.add(newIdentDefs(argSym, argType, newEmptyNode()))
      var partialCall = newCall(entryName)
      for i, argSym in argSyms:
        let slot = generic.genericNames.len + i
        if slot < piRuntimeSlots.len and piRuntimeSlots[slot]:
          let adaptedArg = emitBoundaryAdapter(argSym, argAdapterPlans[i])
          partialCall.add(if adaptedArg.isNil: argSym else: adaptedArg)
      for j, argSym in closureArgs:
        let adaptedArg = if j < returnedArgPlans.len:
            emitBoundaryAdapter(argSym, returnedArgPlans[j])
          else:
            nil
        partialCall.add(if adaptedArg.isNil: argSym else: adaptedArg)
      let adaptedResult = emitBoundaryAdapter(partialCall,
        resultAdapterPlan)
      var closureBody = newStmtList()
      closureBody.add(newTree(nnkReturnStmt,
        if adaptedResult.isNil: partialCall else: adaptedResult))
      let closure = newProc(params = closureParams,
        pragmas = newTree(nnkPragma, ident"closure"),
        body = closureBody)
      result.node = newNimNode(nnkProcDef)
      result.node.add(newTree(nnkPostfix, ident("*"), ident(defName)))
      result.node.add(newEmptyNode())
      result.node.add(generic.genericParams)
      result.node.add(reprFormal)
      result.node.add(newEmptyNode())
      result.node.add(newEmptyNode())
      result.node.add(newStmtList(closure))
      return result
    var reprCall = newCall(entryName)
    var reprArgIndex = 0
    for i, argSym in argSyms:
      let slot = generic.genericNames.len + i
      if slot < piRuntimeSlots.len and piRuntimeSlots[slot]:
        if useSurfaceSymbol and i < surfaceRawArgs.len and
            surfaceRawArgs[i]:
          # The surface entry takes this callback at its surface
          # spelling; no conversion closure (#581 Gate 4).
          reprCall.add(argSym)
        elif not partialFunctionResult and
            reprArgIndex < directReprTypes.len - 1:
          let adaptedArg = emitBoundaryAdapter(argSym, argAdapterPlans[i])
          reprCall.add(if adaptedArg.isNil: argSym else: adaptedArg)
        else:
          reprCall.add(argSym)
        inc reprArgIndex
    if useRepr:
      var reprStatements = newStmtList()
      for i, argSym in argSyms:
        if argSym.isNil: continue
        if hasExplicitGenericTypeWitness(argEponymTypes[i], codecMappings) and
            not containsEponymPiType(argEponymTypes[i]):
          let genericTypeGuard = runtimeDirectScalarDomainValidationExpr(
            argEponymTypes[i], argSym, reprArgNimTypes[i], codecMappings,
            records)
          if not genericTypeGuard.isNil:
            reprStatements.add(genericTypeGuard)
        let guard = runtimeIndexedFamilyGuardExpr(argEponymTypes[i], argSym,
          codecMappings, records, wrapperIndexOverrides)
        if not guard.isNil: reprStatements.add(guard)
        let vectorDataGuard = runtimeVectorDataGuardExpr(argEponymTypes[i],
          argSym, codecMappings, wrapperIndexOverrides)
        if not vectorDataGuard.isNil:
          reprStatements.add(vectorDataGuard)
        let cexprGuard = runtimeCExprGuardExpr(argEponymTypes[i],
          argSym, codecMappings)
        if not cexprGuard.isNil: reprStatements.add(cexprGuard)
        let matrixGuard = runtimeIndexedNatMatrixGuardExpr(argEponymTypes[i],
          argSym, codecMappings, wrapperIndexOverrides)
        if not matrixGuard.isNil: reprStatements.add(matrixGuard)
      let reprResult = genSym(nskLet, "checkedIndexedResult")
      reprStatements.add(newLetStmt(reprResult, reprCall))
      if hasExplicitGenericTypeWitness(params[0], codecMappings) and
          not containsEponymPiType(params[0]):
        let genericResultTypeGuard = runtimeDirectScalarDomainValidationExpr(
          params[0], reprResult, reprFormal[0], codecMappings, records)
        if not genericResultTypeGuard.isNil:
          reprStatements.add(genericResultTypeGuard)
      let resultGuard = runtimeIndexedFamilyGuardExpr(params[0], reprResult,
        codecMappings, records, wrapperIndexOverrides)
      if not resultGuard.isNil: reprStatements.add(resultGuard)
      let vectorDataResultGuard = runtimeVectorDataGuardExpr(params[0],
        reprResult, codecMappings, wrapperIndexOverrides)
      if not vectorDataResultGuard.isNil:
        reprStatements.add(vectorDataResultGuard)
      let cexprResultGuard = runtimeCExprGuardExpr(params[0], reprResult,
        codecMappings)
      if not cexprResultGuard.isNil:
        reprStatements.add(cexprResultGuard)
      let matrixResultGuard = runtimeIndexedNatMatrixGuardExpr(params[0],
        reprResult, codecMappings, wrapperIndexOverrides)
      if not matrixResultGuard.isNil:
        reprStatements.add(matrixResultGuard)
      let adaptedResult = if not partialFunctionResult and
          directReprTypes.len > 0:
        emitBoundaryAdapter(reprResult, resultAdapterPlan)
      else:
        nil
      reprStatements.add(if adaptedResult.isNil: reprResult else: adaptedResult)
      var guardedReprBody = newTree(nnkBlockExpr, newEmptyNode(),
        reprStatements)
      result.node = newNimNode(nnkProcDef)
      result.node.add(newTree(nnkPostfix, ident("*"), ident(defName)))
      result.node.add(newEmptyNode())
      result.node.add(generic.genericParams)
      result.node.add(reprFormal)
      result.node.add(newEmptyNode())
      result.node.add(newEmptyNode())
      result.node.add(guardedReprBody)
      return result
  # The Value-backed wrapper accepts Nim values directly, so enforce the
  # built-in scalar domains before encoding arguments. Representation-backed
  # calls are checked inside their exported direct proc.
  for i, argSym in argSyms:
    if argSym.isNil or i >= argNimTypes.len: continue
    let scalarGuard = runtimeDirectScalarDomainValidationExpr(
      argEponymTypes[i], argSym, argNimTypes[i], codecMappings, records)
    if not scalarGuard.isNil: wrapperBody.add(scalarGuard)
  if compiledName.len > 0:
    # Issue #329: the definition has a native Value proc; evaluate through
    # it instead of re-walking the definition's term per call. The typed
    # calling convention (codecs, bindings) is unchanged.
    let bindingsArg = if bindingSym.isNil:
      newCall(bindSym"initRuntimeBindings")
    else:
      bindingSym
    wrapperBody.add(newLetStmt(runtimeValue,
      newCall(ident(compiledName), runtimeValuesSeq, bindingsArg,
        q0ValuesSeq)))
  else:
    wrapperBody.add(newLetStmt(runtimeValue,
      newCall(bindSym"callValueFuncDir", callArgs)))
  let resultExpr = runtimeValueConversionExpr(params[0], valueResultType,
    runtimeValue, false, codecMappings, records, globalsSym,
    allowDependentSigma, wrapperIndexOverrides)
  if resultExpr.isNil:
    return (nil, "no runtime value conversion for result type '" &
      repr(params[0]) & "'")
  let checkedResult = genSym(nskLet, "checkedDirectScalarResult")
  let scalarGuard = runtimeDirectScalarDomainValidationExpr(
    params[0], checkedResult, valueResultType, codecMappings, records)
  if scalarGuard.isNil:
    wrapperBody.add(resultExpr)
  else:
    wrapperBody.add(newLetStmt(checkedResult, resultExpr))
    wrapperBody.add(scalarGuard)
    wrapperBody.add(checkedResult)

  result.node = newNimNode(nnkProcDef)
  result.node.add(newTree(nnkPostfix, ident("*"), ident(defName)))
  result.node.add(newEmptyNode())
  result.node.add(generic.genericParams)
  result.node.add(valueFormal)
  result.node.add(newEmptyNode())
  result.node.add(newEmptyNode())
  result.node.add(wrapperBody)
  return result

proc runtimeTypeValueExpr(n: NimNode, globals: NimNode,
    overrides: seq[tuple[name: string, value: NimNode]]): NimNode =
  if n.isNil: return nil
  if n.kind == nnkStmtListExpr:
    if n.len != 1: return nil
    return runtimeTypeValueExpr(n[0], globals, overrides)
  if n.kind in {nnkCall, nnkObjConstr} and n.len > 0 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Sig":
    let fields = runtimeSigmaFields(n, allowDependent = true)
    if fields.len < 2: return nil
    proc buildSigma(index: int,
        localOverrides: seq[tuple[name: string, value: NimNode]]): NimNode =
      if index == fields.high:
        return runtimeTypeValueExpr(fields[index].fieldType, globals,
          localOverrides)
      let domain = runtimeTypeValueExpr(fields[index].fieldType, globals,
        localOverrides)
      if domain.isNil: return nil
      var codomainOverrides = localOverrides
      var argument: NimNode = nil
      if fields[index].binder.len > 0:
        argument = genSym(nskParam, "runtimeSigmaArgument")
        codomainOverrides.add((fields[index].binder, argument))
      let codomain = buildSigma(index + 1, codomainOverrides)
      if codomain.isNil: return nil
      if argument.isNil:
        return newCall(bindSym"runtimeSigmaType", domain, codomain)
      let callback = newProc(
        params = @[bindSym"Value",
          newIdentDefs(argument, bindSym"Value", newEmptyNode())],
        body = newStmtList(codomain))
      var priorArguments = newNimNode(nnkBracket)
      for i, override in localOverrides:
        if i >= overrides.len or runtimeTypeReferencesName(n,
            overrides[i].name):
          priorArguments.add(copyNimTree(override.value))
      newCall(bindSym"runtimeDependentSigmaType", domain, globals,
        callback, newTree(nnkPrefix, ident"@", priorArguments))
    return buildSigma(0, overrides)
  if n.kind in {nnkIdent, nnkSym}:
    if overrides.len > 0:
      for i in countdown(overrides.high, 0):
        if $n == overrides[i].name:
          return copyNimTree(overrides[i].value)
    return newCall(bindSym"runtimeGlobalValue", globals, newLit($n))
  if n.kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
                nnkInt64Lit}:
    if n.intVal < 0: return newCall(bindSym"intToValue", newLit(n.intVal))
    return newCall(bindSym"natToValue", newLit(n.intVal), globals)
  if n.kind == nnkPrefix and n.len == 2 and $n[0] == "-" and
      n[1].kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
                    nnkInt64Lit}:
    return newCall(bindSym"intToValue", newLit(-n[1].intVal))
  if n.kind == nnkPar and n.len == 1:
    return runtimeTypeValueExpr(n[0], globals, overrides)
  if n.kind in {nnkIfExpr, nnkIfStmt}:
    var branches: seq[tuple[condition, value: NimNode]] = @[]
    var elseBranch: NimNode = nil
    for branch in n:
      case branch.kind
      of nnkElifExpr, nnkElifBranch:
        if branch.len != 2: return nil
        let conditionValue = runtimeTypeValueExpr(branch[0], globals,
          overrides)
        if conditionValue.isNil: return nil
        var valueNode = branch[1]
        if valueNode.kind == nnkStmtList:
          if valueNode.len != 1: return nil
          valueNode = valueNode[0]
        let value = runtimeTypeValueExpr(valueNode, globals, overrides)
        if value.isNil: return nil
        branches.add((conditionValue, value))
      of nnkElseExpr, nnkElse:
        if branch.len != 1: return nil
        elseBranch = branch[0]
      else:
        return nil
    if branches.len == 0 or elseBranch.isNil: return nil
    if elseBranch.kind == nnkStmtList:
      if elseBranch.len != 1: return nil
      elseBranch = elseBranch[0]
    result = runtimeTypeValueExpr(elseBranch, globals, overrides)
    if result.isNil: return nil
    let ifThenElse = newCall(bindSym"runtimeGlobalValue", globals,
      newLit("ifThenElse"))
    for i in countdown(branches.high, 0):
      let branchType = newCall(bindSym"runtimeValueTypeOf",
        branches[i].value, globals)
      result = newCall(bindSym"callRuntimeValue", ifThenElse,
        newTree(nnkBracket, branchType, branches[i].condition,
          branches[i].value, result))
    return
  if n.kind in {nnkCall, nnkObjConstr} and n.len > 0 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Pi":
    return runtimePiTypeValueExpr(n, globals, overrides)
  if n.kind == nnkInfix and n.len == 3 and $n[0] == "->":
    # Flatten the left spine (arrowOperands): recursing on n[1]/n[2]
    # directly would reify `A -> B -> C` as (A -> B) -> C, and a checked
    # curried value then fails validation against its own type.
    let operands = arrowOperands(n)
    result = runtimeTypeValueExpr(operands[^1], globals, overrides)
    if result.isNil: return nil
    for i in countdown(operands.len - 2, 0):
      let domain = runtimeTypeValueExpr(operands[i], globals, overrides)
      if domain.isNil: return nil
      result = newCall(bindSym"runtimeArrowType", domain, result)
    return
  if n.kind in {nnkCall, nnkCommand, nnkBracketExpr, nnkObjConstr,
                nnkInfix} and n.len >= 2:
    let fnNode = if n.kind == nnkInfix:
      ident($n[0]) else: n[0]
    let fnValue = runtimeTypeValueExpr(fnNode, globals, overrides)
    if fnValue.isNil: return nil
    var args = newNimNode(nnkBracket)
    let firstArg = if n.kind == nnkInfix: 1 else: 1
    for i in firstArg ..< n.len:
      let argValue = runtimeTypeValueExpr(n[i], globals, overrides)
      if argValue.isNil: return nil
      args.add(argValue)
    return newCall(bindSym"callRuntimeValue", fnValue,
      newTree(nnkPrefix, ident"@", args))
  nil

proc dynamicGenericRuntimeWrapper(decl: NimNode, baseDir, src,
    defName: string, bindings: seq[HostPostulateBinding],
    mappings: seq[HostRuntimeType], checkedGlobals: Globals,
    records: seq[HostRecord],
    allowDependentSigma = false,
    returnRuntimeValue = false,
    allowGenericFunctionValues = false,
    binderCache: BinderClassificationCache = nil,
    analyzedReprTypes: seq[ReprType] = @[],
    analyzedQ0Types: seq[Q0SlotPlan] = @[]): NimNode =
  ## Emit a sibling wrapper where supported value-indexed generics are
  ## ordinary runtime parameters instead of Nim `static` parameters. For
  ## dependent Sigma values, the caller can request a typed overload whose
  ## codecs are checked against the generated Sigma witness. Argument
  ## and result spellings derive from the representation plan when it
  ## aligns with the source telescope (#805 roadmap (4)), as the typed
  ## wrapper's do; the generic-binder formals keep the recorded binder
  ## classification's spellings, since the plan has no position for a
  ## generic binder.
  let generic = classifyBinders(binderCache, decl, mappings, records,
    allowGenericValues = true,
    allowUnmappedValues = true,
    allowDependentSigma = allowDependentSigma,
    allowGenericFunctionValues = allowGenericFunctionValues)
  if generic.error.len > 0 or generic.genericNames.len == 0 or
      generic.typeNames.len > 0:
    return nil
  let params = decl[3]
  if params.len == 0 or params[0].kind == nnkEmpty: return nil
  let planSlots = alignedPlanSlots(checkedGlobals, defName,
    generic.genericNames, params, analyzedReprTypes)
  var resultType = if returnRuntimeValue:
    nil
  elif planSlots.len > 0 and not containsProcType(params[0]):
    nimSurfaceType(analyzedReprTypes[^1], allowArray = false)
  else:
    runtimeNimType(params[0], generic.codecMappings, records,
      allowDependentSigma)
  if not returnRuntimeValue and resultType.isNil: return nil
  var formal = newNimNode(nnkFormalParams)
  formal.add(if returnRuntimeValue:
    bindSym"RuntimeValueResult" else: resultType)
  var genericSyms: seq[NimNode] = @[]
  var genericNimTypes: seq[NimNode] = @[]
  var genericValueHasCodec: seq[bool] = @[]
  for i, genericName in generic.genericNames:
    var dynamicType: NimNode = nil
    var hasValueCodec = false
    if generic.genericNatArgs[i] or generic.genericIntArgs[i]:
      dynamicType = ident"int"
    elif generic.genericBoolArgs[i]:
      dynamicType = ident"bool"
    elif generic.genericValueArgs[i]:
      if not generic.genericValueTypes[i].isNil:
        let codecType = runtimeNimType(generic.genericValueTypes[i],
          generic.codecMappings, records, allowDependentSigma)
        hasValueCodec = not codecType.isNil
        if hasValueCodec:
          dynamicType = if not runtimeEponymPiParts(
              generic.genericValueTypes[i]).resultType.isNil:
            ident"auto"
          else:
            codecType
      if dynamicType.isNil:
        dynamicType = bindSym"RuntimeValue"
    elif not generic.genericMappedTypes[i].isNil:
      dynamicType = copyNimTree(generic.genericMappedNimTypes[i])
    if dynamicType.isNil: return nil
    let sym = genSym(nskParam, "dynamicGeneric" & $genericName)
    formal.add(newIdentDefs(sym, dynamicType, newEmptyNode()))
    genericSyms.add(sym)
    genericNimTypes.add(dynamicType)
    genericValueHasCodec.add(hasValueCodec)
  var argSyms: seq[NimNode] = @[]
  var argNames: seq[string] = @[]
  var argEponymTypes: seq[NimNode] = @[]
  var argNimTypes: seq[NimNode] = @[]
  var sourceArgIndex = 0
  var planArgIndex = 0
  for i in 1 ..< params.len:
    let p = params[i]
    if p.kind != nnkIdentDefs: return nil
    for j in 0 ..< p.len - 2:
      let argName = if p[j].kind == nnkPragmaExpr: p[j][0] else: p[j]
      # A runtime slot consumes the next plan position; a q0 slot has
      # none, and its witness formal spells from the recorded slot
      # classification when one was recorded.
      let slot = generic.genericNames.len + sourceArgIndex
      inc sourceArgIndex
      var argType: NimNode
      if planSlots.len > 0 and slot < planSlots.len and planSlots[slot]:
        let walkType = if containsProcType(p[^2]):
          runtimeNimType(p[^2], generic.codecMappings, records,
            allowDependentSigma)
        else:
          nil
        argType = planSurfaceSpelling(analyzedReprTypes[planArgIndex],
          p[^2], walkType)
        inc planArgIndex
      elif planSlots.len > 0 and slot < planSlots.len and
          not containsProcType(p[^2]) and
          analyzedQ0Types.len == planSlots.len:
        argType = q0RecordedSpelling(analyzedQ0Types, slot,
          allowArray = false)
      else:
        argType = runtimeNimType(p[^2], generic.codecMappings, records,
          allowDependentSigma)
      if argType.isNil: return nil
      let argSym = genSym(nskParam, $argName)
      formal.add(newIdentDefs(argSym, argType, newEmptyNode()))
      argSyms.add(argSym)
      argNames.add($argName)
      argEponymTypes.add(p[^2])
      argNimTypes.add(argType)
  let globalsSym = genSym(nskLet, "dynamicGlobals")
  let defsSym = genSym(nskLet, "dynamicDefs")
  let bindingsSym = genSym(nskVar, "dynamicBindings")
  let dirLit = newLit(baseDir)
  let srcLit = newLit(src)
  let nameLit = newLit(defName)
  var body = newStmtList()
  body.add(newLetStmt(globalsSym,
    newCall(bindSym"getGlobalsDir", dirLit, srcLit)))
  var typeIndexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
  var genericIndexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
  for i, genericSym in genericSyms:
    var encodedGeneric: NimNode
    if generic.genericNatArgs[i]:
      encodedGeneric = newCall(bindSym"natToValue", genericSym, globalsSym)
    elif generic.genericBoolArgs[i]:
      encodedGeneric = newCall(bindSym"boolToValue", genericSym, globalsSym)
    elif generic.genericIntArgs[i]:
      encodedGeneric = newCall(bindSym"intToValue", genericSym)
    elif generic.genericValueArgs[i]:
      if genericValueHasCodec[i]:
        encodedGeneric = runtimeValueConversionExpr(
          generic.genericValueTypes[i], genericNimTypes[i], genericSym,
          true, generic.codecMappings, records, globalsSym,
          allowDependentSigma, genericIndexOverrides)
      else:
        encodedGeneric = copyNimTree(genericSym)
    elif not generic.genericMappedTypes[i].isNil:
      encodedGeneric = runtimeValueConversionExpr(
        generic.genericMappedTypes[i], generic.genericMappedNimTypes[i],
        genericSym, true, generic.codecMappings, records, globalsSym,
        allowDependentSigma, genericIndexOverrides)
    if encodedGeneric.isNil: return nil
    var validateEncodedMappedVariant = false
    var validateEncodedIndexedCodec = false
    if not generic.genericValueArgs[i] and
        not generic.genericMappedTypes[i].isNil:
      let mappedHead = runtimeTypeHead(generic.genericValueTypeExprs[i])
      if mappedHead.kind == nnkIdent:
        for mapping in mappings:
          if mapping.isRuntimeVariant and
              mapping.eponymName == $mappedHead:
            validateEncodedMappedVariant = true
          if mapping.isRuntimeCodec and
              mapping.eponymName == $mappedHead and
              generic.genericValueTypeExprs[i].kind in
                {nnkCall, nnkObjConstr, nnkBracketExpr}:
            validateEncodedIndexedCodec = true
    let validateUnmappedValue = generic.genericValueArgs[i] and
      not genericValueHasCodec[i]
    let validateCodecBackedDependentSigma =
      generic.genericValueArgs[i] and genericValueHasCodec[i] and
      containsDependentSigma(generic.genericValueTypeExprs[i])
    let validateCodecBackedFunctionValue =
      generic.genericValueArgs[i] and genericValueHasCodec[i] and
      containsEponymPiType(generic.genericValueTypeExprs[i])
    if validateUnmappedValue or validateEncodedMappedVariant or
        validateEncodedIndexedCodec or validateCodecBackedDependentSigma or
        validateCodecBackedFunctionValue:
      let expectedType = runtimeTypeValueExpr(
        generic.genericValueTypeExprs[i], globalsSym, typeIndexOverrides)
      if expectedType.isNil: return nil
      body.add(newCall(bindSym"validateRuntimeValueAgainstType",
        if validateUnmappedValue: genericSym else: encodedGeneric,
        expectedType, globalsSym))
    typeIndexOverrides.add(($generic.genericNames[i], encodedGeneric))
    genericIndexOverrides.add(($generic.genericNames[i], genericSym))
  body.add(newLetStmt(defsSym,
    newCall(bindSym"getDefsDir", dirLit, srcLit)))
  body.add(newVarStmt(bindingsSym, newCall(bindSym"initRuntimeBindings")))
  for binding in bindings:
    body.add(bindingCall(binding, bindingsSym, globalsSym,
                         generic.codecMappings, records, checkedGlobals))
  var values = newNimNode(nnkBracket)
  var indexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
  for i, genericName in generic.genericNames:
    var encoded: NimNode
    if generic.genericNatArgs[i]:
      encoded = newCall(bindSym"natToValue", genericSyms[i], globalsSym)
    elif generic.genericBoolArgs[i]:
      encoded = newCall(bindSym"boolToValue", genericSyms[i], globalsSym)
    elif generic.genericIntArgs[i]:
      encoded = newCall(bindSym"intToValue", genericSyms[i])
    elif generic.genericValueArgs[i]:
      if genericValueHasCodec[i]:
        encoded = runtimeValueConversionExpr(generic.genericValueTypes[i],
          genericNimTypes[i], genericSyms[i], true, generic.codecMappings,
          records, globalsSym, allowDependentSigma, indexOverrides)
      else:
        encoded = copyNimTree(genericSyms[i])
    else:
      encoded = runtimeValueConversionExpr(generic.genericMappedTypes[i],
        genericNimTypes[i], genericSyms[i], true, generic.codecMappings,
        records, globalsSym, allowDependentSigma, indexOverrides)
    if encoded.isNil: return nil
    values.add(encoded)
    indexOverrides.add(($genericName, genericSyms[i]))
  for i, argSym in argSyms:
    let encoded = runtimeValueConversionExpr(argEponymTypes[i], argNimTypes[i],
      argSym, true, generic.codecMappings, records, globalsSym,
      allowDependentSigma, indexOverrides)
    if encoded.isNil: return nil
    values.add(encoded)
    indexOverrides.add((argNames[i], argSym))
  let runtimeResult = genSym(nskLet, "dynamicRuntimeResult")
  let call = newCall(bindSym"callDefValueWithBindings",
    newCall(bindSym"findDef", defsSym, nameLit),
    newTree(nnkPrefix, ident"@", values), bindingsSym, globalsSym)
  body.add(newLetStmt(runtimeResult, call))
  if returnRuntimeValue:
    body.add(newTree(nnkTupleConstr, runtimeResult, globalsSym))
  else:
    let decoded = runtimeValueConversionExpr(params[0], resultType,
      runtimeResult, false, generic.codecMappings, records, globalsSym,
      allowDependentSigma, indexOverrides)
    if decoded.isNil: return nil
    body.add(decoded)
  result = newNimNode(nnkProcDef)
  result.add(newTree(nnkPostfix, ident"*", ident(if returnRuntimeValue:
    defName & "RuntimeValueDynamic" else: defName & "Dynamic")))
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(formal)
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(body)

proc typedRuntimeValueWrapper(decl: NimNode, baseDir, src, defName: string,
                              bindings: seq[HostPostulateBinding],
                              mappings: seq[HostRuntimeType],
                              checkedGlobals: Globals,
                              records: seq[HostRecord],
                              allowDependentSigma = false,
                              compiled: Table[string, string],
                              binderCache: BinderClassificationCache = nil,
                              analyzedReprTypes: seq[ReprType] = @[],
                              analyzedQ0Types: seq[Q0SlotPlan] = @[]):
    NimNode =
  ## Emit a typed host-argument overload that returns the checked result as a
  ## Value. This keeps the definition's full Eponym signature while exposing
  ## only codecs explicitly described by runtimeType and the primitive codecs.
  ## Argument spellings derive from the representation plan when it
  ## aligns with the source telescope (#805 roadmap (4)); the result
  ## is always `RuntimeValueResult` and the generic parameters keep
  ## the recorded binder classification's spellings.
  if decl.kind != nnkProcDef:
    return nil
  let generic = classifyBinders(binderCache, decl, mappings, records,
    allowDependentSigma = allowDependentSigma)
  if generic.error.len > 0: return nil
  let codecMappings = generic.codecMappings
  let params = decl[3]
  if params.len <= 1 or params[0].kind == nnkEmpty:
    return nil

  var formal = newNimNode(nnkFormalParams)
  formal.add(bindSym"RuntimeValueResult")
  var argSyms: seq[NimNode] = @[]
  var argNames: seq[string] = @[]
  var eponymTypes: seq[NimNode] = @[]
  var nimTypes: seq[NimNode] = @[]
  let piValueSlots = runtimePiValueSlotsForDecl(checkedGlobals, defName,
    generic.genericNames, params)
  var sourceArgCount = 0
  for i in 1 ..< params.len:
    if params[i].kind == nnkIdentDefs:
      sourceArgCount += params[i].len - 2
  let piSlotsAlignedToSource = piValueSlots.aligned and
    piValueSlots.slots.len == generic.genericNames.len + sourceArgCount
  let planSlots = alignedPlanSlots(checkedGlobals, defName,
    generic.genericNames, params, analyzedReprTypes)
  var sourceArgIndex = 0
  var planArgIndex = 0
  for i in 1 ..< params.len:
    let p = params[i]
    if p.kind != nnkIdentDefs: return nil
    for j in 0 ..< p.len - 2:
      let argName = if p[j].kind == nnkPragmaExpr: p[j][0] else: p[j]
      let slot = generic.genericNames.len + sourceArgIndex
      let q0Slot = piSlotsAlignedToSource and slot < piValueSlots.slots.len and
        not piValueSlots.slots[slot]
      inc sourceArgIndex
      var nimType: NimNode
      if planSlots.len > 0 and slot < planSlots.len and planSlots[slot]:
        let walkType = if containsProcType(p[^2]):
          runtimeNimType(p[^2], codecMappings, records, allowDependentSigma)
        else:
          nil
        nimType = planSurfaceSpelling(analyzedReprTypes[planArgIndex],
          p[^2], walkType)
        inc planArgIndex
      elif q0Slot and planSlots.len > 0 and
          not containsProcType(p[^2]) and
          analyzedQ0Types.len == planSlots.len:
        # Witness formal from the recorded slot classification; nil
        # is the recorded erased decision, not a walk failure.
        nimType = q0RecordedSpelling(analyzedQ0Types, slot,
          allowArray = false)
      else:
        nimType = runtimeNimType(p[^2], codecMappings, records,
          allowDependentSigma)
      let erased = q0Slot and nimType.isNil
      if erased:
        argSyms.add(nil)
        argNames.add($argName)
        eponymTypes.add(p[^2])
        nimTypes.add(nil)
        continue
      if nimType.isNil: return nil
      let argSym = genSym(nskParam, $argName)
      let formalType = if callbackCanDeferGenericInference(params, i,
          generic.typeNames): ident"auto"
        else: nimType
      let defaultValue = if p[^1].kind == nnkEmpty: newEmptyNode()
                         else: copyNimTree(p[^1])
      formal.add(newIdentDefs(argSym, formalType, defaultValue))
      argSyms.add(argSym)
      argNames.add($argName)
      eponymTypes.add(p[^2])
      nimTypes.add(nimType)

  let globalsSym = genSym(nskLet, "runtimeGlobals")
  var values = newNimNode(nnkBracket)
  for genericArg in genericRuntimeValueArgs(generic, globalsSym,
      codecMappings, records):
    values.add(genericArg)
  var runtimeValueIndexOverrides: seq[tuple[name: string, value: NimNode]] = @[]
  for i, argSym in argSyms:
    if argSym.isNil:
      values.add(newCall(bindSym"unitValue"))
    else:
      let converted = runtimeValueConversionExpr(eponymTypes[i], nimTypes[i],
        argSym, true, codecMappings, records, globalsSym,
        allowDependentSigma, runtimeValueIndexOverrides)
      if converted.isNil: return nil
      values.add(converted)
      runtimeValueIndexOverrides.add((argNames[i], argSym))
  let valuesSeq = newTree(nnkPrefix, ident("@"), values)
  let dirLit = newLit(baseDir)
  let srcLit = newLit(src)
  let nameLit = newLit(defName)
  let defsSym = genSym(nskLet, "runtimeDefs")
  let runtimeValueSym = genSym(nskLet, "runtimeValue")
  var body = newStmtList()
  body.add(newLetStmt(globalsSym,
    newCall(bindSym"getGlobalsDir", dirLit, srcLit)))
  body.add(newLetStmt(defsSym,
    newCall(bindSym"getDefsDir", dirLit, srcLit)))
  var bindingSym: NimNode = nil
  bindingSym = genSym(nskVar, "runtimeBindings")
  body.add(newVarStmt(bindingSym, newCall(bindSym"initRuntimeBindings")))
  if bindings.len > 0:
    for binding in bindings:
      body.add(bindingCall(binding, bindingSym, globalsSym, codecMappings,
                           records, checkedGlobals))
  let piRuntimeSlots = piValueSlots.slots
  let compiledArgs = newNimNode(nnkBracket)
  let q0Args = newNimNode(nnkBracket)
  let slotAlignmentMatches = piValueSlots.aligned and
    piRuntimeSlots.len == values.len
  if slotAlignmentMatches:
    for i, value in values:
      if piRuntimeSlots[i]: compiledArgs.add(value)
      else: q0Args.add(value)
  let compiledArgsSeq = newTree(nnkPrefix, ident("@"), compiledArgs)
  let q0ArgsSeq = newTree(nnkPrefix, ident("@"), q0Args)
  let compiledName = compiled.getOrDefault(defName, "")
  let runtimeCall =
    if compiledName.len > 0 and slotAlignmentMatches:
      # Issue #329: evaluate through the definition's native Value proc.
      newCall(ident(compiledName), compiledArgsSeq, bindingSym, q0ArgsSeq)
    else:
      newCall(bindSym"callDefValueWithBindings",
        newCall(bindSym"findDef", defsSym, nameLit), valuesSeq, bindingSym)
  body.add(newLetStmt(runtimeValueSym,
    runtimeCall))
  body.add(newTree(nnkTupleConstr, runtimeValueSym, globalsSym))

  result = newNimNode(nnkProcDef)
  result.add(newTree(nnkPostfix, ident("*"), ident(defName & "RuntimeValue")))
  result.add(newEmptyNode())
  result.add(generic.genericParams)
  result.add(formal)
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(body)

proc checkedLambdaArity(definition: ElabDef): int =
  ## Imported definitions have no Nim declaration from which to get arity.
  ## Their checked lambda telescope is the source of truth for the raw ABI.
  var body = definition.tmTm
  while not body.isNil and body.kind == tLam:
    inc result
    body = body.scope.bdy

proc rawRuntimeValueWrapper(baseDir, src, defName: string,
    expectedArity: int,
    bindings: seq[HostPostulateBinding], mappings: seq[HostRuntimeType],
    records: seq[HostRecord], checkedGlobals: Globals,
    wrapperSuffix = "RuntimeValue"): NimNode =
  ## Expose an imported checked definition when no local Nim signature is
  ## available. Callers explicitly pass its arguments as Eponym Values.
  let argsSym = genSym(nskParam, "runtimeArguments")
  let globalsSym = genSym(nskLet, "runtimeGlobals")
  let defsSym = genSym(nskLet, "runtimeDefs")
  let bindingsSym = genSym(nskVar, "runtimeBindings")
  let valueSym = genSym(nskLet, "runtimeValue")
  let dirLit = newLit(baseDir)
  let srcLit = newLit(src)
  let nameLit = newLit(defName)
  let arityLit = newLit(expectedArity)
  var body = newStmtList()
  body.add quote do:
    if `argsSym`.len != `arityLit`:
      raise newException(ValueError,
        "runtimeValue argument count mismatch for " & `nameLit`)
  body.add(newLetStmt(globalsSym,
    newCall(bindSym"getGlobalsDir", dirLit, srcLit)))
  body.add(newLetStmt(defsSym,
    newCall(bindSym"getDefsDir", dirLit, srcLit)))
  body.add(newVarStmt(bindingsSym, newCall(bindSym"initRuntimeBindings")))
  for binding in bindings:
    body.add(bindingCall(binding, bindingsSym, globalsSym, mappings, records,
                         checkedGlobals))
  body.add(newLetStmt(valueSym,
    newCall(bindSym"callDefValueWithBindings",
      newCall(bindSym"findDef", defsSym, nameLit), argsSym, bindingsSym,
      globalsSym)))
  body.add(newTree(nnkTupleConstr, valueSym, globalsSym))
  result = newNimNode(nnkProcDef)
  result.add(newTree(nnkPostfix, ident"*",
    ident(defName & wrapperSuffix)))
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  var formal = newNimNode(nnkFormalParams)
  formal.add(bindSym"RuntimeValueResult")
  formal.add(newIdentDefs(argsSym,
    newTree(nnkBracketExpr, ident"openArray", bindSym"RuntimeValue"), newEmptyNode()))
  result.add(formal)
  result.add(newEmptyNode())
  result.add(newEmptyNode())
  result.add(body)

var postulateAdapterBlockSeq409 {.compileTime.} = 0
  ## Issue #409: per-`eponymBlock`-expansion counter so emitted typed
  ## adapter proc names are unique across blocks in one compilation.

# --- Issue #478: unified block — use-gated sheds ---------------------------

proc allTermNodes(tm: Term): seq[Term] =
  ## All nodes of a checked term, depth-first (mirrors hasUnresolvedMetas'
  ## case structure in usage_check). The accumulator is threaded as a
  ## parameter rather than captured, since a closure may not capture a
  ## `var` parameter.
  proc go(t: Term, acc: var seq[Term]) =
    if t.isNil: return
    acc.add(t)
    case t.kind
    of tMeta, tV, tR, tC, tType, tInt, tNatLit, tNatSing: discard
    of tLam, tPi, tSi: go(t.dom, acc); go(t.scope.bdy, acc)
    of tApp: go(t.fn, acc); go(t.arg, acc)
    of tPair: go(t.pFst, acc); go(t.pSnd, acc); go(t.pScope.bdy, acc)
    of tFst, tSnd, tAbsurd: go(t.sub, acc)
    of tLet: go(t.letVal, acc); go(t.letTy, acc); go(t.letScope.bdy, acc)
    of tPrim: go(t.primTy, acc)
  result = @[]
  go(tm, result)

proc collectTermMetaIds(tm: Term, acc: var HashSet[int]) =
  for t in allTermNodes(tm):
    if t.kind == tMeta: acc.incl(t.metaId)

proc lineColOffset(src: string, line, col: int): int =
  ## Issue #478: 1-based (line, col) in `src` to 0-based byte offset,
  ## or -1 when the position is out of range. Used to splice filled
  ## draft text at a shed hole's recorded position.
  var cur = 1
  var lineStart = 0
  var i = 0
  while i < src.len:
    if src[i] == '\n':
      if cur == line: break
      inc cur
      lineStart = i + 1
    inc i
  if cur != line: return -1
  let off = lineStart + col - 1
  if off > src.len: -1 else: off

proc collectTermRefIds(tm: Term, acc: var HashSet[int]) =
  for t in allTermNodes(tm):
    if t.kind == tR: acc.incl(t.refId)

proc gateWrapperProc(tw: NimNode, message: string): NimNode =
  ## Issue #478: turn a typed wrapper proc into a use-gated one. The
  ## declared signature is kept; a {.error.} pragma makes any use a
  ## compile error, and the body becomes a bare raise, which typechecks
  ## for any result type since it never returns (this sidesteps the
  ## default(T) inhabitation problem for abstract/uninhabited results).
  ## tw is freshly built by typedRuntimeWrapper, so mutating it is safe.
  ## ProcDef layout (verified): [0] name, [1] pattern, [2] generics,
  ## [3] formals, [4] pragmas, [5] exceptions, [6] body.
  result = tw
  let msgLit = newLit(message)
  result[4] = newTree(nnkPragma,
    newTree(nnkExprColonExpr, ident"error", msgLit))
  result[6] = quote do:
    raise newException(CatchableError, `msgLit`)

proc computeGated(defs: seq[ElabDef], checkedGlobals: Globals,
                  ms: MetaStore, sheds: seq[ShedInfo],
                  draftErrors: Table[string, string],
                  forceGated: Table[string, string]):
    tuple[gated: HashSet[string], reasons: Table[string, string]] =
  ## Issue #478: which defs must not be compiled or normally wrapped.
  ## Seeds: defs whose (zonked) term or type still mentions a tMeta, plus
  ## force-gated defs (e.g. post-fill usage failures). Closure: any def
  ## whose body references a gated def is gated too, since its compiled
  ## proc would otherwise call a callee excluded from codegen.
  var refToName = initTable[int, string]()
  for name, g in checkedGlobals:
    if not g.tm.isNil and g.tm.kind == tR:
      refToName[g.tm.refId] = name
  var defNames = initHashSet[string]()
  for d in defs: defNames.incl(d.name)
  var callers = initTable[string, seq[string]]()
  var metaToShed = initTable[int, string]()
  for s in sheds:
    if s.holeIdx >= 0 and s.holeIdx < ms.holes.len:
      metaToShed[ms.holes[s.holeIdx].holeTerm.metaId] = s.name
  var seeds = initHashSet[string]()
  var reasons = initTable[string, string]()
  # Issue #520: root-cause shed names per seed def, propagated to transitive
  # callers so the closure diagnostic can name the shed.
  var seedSheds = initTable[string, seq[string]]()
  for d in defs:
    var refs: HashSet[int]
    collectTermRefIds(d.tmTm, refs)
    for r in refs:
      if r in refToName and refToName[r] in defNames:
        callers.mgetOrPut(refToName[r], @[]).add(d.name)
    var parts: seq[string] = @[]
    var mids: HashSet[int]
    collectTermMetaIds(d.tmTm, mids)
    collectTermMetaIds(d.tyTm, mids)
    for mid in mids:
      if mid in metaToShed:
        let sn = metaToShed[mid]
        if sn notin seedSheds.getOrDefault(d.name, @[]):
          seedSheds.mgetOrPut(d.name, @[]).add(sn)
        var p = "shed '" & sn & "' is incomplete"
        if sn in draftErrors: p &= " (draft failed: " & draftErrors[sn] & ")"
        parts.add(p)
      else:
        parts.add("unresolved hole")
    if d.name in forceGated:
      parts.add(forceGated[d.name])
    if parts.len > 0:
      seeds.incl(d.name)
      reasons[d.name] = "eponymBlock: '" & d.name & "' is incomplete (" &
        parts.join("; ") &
        "); it cannot be called until its sheds are filled"
  var gated = seeds
  var queue = toSeq(seeds)
  # Issue #520: each gated def's root-cause sheds — the incomplete sheds that
  # ultimately gate it. Seeds carry their own; closure defs inherit the union
  # of their gated callees' root sheds, propagated to a fixpoint (re-queue on
  # newly learned roots; sets only grow, so this terminates).
  var rootSheds = initTable[string, seq[string]]()
  for d in defs:
    if d.name in seeds:
      rootSheds[d.name] = seedSheds.getOrDefault(d.name, @[])
  while queue.len > 0:
    let cur = queue.pop()
    for caller in callers.getOrDefault(cur, @[]):
      var merged = false
      for s in rootSheds.getOrDefault(cur, @[]):
        if s notin rootSheds.getOrDefault(caller, @[]):
          rootSheds.mgetOrPut(caller, @[]).add(s)
          merged = true
      if caller notin gated:
        gated.incl(caller)
        queue.add(caller)
      elif merged:
        queue.add(caller)  # new root sheds learned; propagate onward
  for name in gated:
    if name in reasons: continue
    var callee = ""
    for d in defs:
      if d.name != name: continue
      var refs: HashSet[int]
      collectTermRefIds(d.tmTm, refs)
      for r in refs:
        if r in refToName and refToName[r] in gated:
          callee = refToName[r]
          break
      break
    # Issue #520: the transitive diagnostic must name the shed and explain
    # use-gating — "the block compiled" is not "all declarations are usable".
    let roots = sorted(rootSheds.getOrDefault(name, @[]))
    var cause, expl, remedy: string
    if roots.len == 1:
      cause = "root cause: shed '" & roots[0] & "' is incomplete"
      remedy = "fill shed '" & roots[0] & "' to make '" & name & "' callable"
      expl = "sheds let an incomplete definition elaborate alongside working " &
        "code, but any use of it — directly or through another definition — " &
        "is a compile error"
    elif roots.len > 1:
      let shedList = roots.mapIt("'" & it & "'").join(", ")
      cause = "root causes: sheds " & shedList & " are incomplete"
      remedy = "fill sheds " & shedList & " to make '" & name & "' callable"
      expl = "sheds let an incomplete definition elaborate alongside working " &
        "code, but any use of it — directly or through another definition — " &
        "is a compile error"
    else:
      cause = "root cause: '" & callee & "' is incomplete"
      remedy = "complete '" & callee & "' to make '" & name & "' callable"
      expl = "a definition with an unfilled hole elaborates but is use-gated: " &
        "calling it, directly or transitively, is a compile error"
    reasons[name] = "eponymBlock: '" & name & "' calls gated '" & callee &
      "' and is itself gated (" & cause & "); " & expl & "; " & remedy
  (gated, reasons)

proc unboundPostulateRoots(defName: string, unbound: HashSet[string],
                           allDefs: seq[ElabDef],
                           checkedGlobals: Globals): seq[string] =
  ## Issue #518: the declared postulates (with no host binding) that
  ## `defName` references, directly or through other definitions. The
  ## closure follows body (term) references only, like computeGated —
  ## a postulate mentioned only in a type position never needs a runtime
  ## representation, so it cannot be the reason compilation fails.
  var refToName = initTable[int, string]()
  for name, g in checkedGlobals:
    if not g.tm.isNil and g.tm.kind == tR:
      refToName[g.tm.refId] = name
  var callees = initTable[string, seq[string]]()
  for d in allDefs:
    var refs: HashSet[int]
    collectTermRefIds(d.tmTm, refs)
    for r in refs:
      if r in refToName:
        callees.mgetOrPut(d.name, @[]).add(refToName[r])
  var seen = initHashSet[string]()
  var queue = @[defName]
  seen.incl(defName)
  while queue.len > 0:
    let cur = queue.pop()
    for c in callees.getOrDefault(cur, @[]):
      if c notin seen:
        seen.incl(c)
        if c in unbound and c notin result:
          result.add(c)
        queue.add(c)
  result = sorted(result)

proc unboundDirectly(defName: string, roots: seq[string],
                     allDefs: seq[ElabDef],
                     checkedGlobals: Globals): bool =
  ## Issue #518: does `defName`'s own body reference any of `roots`
  ## directly (vs only through other definitions)?
  var rootIds = initHashSet[int]()
  for r in roots:
    if r in checkedGlobals:
      let g = checkedGlobals[r]
      if not g.tm.isNil and g.tm.kind == tR:
        rootIds.incl(g.tm.refId)
  for d in allDefs:
    if d.name != defName: continue
    var refs: HashSet[int]
    collectTermRefIds(d.tmTm, refs)
    for r in refs:
      if r in rootIds: return true
  false

type
  RuntimeDirectArgPlan = object
    ## One checked runtime binder aligned with a generated direct entry.
    ## q0 binders are absent; their positions are accounted for during
    ## analysis using the checked Pi telescope.
    checkedType: NimNode
    sourcePath: string
    hostName: NimNode
    hostType: NimNode
    representation: ReprType

  RuntimeDirectBoundaryPlan = object
    ## The analyzed boundary contract for one public direct representation
    ## entry. Keep source-to-host alignment separate from guard emission so
    ## later adapters can consume the same binder analysis.
    sourceName: string
    directName: string
    reprSignature: seq[ReprType]
    q0Types: seq[Q0SlotPlan]
    args: seq[RuntimeDirectArgPlan]
    loweredResultArgs: seq[ReprType]
    checkedResultType: NimNode
    hostResultType: NimNode
    resultRepresentation: ReprType

var runtimeDirectBoundaryPlans {.compileTime.} =
  initTable[string, RuntimeDirectBoundaryPlan]()

proc runtimeDirectBoundaryPlanKey(source, name: string): string =
  source & "\x00" & name

proc analyzedDirectReprTypes(source, name: string): seq[ReprType] =
  let key = runtimeDirectBoundaryPlanKey(source, name)
  if key in runtimeDirectBoundaryPlans:
    return runtimeDirectBoundaryPlans[key].reprSignature
  @[]

proc analyzedDirectQ0Types(source, name: string): seq[Q0SlotPlan] =
  let key = runtimeDirectBoundaryPlanKey(source, name)
  if key in runtimeDirectBoundaryPlans:
    return runtimeDirectBoundaryPlans[key].q0Types
  @[]

proc analyzedDirectArgPaths(source, name: string): seq[string] =
  let key = runtimeDirectBoundaryPlanKey(source, name)
  if key in runtimeDirectBoundaryPlans:
    for arg in runtimeDirectBoundaryPlans[key].args:
      result.add(arg.sourcePath)

proc analyzedDirectSinkArgs(source, name: string): seq[bool] =
  ## Per direct-entry argument: does its formal take `sink` (the
  ## body needs ownership, #581 Gate 4)? The typed wrapper mirrors
  ## it so a temporary argument moves through both entries instead
  ## of deep-copying at the wrapper.
  let key = runtimeDirectBoundaryPlanKey(source, name)
  if key in runtimeDirectBoundaryPlans:
    for arg in runtimeDirectBoundaryPlans[key].args:
      result.add(not arg.hostType.isNil and
        arg.hostType.kind == nnkCommand and arg.hostType.len == 2 and
        $arg.hostType[0] == "sink")

proc directHostTypeMatchesRepr(n: NimNode, reprType: ReprType): bool =
  ## `sink T` changes ownership/move behavior of a generated parameter, not
  ## its runtime carrier. Compare the underlying Nim type to the descriptor.
  if n.kind == nnkCommand and n.len == 2 and $n[0] == "sink":
    return nimTypeMatchesRepr(n[1], reprType)
  nimTypeMatchesRepr(n, reprType)

proc runtimeDeclGenericBinderNames(decl: NimNode): seq[NimNode] =
  ## Preserve every declared generic binder in source-to-Pi alignment, even
  ## when genericRuntimeInfo rejects its host role and cannot produce a
  ## runtime codec for it.
  if decl.len <= 2 or decl[2].kind == nnkEmpty: return @[]
  for param in decl[2]:
    if param.kind != nnkIdentDefs or param.len < 3:
      error("eponymBlock runtime plan: cannot analyze generic binder " &
        "declarations", param)
    for i in 0 ..< param.len - 2:
      result.add(if param[i].kind == nnkPragmaExpr:
        copyNimTree(param[i][0]) else: copyNimTree(param[i]))

proc runtimeDeclGenericBinderIsType(decl: NimNode): seq[bool] =
  ## `Univ` binders specialize the generated Nim proc and do not occupy a
  ## direct runtime argument, even if their checked Pi quantity is nonzero.
  if decl.len <= 2 or decl[2].kind == nnkEmpty: return @[]
  for param in decl[2]:
    let typeHead = runtimeTypeHead(param[^2])
    let typeBinder = typeHead.kind in {nnkIdent, nnkSym} and
      cmpIgnoreStyle($typeHead, "Univ") == 0
    for _ in 0 ..< param.len - 2:
      result.add(typeBinder)

proc analyzeRuntimeDirectBoundaryPlan(globals: Globals, sourceName,
    directName: string, genericNames: seq[NimNode], reprTypes: seq[ReprType],
    sourceDecl, directProc: NimNode,
    q0Types: seq[Q0SlotPlan] = @[]): RuntimeDirectBoundaryPlan =
  ## Align a checked source telescope with an already registered direct
  ## entry. Pi quantities, not formal counts, decide which checked binders
  ## cross this host boundary.
  result.sourceName = sourceName
  result.directName = directName
  result.reprSignature = reprTypes
  result.q0Types = q0Types
  let checkedParams = sourceDecl[3]
  let directParams = directProc[3]
  let piValueSlots = runtimePiValueSlotsForDecl(globals, sourceName,
    genericNames, checkedParams)
  var sourceArgCount = 0
  if checkedParams.len > 1:
    for i in 1 ..< checkedParams.len:
      let checkedArg = checkedParams[i]
      if checkedArg.kind != nnkIdentDefs or checkedArg.len < 3:
        error("eponymBlock runtime plan for '" & sourceName &
          "': cannot analyze checked runtime argument declarations",
          sourceDecl)
      sourceArgCount += checkedArg.len - 2
  let sourceBinderCount = genericNames.len + sourceArgCount
  let genericTypeBinders = runtimeDeclGenericBinderIsType(sourceDecl)
  if not piValueSlots.prefixAligned or
      piValueSlots.slots.len < sourceBinderCount or
      (piValueSlots.aligned and
       piValueSlots.slots.len != sourceBinderCount):
    error("eponymBlock runtime plan for '" & sourceName &
      "': source binders do not align with checked Pi quantities",
      sourceDecl)

  var directArgs: seq[tuple[name: NimNode, reprType: NimNode]] = @[]
  if directParams.len > 1:
    for i in 1 ..< directParams.len:
      let p = directParams[i]
      if p.kind != nnkIdentDefs or p.len < 3:
        error("eponymBlock runtime plan for '" & sourceName &
          "': generated direct arguments are not a formal parameter list",
          sourceDecl)
      for j in 0 ..< p.len - 2:
        directArgs.add((p[j], p[^2]))

  var expectedDirectArgs = 0
  for slot in 0 ..< sourceBinderCount:
    if piValueSlots.slots[slot] and
        (slot >= genericNames.len or not genericTypeBinders[slot]):
      inc expectedDirectArgs
  if directArgs.len < expectedDirectArgs:
    error("eponymBlock runtime plan for '" & sourceName &
      "': checked runtime binders do not align with generated direct " &
      "arguments (generic=" & genericNames.mapIt($it).join(",") &
      ", expected=" & $expectedDirectArgs & ", generated=" &
      $directArgs.len & ")", directProc)
  if reprTypes.len != directArgs.len + 1:
    error("eponymBlock runtime plan for '" & sourceName &
      "': codegen representation descriptor does not match its direct " &
      "signature", sourceDecl)
  for i, directArg in directArgs:
    if not directHostTypeMatchesRepr(directArg.reprType, reprTypes[i]):
      error("eponymBlock runtime plan for '" & sourceName &
        "': generated direct argument disagrees with its recursive " &
        "representation descriptor", sourceDecl)
    if i >= expectedDirectArgs:
      # A checked function-valued result may be flattened into additional
      # direct Nim parameters. They are part of the recursive representation
      # ABI, but have no source declaration binder to align here.
      result.loweredResultArgs.add(reprTypes[i])
  if not nimTypeMatchesRepr(directParams[0], reprTypes[^1]):
    error("eponymBlock runtime plan for '" & sourceName &
      "': generated direct result disagrees with its recursive " &
      "representation descriptor", sourceDecl)

  var directArgIndex = 0
  var genericSlot = 0
  if sourceDecl[2].kind != nnkEmpty:
    for genericParam in sourceDecl[2]:
      for j in 0 ..< genericParam.len - 2:
        if piValueSlots.slots[genericSlot] and
            not genericTypeBinders[genericSlot]:
          let directArg = directArgs[directArgIndex]
          result.args.add(RuntimeDirectArgPlan(
            checkedType: genericParam[^2],
            sourcePath: binderName(genericParam[j]), hostName: directArg.name,
            hostType: directArg.reprType,
            representation: reprTypes[directArgIndex]))
          inc directArgIndex
        inc genericSlot
  for i in 1 ..< checkedParams.len:
    let checkedArg = checkedParams[i]
    for j in 0 ..< checkedArg.len - 2:
      let slot = genericSlot
      inc genericSlot
      if not piValueSlots.slots[slot]: continue
      let directArg = directArgs[directArgIndex]
      inc directArgIndex
      result.args.add(RuntimeDirectArgPlan(
        checkedType: checkedArg[^2], sourcePath: binderName(checkedArg[j]),
        hostName: directArg.name,
        hostType: directArg.reprType,
        representation: reprTypes[directArgIndex - 1]))
  result.checkedResultType = checkedParams[0]
  result.hostResultType = directParams[0]
  result.resultRepresentation = reprTypes[^1]

proc emitRuntimeDirectBoundaryGuards(plan: RuntimeDirectBoundaryPlan,
    directProc: NimNode, codecMappings: seq[HostRuntimeType],
    records: seq[HostRecord], applyGenericGuards: bool): NimNode =
  ## Consume a source-to-host plan to emit only the currently supported
  ## witness-backed scalar domain checks. The plan itself is independent of
  ## that emitter and preserves the recursive descriptor for future rules.
  result = copyTreePreservingSymbols(directProc)
  if not applyGenericGuards: return
  var guards = newStmtList()
  for arg in plan.args:
    if not hasExplicitGenericTypeWitness(arg.checkedType, codecMappings) or
        containsEponymPiType(arg.checkedType):
      continue
    let guard = runtimeDirectScalarDomainValidationExpr(arg.checkedType,
      arg.hostName, arg.hostType, codecMappings, records)
    if not guard.isNil: guards.add(guard)
  if hasExplicitGenericTypeWitness(plan.checkedResultType, codecMappings) and
      not containsEponymPiType(plan.checkedResultType):
    let resultSym = genSym(nskLet, "checkedGenericReprResult")
    let originalBody = copyTreePreservingSymbols(result[6])
    let resultGuard = runtimeDirectScalarDomainValidationExpr(
      plan.checkedResultType, resultSym, plan.hostResultType,
      codecMappings, records)
    guards.add(newLetStmt(resultSym,
      newTree(nnkBlockExpr, newEmptyNode(), originalBody)))
    if not resultGuard.isNil: guards.add(resultGuard)
    guards.add(resultSym)
    result[6] = guards
  elif guards.len > 0:
    guards.add(copyTreePreservingSymbols(result[6]))
    result[6] = guards

proc eponymBlockExpansion(body: NimNode, strictRuntime: bool): NimNode =
  ## Elaborate a block of Nim-syntax Eponym definitions (no """).
  ## Uses call syntax: proc f(x: Int): Int = ..., postulate(I, Univ),
  ## data(N, Univ): block.
  ## Quantity binders (Issue #28/#64): `ch {.linear.}` / `ch {.erased.}`
  ## in proc/data params emit `(1 ch : ...)` / `(0 ch : ...)` binders.
  ## Dependent Pi/Sigma types: Pi(x: A, y {.linear.}: B, C),
  ## Sig(x: A, B), Sig(A, B).
  ## `import "path.ep"` (Issue #131): Eponym-module import, resolved
  ## relative to the Nim file containing the eponymBlock call; makes prelude
  ## definitions (lib/*.ep) available without redefinition.
  ## `elim(name, Ty)` / `red(lhs, rhs)` (Issue #151): eliminator and
  ## computation-rule declarations, e.g. the Bool/Nat eliminators of smoke
  ## tests 07/08.
  ## `def(name, Ty):` with a block of `clause([pat, ...], rhs)` (Issue #151):
  ## clause-style definitions; constructor-application patterns are
  ## parenthesized automatically.
  ## `byTac(name)` (Issue #151): tactic term (`by refl`, smoke test 14).
  ## `x {.qvar(q).}` (Issue #151): quantity-variable binder `(q x : T)`.
  ## Runtime definitions in every eponymBlock require representation
  ## code and direct typed wrappers; unsupported paths fail at expansion.
  ## `requireCompiled()` remains as a redundant compatibility marker.
  ## Nim-safe name mapping: `vecnil` -> `nil` (`nil` is a Nim keyword,
  ## so embedded code spells the constructor `vecnil`). `unitv`,
  ## `unitTy`, and `emptyTy` are spelled as-is (single syntax).
  ## Generates callable fixed-arity wrappers for primitive Int/Nat and
  ## explicitly mapped opaque postulated types. Unsupported legacy shapes
  ## retain the varargs[int] compatibility wrapper.
  let baseDir = callerDir(body)
  # Issue #478: sheds are rewritten to placeholders before conversion, so
  # eponymBlock accepts shed markers. For
  # shed-free blocks this walk is a no-op.
  var sheds: seq[ShedInfo] = @[]
  let draftNodes = rewriteSheds(body, sheds)
  # Issue #490: runtime code must always use the representation-compiled
  # backend. Keep the marker accepted as a source-compatible no-op while
  # making its former strict behavior the default for every block.
  var requireCompiled = strictRuntime
  for st in body:
    if st.kind == nnkCall and st.len == 1 and st[0].kind == nnkIdent and
        $st[0] == "requireCompiled":
      requireCompiled = true
  var compileTimeOnlyNames = initHashSet[string]()
  for st in body:
    if st.kind == nnkCall and st.len == 2 and st[0].kind == nnkIdent and
        $st[0] == "compileTimeOnly":
      let name = $st[1]
      if name in compileTimeOnlyNames:
        error("duplicate compileTimeOnly request for '" & name & "'", st)
      compileTimeOnlyNames.incl(name)
  var sourceLineMap: seq[DiagnosticSourceLoc]
  var hasEponymImport = false
  for st in body:
    if st.kind == nnkImportStmt:
      hasEponymImport = true
      break
  var src = if hasEponymImport:
    blockToEponym(body, baseDir)
  else:
    blockToEponymInternal(body, baseDir, sourceLineMap, true)
  # Issue #478: placeholders become `_` holes (recording generated-source
  # positions for shed↔hole matching).
  resolveShedPlaceholders(src, sheds)
  var runtimeValueNames = initHashSet[string]()
  for st in body:
    if st.kind == nnkCall and st.len == 2 and st[0].kind == nnkIdent and
        $st[0] == "runtimeValue":
      let name = $st[1]
      if name in runtimeValueNames:
        error("duplicate runtimeValue request for '" & name & "'", st)
      runtimeValueNames.incl(name)
  if requireCompiled and runtimeValueNames.len > 0:
    error("eponymBlock requireCompiled does not emit runtimeValue wrappers",
      body)
  # Issue #131: imports resolve relative to the calling Nim file's dir.
  var defs: seq[ElabDef]
  var allDefs: seq[ElabDef]
  var checkedGlobals: Globals
  var ms: MetaStore
  var supply: Supply
  var elabErrMsg = ""
  var elabErrLoc = noLoc
  # Issue #519: collect host-bound postulate names before elaboration so
  # the elaborator can warn when one appears inside an erased (quantity-0)
  # argument. (Was computed after elaboration; validating bindings first
  # only changes which user error is reported first when a block has both
  # a malformed binding and an elaboration error.)
  var bindings = hostPostulateBindings(body)
  var hostPostulateNames = initHashSet[string]()
  for binding in bindings:
    hostPostulateNames.incl(binding.postulateName)
  try:
    let checked = elabCheckDirStateAllHoles(src, baseDir,
      hostPostulates = hostPostulateNames)
    defs = checked.defs
    allDefs = checked.allDefs
    checkedGlobals = checked.globals
    ms = checked.ms
    supply = checked.supply
    elabErrMsg = checked.errMsg
    elabErrLoc = checked.errLoc
  except ParseError as e:
    let detail = if hasEponymImport: e.msg else:
      sourceMappedDiagnostic(e.msg, e.loc, sourceLineMap)
    error("eponymBlock parse error: " & detail, body)

  # Preserve the host annotation on the checked definition.  This is done
  # after elaboration, so the marker cannot affect name resolution, conversion
  # or kernel checking.  It also intentionally only scans declarations in this
  # block: imported/unrelated definitions are not made staging roots.
  # Issue #524: the pre-#524 `{.runtimeType.}` pragma spelling is a hard
  # error with a migration hint, not a silent no-op.
  var stagedTypeNames = initHashSet[string]()
  var boundaryPreviewNames = initHashSet[string]()
  for st in body:
    if st.kind == nnkProcDef:
      if hasOldRuntimeTypePragma(st):
        error("the {.runtimeType.} staging pragma was renamed to {.stagedType.} " &
          "(issue #524); the runtimeType(EponymType, NimType) representation " &
          "mapping is unchanged", st[4])
      if hasStagedTypePragma(st):
        stagedTypeNames.incl($st[0])
      if st[4].kind == nnkPragma:
        for pragma in st[4]:
          if pragma.kind in {nnkIdent, nnkSym} and $pragma == "boundaryPreview":
            boundaryPreviewNames.incl($st[0])
  for i in 0 ..< defs.len:
    if defs[i].name in stagedTypeNames:
      defs[i].stagedType = true
  for i in 0 ..< allDefs.len:
    if allDefs[i].name in stagedTypeNames:
      allDefs[i].stagedType = true

  # Issue #478: shed matching, macro-time draft filling, sidecar.
  # On elaboration failure the sidecar is written before the error (as
  # as before) so the editor can show brown; on success the sidecar
  # reflects filled (white) vs still-open (yellow) sheds.
  # Issue #478: always resolved, so a shed-free expansion can clear a
  # stale sidecar (see clearStaleSidecar below).
  let nimFile = callerFileOf(body)
  if sheds.len > 0:
    for i in 0 ..< sheds.len:
      sheds[i].genSrc = src
    # Issue #505: quantity-first elaboration elaborates a telescope `_`
    # twice (body Lam domain, then type Pi domain), leaving a stale hole
    # solved to the live one at the same source position. Prefer the hole
    # whose meta survives in the elaborated defs, so use-gating sees the
    # shed instead of missing it.
    var liveMetas = initHashSet[int]()
    for d in defs:
      collectTermMetaIds(d.tmTm, liveMetas)
      collectTermMetaIds(d.tyTm, liveMetas)
    for i in 0 ..< sheds.len:
      var best = -1
      # Prefer exact (line, col) matches; fall back to line-only.
      for useCol in [true, false]:
        if best >= 0: break
        if useCol and sheds[i].holeCol <= 0: continue
        for j in 0 ..< ms.holes.len:
          if ms.holes[j].holeLoc.line != sheds[i].holeLine: continue
          if useCol and ms.holes[j].holeLoc.col != sheds[i].holeCol: continue
          if best < 0:
            best = j
          elif ms.holes[j].holeTerm.metaId in liveMetas and
               ms.holes[best].holeTerm.metaId notin liveMetas:
            best = j
      if best >= 0:
        sheds[i].holeIdx = best
        let (g, c, pi) = shedGoalAndCtx(ms, ms.holes[best])
        sheds[i].goal = g
        sheds[i].ctx = c
        sheds[i].goalPi = pi
  if elabErrMsg != "":
    if sheds.len > 0:
      assignShedStatuses(sheds, elabErrMsg)
      writeShedSidecar(nimFile, sheds, elabErrMsg)
    let detail = if hasEponymImport: elabErrMsg else:
      sourceMappedDiagnostic(elabErrMsg, elabErrLoc, sourceLineMap)
    let plainMsg = "eponymBlock elaboration error: " & detail
    # Issue #511: an unbound Eponym name may nevertheless resolve as a Nim
    # identifier at the call site. Probe that scope in emitted code: bindSym
    # here would resolve in this macro's definition scope instead.
    let unboundMarker = "unbound variable '"
    let unboundStart = elabErrMsg.find(unboundMarker)
    if unboundStart >= 0:
      let nameStart = unboundStart + unboundMarker.len
      let nameEnd = elabErrMsg.find('\'', nameStart)
      if nameEnd >= nameStart and nameEnd + 1 == elabErrMsg.len:
        let unboundName = elabErrMsg[nameStart ..< nameEnd]
        let hostMsg = plainMsg & "\n" &
          "note: '" & unboundName & "' resolves as a host Nim identifier, " &
          "but eponymBlock bodies are\n" &
          "Eponym terms, not Nim code: host identifiers are not in scope " &
          "inside the block. To call host code, declare a postulate for it " &
          "and bind it to the Nim procedure, e.g.\n" &
          "  postulate(hostOp, Int -> Int)\n" &
          "  bindPostulate(hostOp, " & unboundName & ", Int, Int)"
        let errorPragma = proc(msg: string): NimNode =
          newTree(nnkPragma,
            newTree(nnkExprColonExpr, ident"error", newLit(msg)))
        let probe = newTree(nnkStaticStmt,
          newStmtList(newTree(nnkWhenStmt,
            newTree(nnkElifBranch,
              newCall(ident"compiles", newIdentNode(unboundName)),
              newStmtList(errorPragma(hostMsg))),
            newTree(nnkElse, newStmtList(errorPragma(plainMsg))))))
        copyLineInfo(probe, body)
        return probe
    error(plainMsg, body)
  # Issue #519: surface erased-argument host-boundary warnings loudly as
  # compiler warnings (elaboration succeeded; these are not errors).
  # Unlike ElabError text, warning messages carry no "line L, col C: "
  # prefix (the Loc travels separately), so sourceMappedDiagnostic's
  # prefix-stripping would eat the message's first clause — map the
  # location directly instead.
  for w in ms.elabWarnings:
    var detail = w.msg
    if not hasEponymImport and w.loc.line > 0 and
        w.loc.line <= sourceLineMap.len:
      let sl = sourceLineMap[w.loc.line - 1]
      if sl.filename.len > 0 and sl.line > 0:
        detail = sl.filename & "(" & $sl.line & ", " & $sl.column &
          "): " & w.msg
    warning("eponymBlock: " & detail, body)
  for requested in compileTimeOnlyNames:
    if not defs.anyIt(it.name == requested):
      error("compileTimeOnly names no checked definition: " & requested,
        body)
  for requested in compileTimeOnlyNames:
    if not defs.anyIt(it.name == requested):
      error("compileTimeOnly names no checked definition: " & requested,
        body)
  # Issue #478: fill shed drafts at macro time. Each draft is converted
  # to Eponym source, parsed, checked against its hole's goal in the
  # hole's context, and unified with the hole meta. A draft that fails
  # any step leaves its hole open; the containing def is gated with the
  # draft error as its reason. Converter failures gate too (strict=false
  # turns them into ValueErrors) — a scratch draft may be nonsense, and
  # that must not fail the whole block.
  var draftErrors = initTable[string, string]()
  var filledMetaIds = initHashSet[int]()
  var filledShedIdx = initHashSet[int]()
  # Issue #478: filled drafts, for the runtime-wrapper source (filledSrc)
  # and for knot-tying. extBeforeFill mirrors the elaborator's
  # extDischarges branch choice when promoting a filled def.
  var filledSplices: seq[tuple[line, col: int, text: string]] = @[]
  let extBeforeFill = ms.extDischarges
  for i in 0 ..< sheds.len:
    if draftNodes[i].isNil: continue
    if sheds[i].holeIdx < 0: continue
    let h = ms.holes[sheds[i].holeIdx]
    try:
      let draftSrc = nimExprToEponym(draftNodes[i], strict = false)
      let pre = parseTermStr(draftSrc)
      let state = semanticShedState(ms, h)
      let ctx = semanticContext(state)
      let checked = checkTermElab(pre, ctx, checkedGlobals, ms, supply,
                                  state.goal, h.holeAb)
      unify(ms, h.holeTerm, checked, h.holeLoc)
      filledMetaIds.incl(h.holeTerm.metaId)
      filledShedIdx.incl(i)
      filledSplices.add((sheds[i].holeLine, sheds[i].holeCol, draftSrc))
      sheds[i].holeIdx = -1  # filled: no open hole remains
    except CatchableError as e:
      # Only expected draft failures gate the shed; anything else
      # (a Defect, i.e. an implementation bug) propagates.
      if e of ElabError or e of ParseError or e of UnifyError or
          e of ValueError:
        draftErrors[sheds[i].name] = e.msg
      else:
        raise e
  # Re-zonk def terms AND types so filled holes read as their draft
  # terms downstream (codegen, wrappers, gating). A filled type-position
  # shed lives in tyTm, not tmTm: without the tyTm zonk the solved meta
  # lingers there and the def gates as "unresolved hole". Imported defs
  # cannot mention this block's metas, so only block defs are replaced
  # in allDefs.
  var defsWithFilled = initHashSet[string]()
  var preZonkMetasByDef = initTable[string, HashSet[int]]()
  for d in defs:
    var mids: HashSet[int]
    collectTermMetaIds(d.tmTm, mids)
    collectTermMetaIds(d.tyTm, mids)  # a filled type-position shed counts too
    preZonkMetasByDef[d.name] = mids
    for fid in filledMetaIds:
      if fid in mids:
        defsWithFilled.incl(d.name)
        break
  for d in defs.mitems:
    d.tmTm = zonk(ms, d.tmTm)
    d.tyTm = zonk(ms, d.tyTm)
  # Issue #478: a filled TYPE-position shed also leaves its placeholder
  # ident in the declaration AST, which the wrapper loop reads for the
  # signature — without substitution it reports "no runtime codec for
  # '__eponym_shed_N__'". Replace filled placeholders with the draft
  # nodes. Term-position placeholders are inert (the body is never
  # re-converted after filling), so substitute uniformly.
  if filledShedIdx.len > 0:
    var filledDrafts = initTable[string, NimNode]()
    for i in filledShedIdx:
      filledDrafts[shedPlaceholder(i)] = draftNodes[i]
    proc substPlaceholders(n: NimNode) =
      for i in 0 ..< n.len:
        if n[i].kind == nnkIdent and n[i].strVal in filledDrafts:
          n[i] = copyNimTree(filledDrafts[n[i].strVal])
        else:
          substPlaceholders(n[i])
    substPlaceholders(body)
  var filledByName = initTable[string, ElabDef]()
  for d in defs: filledByName[d.name] = d
  for d in allDefs.mitems:
    if d.name in filledByName: d = filledByName[d.name]
  # A filled def must still satisfy usage checking strictly: the
  # hole-tolerant pass hid uses through the hole, so a draft that
  # duplicates a linear variable (or otherwise violates usage) surfaces
  # only now. Such a def is force-gated with the usage error; the solved
  # meta lingers but the def is never compiled or normally wrapped.
  # Only filled defs are re-checked: every other def already passed
  # strict usage checking during elaboration (tolerant mode excuses
  # holes alone, never other violations).
  var forceGated = initTable[string, string]()
  var unfilledShedMetas = initTable[int, string]()
  for s in sheds:
    if s.holeIdx >= 0 and s.holeIdx < ms.holes.len:
      unfilledShedMetas[ms.holes[s.holeIdx].holeTerm.metaId] = s.name
  # An unfilled type-position hole can be solved indirectly while checking
  # its containing definition (for example, the return expression may
  # determine the missing result type). The source still contains an open
  # shed, so retain the use gate even after zonking removes that meta.
  for d in defs:
    var zonkedMetas: HashSet[int]
    collectTermMetaIds(d.tmTm, zonkedMetas)
    collectTermMetaIds(d.tyTm, zonkedMetas)
    for mid in preZonkMetasByDef.getOrDefault(d.name):
      if mid in unfilledShedMetas and mid notin zonkedMetas:
        forceGated[d.name] = "shed '" & unfilledShedMetas[mid] &
          "' is incomplete"
        break
  for d in defs:
    if d.name notin defsWithFilled: continue
    try:
      checkUsage(d.tmTm, allowOpenHoles = false)
    except UsageError as e:
      forceGated[d.name] = "usage error after filling shed draft: " & e.msg
  # Issue #478: tie the knot for fully filled defs. Hole-tolerant
  # elaboration registers a hole def postulate-style (refIsDefn=false,
  # no value) when its type is meta-free, or not at all when its type
  # mentions a hole — so codegen would classify a filled def as a
  # postulate and crash assigning its compiled proc. Promote a fully
  # filled def to a real definition, mirroring elabDefDecl step 3: the
  # kernel re-check (or eval, when a domain handler discharged a goal
  # during filling, exactly the elaborator's branch choice). A def
  # that still mentions an open hole, or whose re-check fails, is left
  # unpromoted and stays gated. For a def already in globals the
  # postulate ref is mutated in place, so references elaborated while
  # it was a postulate (same refId) see the filled value; a def that
  # was never registered has no referrers, so fresh registration with
  # a nil peg is safe (its peg is only read for callers).
  for d in defs:
    if d.name notin defsWithFilled: continue
    if d.name in forceGated: continue
    var rem: HashSet[int]
    collectTermMetaIds(d.tmTm, rem)
    collectTermMetaIds(d.tyTm, rem)
    if rem.len > 0: continue
    # A registered def's entry is a postulate ref (tR); anything else
    # (nil, non-ref) falls through to fresh registration below rather
    # than crashing the compiler on a variant-field access.
    let hasPostulateEntry = d.name in checkedGlobals and
      not checkedGlobals[d.name].tm.isNil and
      checkedGlobals[d.name].tm.kind == tR
    try:
      let tyV =
        if hasPostulateEntry:
          checkedGlobals[d.name].tm.refTyp
        else:
          check(supply, vStar(), d.tyTm, qtySubsumption = true)
      let tmV =
        if ms.extDischarges != extBeforeFill:
          eval(d.tmTm, @[])
        else:
          check(supply, tyV, d.tmTm, qtySubsumption = true)
      if hasPostulateEntry:
        let rNode = checkedGlobals[d.name].tm
        rNode.refIsDefn = true
        rNode.refVal = tmV
      else:
        let dtm = newDefRef(supply, tyV, tmV)
        checkedGlobals[d.name] = GEntry(tm: dtm, ty: d.tyTm, peg: nil)
        ms.refNames[dtm.refId] = d.name
    except ValueError as e:
      forceGated[d.name] =
        "kernel re-check after filling shed draft failed: " &
        sanitizeKernelMsg(e.msg)
  # Issue #478: filled source for runtime wrappers. A filled def that
  # misses codegen still runs through the interpreter path, which
  # re-elaborates the wrapper's source at runtime — with the holey
  # source that re-elaboration would see the hole again and crash.
  # Splice each filled draft's Eponym text, parenthesized, at its
  # hole position, last-to-first so earlier offsets stay valid. A
  # position that does not land on '_' is an internal inconsistency
  # and fails the block loudly rather than emitting broken wrappers.
  # filledSrc feeds wrappers only: codegen keeps the holey src (it
  # never evaluates hole defs) and the sidecar keeps holey genSrc
  # (the LSP matches holes by position in it).
  var filledSrc = ""
  if filledSplices.len > 0:
    filledSrc = src
    var splices = filledSplices
    splices.sort(proc(a, b: tuple[line, col: int, text: string]): int =
      if a.line != b.line: cmp(a.line, b.line)
      elif a.col != b.col: cmp(a.col, b.col)
      else: 0)
    for k in countdown(splices.high, 0):
      let s = splices[k]
      let off = lineColOffset(filledSrc, s.line, s.col)
      if off < 0 or off >= filledSrc.len or filledSrc[off] != '_':
        error("eponymBlock internal error: filled shed at line " & $s.line &
          ", col " & $s.col & " does not land on a hole in the generated source",
          body)
      let tail = if off + 1 < filledSrc.len: filledSrc[off + 1 .. ^1] else: ""
      filledSrc = filledSrc[0 ..< off] & "(" & s.text & ")" & tail
  if sheds.len > 0:
    assignShedStatuses(sheds, "")
    writeShedSidecar(nimFile, sheds)
  else:
    # No sheds in this block: clear a stale sidecar from a previous
    # compilation (e.g. all sheds filled), but write nothing when no
    # stale sidecar exists, so shed-free files stay sidecar-free.
    clearStaleSidecar(nimFile)

  for requested in runtimeValueNames:
    var found = false
    for d in allDefs:
      if d.name == requested: found = true
    if not found:
      error("runtimeValue names no checked definition: " & requested, body)
    var declaration: NimNode = nil
    for st in body:
      if st.kind == nnkProcDef and $st[0] == requested:
        declaration = st
        break
    if declaration.isNil:
      continue # Imported checked definitions use the raw Value ABI.
    if declaration[3].len == 0 or declaration[3][0].kind == nnkEmpty:
      error("runtimeValue requires a checked definition with a result: " &
        requested, body)
    for i in 1 ..< declaration[3].len:
      if declaration[3][i].kind != nnkIdentDefs:
        error("runtimeValue supports ordinary fixed-arity parameters: " & requested,
          declaration)

  for binding in bindings.mitems:
    if binding.pairResult and binding.pairResultType.isNil and
        binding.postulateName in checkedGlobals:
      let checkedShape = runtimeTermTypeAfterArgs(
        checkedGlobals[binding.postulateName].ty, binding.pairArgCount,
        checkedGlobals)
      if not checkedShape.resultType.isNil:
        binding.pairResultType = checkedShape.resultType
        binding.pairResultArgNames = checkedShape.argNames
  for binding in bindings:
    if not bindingIsReferenced(body, binding.postulateName, allDefs,
                               checkedGlobals):
      error("eponymBlock binding error: binding for postulate '" &
        binding.postulateName & "' is unused by every proc body", body)
  var emittedDerivedCodecs: seq[NimNode] = @[]
  var runtimeTypes = hostRuntimeTypes(body, checkedGlobals,
                                      emittedDerivedCodecs, nimFile)
  # Issue #581 Gate 3: automatic structural witness derivation --
  # compose generic-carrier witnesses from unambiguous registered
  # leaves so structural host instantiations validate and convert
  # like a manual `runtimeTypeWitness` declaration. Explicit
  # declarations win; ambiguous carriers derive nothing.
  runtimeTypes.add(deriveStructuralWitnesses(runtimeTypes))
  let trustedRuntimeRecords = trustedRuntimeRecordNames(body)
  # Issue #401: a `runtimeType` mapping for a trusted record carries a
  # codec with boundary semantics (dependent-index checks); it must not
  # become an opaque identity representation in the repr tier.
  for i in 0 ..< runtimeTypes.len:
    if runtimeTypes[i].eponymName in trustedRuntimeRecords:
      runtimeTypes[i].hasRecordCodec = true
  var records = hostRecords(body, trustedRuntimeRecords)
  # Issue #805 Gate 1 row 3: record each mapped record field's host
  # carrier from its plan node, once, so admission, diagnostics, and
  # the Value codec read the recorded carrier instead of re-spelling
  # the field by walking its surface type -- the walk spelled the
  # typed-wrapper surface (`bool` for a Bool-as-int field whose host
  # object field is `int`), which generated ill-typed codec
  # conversions. Records with no structural plan keep nil and the
  # bounded surface-walk fallback.
  block:
    let recordCtx = buildCodegenCtx(checkedGlobals, baseDir, src,
      runtimeTypes)
    for record in records.mitems:
      if record.isVariant or record.name notin checkedGlobals:
        continue
      let entry = checkedGlobals[record.name]
      if entry.tm.isNil: continue
      let fieldHostTypes = recordFieldHostTypes(recordCtx, entry.tm)
      if fieldHostTypes.len != record.fields.len: continue
      var namesMatch = true
      for i, field in record.fields:
        if fieldHostTypes[i].name != field.name:
          namesMatch = false
      if not namesMatch: continue
      for i, field in record.fields.mpairs:
        field.hostType = fieldHostTypes[i].hostType
  # Issue #805: binder classification is computed once per (definition,
  # flags) and recorded here; wrapper/boundary sites read the record.
  let binderCache = BinderClassificationCache(entries: @[])

  # Issue #499 phase 3: residualize marked definitions as an independent
  # artifact. The ordinary wrapper/codegen path below remains responsible
  # for the checked definition itself; this is the evaluator-free descriptor
  # entry point for runtime consumers.
  var stagedResiduals: seq[NimNode] = @[]
  for d in defs:
    if not d.stagedType: continue
    var declaration: NimNode = nil
    for st in body:
      if st.kind == nnkProcDef and $st[0] == d.name:
        declaration = st
        break
    if declaration.isNil:
      error("eponymBlock stagedType: no Nim declaration for '" & d.name & "'",
        body)
    var params: seq[(NimNode, NimNode)] = @[]
    let formal = declaration[3]
    for i in 1 ..< formal.len:
      let binder = formal[i]
      if binder.kind != nnkIdentDefs:
        error("eponymBlock stagedType: unsupported binder in '" & d.name & "'",
          declaration)
      let hostType = runtimeNimType(binder[^2], runtimeTypes, records)
      if hostType.isNil:
        error("eponymBlock stagedType '" & d.name & "': cannot determine " &
          "host type for parameter '" & $binder[0] & "'", binder)
      for j in 0 ..< binder.len - 2:
        params.add((ident(binderName(binder[j])), copyNimTree(hostType)))
    try:
      let staged = stageFamily(d.tmTm, checkedGlobals, d.name, params, d.loc,
        d.name & "StagedType")
      # stageFamily also returns a call for macro-local tests; production
      # wiring needs only the declaration so consumers call it directly.
      stagedResiduals.add(staged[0])
    except StagedInjectError as e:
      error("eponymBlock stagedType staging error: " & e.msg, declaration)

  for requested in trustedRuntimeRecords:
    let recordIndex = findHostRecord(records, requested)
    if recordIndex < 0 or records[recordIndex].isVariant:
      error("runtimeRecordTrusted names no record: " & requested, body)
    var hasRuntimeMapping = false
    for mapping in runtimeTypes:
      if mapping.eponymName == requested and not mapping.isRuntimeVector and
          not mapping.isRuntimeList and not mapping.isRuntimeOption and
          not mapping.isRuntimeCodec:
        hasRuntimeMapping = true
    if not hasRuntimeMapping:
      error("runtimeRecordTrusted requires runtimeType(" & requested & ", NimType)",
        body)
  let trustedRuntimePairs = trustedRuntimePairNames(body)
  for requested in trustedRuntimePairs:
    var found = false
    for d in defs:
      if d.name == requested: found = true
    if not found:
      error("runtimePairTrusted names no checked definition: " & requested,
        body)
    var declaration: NimNode = nil
    for st in body:
      if st.kind == nnkProcDef and $st[0] == requested:
        declaration = st
        break
    if declaration.isNil:
      error("runtimePairTrusted requires a Nim declaration for: " & requested,
        body)
  var usesBoolCodec = false
  for st in body:
    if st.kind == nnkProcDef and mentionsName(st[3], "Bool"):
      usesBoolCodec = true
  if usesBoolCodec:
    try:
      validateHostBoolCodec(checkedGlobals)
    except ValueError as e:
      error("eponymBlock runtimeType error: " & e.msg, body)
  for mapping in runtimeTypes:
    if mapping.isRuntimeTypeWitness: continue
    try:
      if mapping.isRuntimeVector:
        validateHostVectorCodec(checkedGlobals, mapping.eponymName)
      elif mapping.isRuntimeList:
        validateHostListCodec(checkedGlobals, mapping.eponymName)
      elif mapping.isRuntimeOption:
        validateHostOptionCodec(checkedGlobals, mapping.eponymName)
      elif mapping.isRuntimeVariant:
        let constructors = runtimeVariantConstructorNames(checkedGlobals,
          mapping.eponymName)
        validateRuntimeVariantConstructors(checkedGlobals,
          mapping.eponymName, constructors)
      elif mapping.isRuntimeCExpr:
        let shape = runtimeCExprShape(checkedGlobals,
          mapping.eponymName, mapping.runtimeCExprFamilyName)
        if shape.logSumConstructorName !=
            mapping.runtimeCExprLogSumConstructorName or
            shape.addConstructorName != mapping.runtimeCExprAddConstructorName or
            shape.constantConstructorName !=
              mapping.runtimeCExprConstantConstructorName or
            shape.scaleConstructorName != mapping.runtimeCExprScaleConstructorName:
          raise newException(ValueError,
            "runtimeCExpr constructor mapping does not match " &
            mapping.eponymName)
      elif mapping.isRuntimeIndexedNat:
        if mapping.isRuntimeIndexedNatRecursive:
          validateRuntimeIndexedNatRecursiveShape(checkedGlobals,
            mapping.eponymName, mapping.runtimeIndexedNatRecursiveVarName,
            mapping.runtimeIndexedNatRecursiveDataName,
            mapping.runtimeIndexedNatRecursiveMinusName,
            mapping.runtimeIndexedNatRecursiveMatVecName)
        else:
          validateRuntimeIndexedNatShape(checkedGlobals, mapping.eponymName,
            mapping.runtimeConstructorName,
            mapping.runtimeFixedConstructorName)
      elif mapping.isRuntimeIndexedFamily:
        if mapping.isRuntimeIndexedFamilyGroup:
          let shape = runtimeIndexedFamilyGroupShape(checkedGlobals,
            mapping.runtimeIndexedFamilyMemberNames)
          if shape.members != mapping.runtimeIndexedFamilyMemberNames:
            raise newException(ValueError,
              "runtimeIndexedFamilyGroup member order changed")
        else:
          discard runtimeIndexedFamilyShape(checkedGlobals, mapping.eponymName)
      elif mapping.isRuntimeCodec:
        validateHostRuntimeCodecType(checkedGlobals, mapping.eponymName)
      else:
        let recordIndex = findHostRecord(records, mapping.eponymName)
        if recordIndex >= 0:
          let record = records[recordIndex]
          if record.isVariant and
              (record.hasDependentField or record.constructors.len == 0):
            raise newException(ValueError,
              "runtime enum codec for '" & mapping.eponymName &
              "' requires only nullary constructors returning the unindexed family")
        else:
          validateHostOpaqueType(checkedGlobals, mapping.eponymName)
    except ValueError as e:
      error("eponymBlock runtimeType error: " & e.msg, body)
  for binding in bindings:
    try:
      if binding.rawValue:
        discard validateHostValueNaryType(checkedGlobals,
                                          binding.postulateName)
        continue
      if binding.pairResult:
        let pairArgs = binding.eponymTypes[0 ..< binding.pairArgCount]
        let secondTypeName = binding.eponymTypes[binding.pairArgCount + 1]
        let secondTypeHasOpaqueRuntimeMapping =
          runtimeTypes.anyIt(it.eponymName == secondTypeName and
            not it.isRuntimeVector and not it.isRuntimeList and
            not it.isRuntimeOption and not it.isRuntimeVariant and
            not it.isRuntimeIndexedNat and
            not it.isRuntimeCodec and not it.hasRecordCodec)
        validateHostSigmaAdapterType(checkedGlobals,
          binding.postulateName, pairArgs,
          binding.eponymTypes[binding.pairArgCount],
          secondTypeName, binding.trustedPairIndex or
            secondTypeHasOpaqueRuntimeMapping)
        continue
      var usesCustomCodec = false
      for typeName in binding.eponymTypes:
        for mapping in runtimeTypes:
          if mapping.eponymName == typeName and mapping.isRuntimeCodec:
            usesCustomCodec = true
      if binding.eponymTypes.len >= 7 or usesCustomCodec:
        var adapterTypes = binding.eponymTypes
        if binding.eponymTypes.len == 1:
          adapterTypes = @[binding.eponymTypes[0], binding.eponymTypes[0]]
        validateHostMappedNaryType(checkedGlobals, binding.postulateName,
                                   adapterTypes)
        continue
      # A Pi-valued callback is validated from the checked postulate type;
      # its representation is a closure, not an opaque Eponym atom.
      if binding.eponymTypes.len == 2 and
          binding.postulateName in checkedGlobals:
        let entry = checkedGlobals[binding.postulateName]
        if not entry.ty.isNil and entry.ty.kind == tPi and
            not entry.ty.dom.isNil and entry.ty.dom.kind == tPi:
          continue
      case binding.eponymTypes.len
      of 0:
        validateHostIntUnaryType(checkedGlobals, binding.postulateName)
      of 1:
        if isOpaqueNullaryBinding(binding, checkedGlobals):
          discard validateHostOpaqueNullaryType(checkedGlobals,
            binding.postulateName, binding.eponymTypes[0])
        else:
          let required = validateHostOpaqueUnaryType(checkedGlobals,
                                                      binding.postulateName)
          if required != binding.eponymTypes[0]:
            raise newException(ValueError,
              "postulate '" & binding.postulateName & "' requires opaque Eponym type '" &
              required & "', not '" & binding.eponymTypes[0] & "'")
      of 2:
        if isCheckedIntType(checkedGlobals, binding.eponymTypes[0]) and
            isCheckedNatType(checkedGlobals, binding.eponymTypes[1]):
          validateHostIntToNatType(checkedGlobals, binding.postulateName)
        elif isCheckedNatType(checkedGlobals, binding.eponymTypes[1]):
          validateHostOpaqueNatUnaryType(checkedGlobals,
            binding.postulateName, binding.eponymTypes[0])
        else:
          validateHostOpaqueMapUnaryType(checkedGlobals,
            binding.postulateName, binding.eponymTypes[0],
            binding.eponymTypes[1])
      of 3:
        if isCheckedNatType(checkedGlobals, binding.eponymTypes[0]):
          validateHostNatOpaqueBinaryType(checkedGlobals,
            binding.postulateName, binding.eponymTypes[1],
            binding.eponymTypes[2])
        else:
          validateHostOpaqueBinaryType(checkedGlobals, binding.postulateName,
            binding.eponymTypes[0], binding.eponymTypes[1],
            binding.eponymTypes[2])
      of 4:
        validateHostOpaqueTernaryType(checkedGlobals, binding.postulateName,
          binding.eponymTypes[0], binding.eponymTypes[1],
          binding.eponymTypes[2], binding.eponymTypes[3])
      of 5:
        validateHostOpaqueQuaternaryType(checkedGlobals,
          binding.postulateName, binding.eponymTypes[0],
          binding.eponymTypes[1], binding.eponymTypes[2],
          binding.eponymTypes[3], binding.eponymTypes[4])
      of 6:
        validateHostOpaqueQuinaryType(checkedGlobals,
          binding.postulateName, binding.eponymTypes[0],
          binding.eponymTypes[1], binding.eponymTypes[2],
          binding.eponymTypes[3], binding.eponymTypes[4],
          binding.eponymTypes[5])
      else:
        let bindingForm = if binding.mutableArgs:
          "bindPostulateMutable" else: "bindPostulate"
        raise newException(ValueError,
          bindingForm & " supports Int -> Int, opaque T -> T, opaque T -> U, " &
          "opaque T -> Nat, Nat -> opaque T -> opaque U, opaque A -> B -> C, " &
          "opaque A -> B -> C -> D, opaque A -> B -> C -> D -> E, and " &
          "opaque A -> B -> C -> D -> E -> F")
    except ValueError as e:
      error("eponymBlock binding error: " & e.msg, body)

  when defined(eponymTrustReport):
    let trustLines = trustBoundaryReportLines(bindings, runtimeTypes,
      trustedRuntimePairs, trustedRuntimeRecords)
    echo "[eponym trust] block at " & lineInfoObj(body).filename & ":" &
      $lineInfoObj(body).line
    if trustLines.len == 0:
      echo "[eponym trust]   no explicit host runtime opt-ins"
    else:
      for trustLine in trustLines:
        echo "[eponym trust]   " & trustLine
    echo "[eponym trust]   QTT single-use applies inside checked Eponym terms; " &
      "Nim aliases around mapped references are outside that check"

  # Issue #329: compile eligible definitions to native Value procs, emitted
  # before the wrappers (callees before callers). Wrappers for compiled
  # definitions reroute their evaluation call to the compiled proc.
  # cgUserLines maps each def to its line in the calling file, so runtime
  # errors in compiled code report user source positions.
  let cgLocFile = lineInfoObj(body).filename
  var cgUserLines = initTable[string, int]()
  for d in defs:
    var userLine = lineInfoObj(body).line
    for st in body:
      if st.kind == nnkProcDef and $st[0] == d.name:
        userLine = lineInfoObj(st).line
        break
      if st.kind == nnkCall and st.len > 1 and st[0].kind == nnkIdent and
          $st[0] == "def" and st[1].kind == nnkIdent and $st[1] == d.name:
        userLine = lineInfoObj(st).line
        break
    cgUserLines[d.name] = userLine
  # Issue #401: split the requireCompiled closure into the runtime closure
  # (definitions whose code may execute, or which requireCompiled must
  # honestly reject) and compile-time-only definitions (type-level
  # computation, e.g. `Session`-valued protocol constructors referenced
  # only from type positions). The runtime closure seeds from local
  # definitions with representable types and follows runtime references
  # through erased bodies; the compile-time-only set is excluded from
  # compilation and wrapper generation alike.
  # Issue #478: gate incomplete defs (and their callers) before codegen:
  # a gated def's compiled proc must not exist for callers to reference.
  let (gatedNames, gatedReasons) = computeGated(defs, checkedGlobals, ms,
    sheds, draftErrors, forceGated)
  var compileTimeOnlyDefs = initTable[string, string]()
  var genericProbeSuccess = initHashSet[string]()
  var codegenDefs = if requireCompiled:
    let closureCtx = buildCodegenCtx(checkedGlobals, baseDir, src,
      runtimeTypes, allDefs)
    # Incomplete definitions stay available to editor tooling and produce
    # use-gated compile errors at the Nim boundary. They are excluded from
    # executable code generation, along with their callers, so no generated
    # program path can reach the interpreter through a shed.
    let runtimeSeeds = defs.filterIt(it.name notin gatedNames)
    let runtimeAllDefs = allDefs.filterIt(it.name notin gatedNames)
    var closure: tuple[runtimeDefs: seq[ElabDef],
                       compileTimeOnly: Table[string, string],
                       genericProbeSuccess: HashSet[string]]
    try:
      closure = classifyRuntimeClosure(closureCtx, runtimeSeeds,
        runtimeAllDefs, checkedGlobals, compileTimeOnlyNames)
    except CgUnsupported as e:
      error("eponymBlock requireCompiled: " & e.msg, body)
    compileTimeOnlyDefs = closure.compileTimeOnly
    genericProbeSuccess = closure.genericProbeSuccess
    closure.runtimeDefs
  else:
    defs.filterIt(it.name notin gatedNames)
  # A stagedType root is a type-level descriptor family. Its ordinary
  # definition has no value-tier host ABI; the residual proc above is the
  # independent runtime artifact. Exclude these roots from strict backend
  # compilation while retaining the normal wrapper loop's honest absence of
  # a callable value wrapper.
  for d in defs:
    if d.stagedType:
      compileTimeOnlyDefs[d.name] =
        "stagedType descriptor residual emitted separately"
  codegenDefs = codegenDefs.filterIt(it.name notin compileTimeOnlyDefs)
  # Issue #867: defined-function descriptor indices (`DFam (dbl n)`)
  # evaluate through the callee's compiled representation proc at
  # construction, boundary validation, eliminator matching, and the
  # Value codec. The callee may be mentioned nowhere else -- not in
  # any signature or body census -- so seed it (and its transitive
  # definition closure) into the compiled set from the descriptor
  # itself, ahead of the definitions that may construct or validate
  # the family.
  block:
    var descriptorCallees: seq[string] = @[]
    proc collectDescriptorCallees(expr: RuntimeNatIndexExpr) =
      case expr.kind
      of rnieCall:
        if expr.calleeName notin descriptorCallees:
          descriptorCallees.add(expr.calleeName)
        for arg in expr.callArgs:
          if not arg.isNil: collectDescriptorCallees(arg[])
      of rnieSuc, rnieNot:
        if not expr.operand.isNil: collectDescriptorCallees(expr.operand[])
      of rnieAdd, rnieMul, rnieMin:
        if not expr.left.isNil: collectDescriptorCallees(expr.left[])
        if not expr.right.isNil: collectDescriptorCallees(expr.right[])
      of rnieIf:
        if not expr.condition.isNil:
          collectDescriptorCallees(expr.condition[])
        if not expr.thenIndex.isNil:
          collectDescriptorCallees(expr.thenIndex[])
        if not expr.elseIndex.isNil:
          collectDescriptorCallees(expr.elseIndex[])
      of rnieElim:
        if not expr.elimZero.isNil:
          collectDescriptorCallees(expr.elimZero[])
        if not expr.elimStep.isNil:
          collectDescriptorCallees(expr.elimStep[])
        if not expr.elimScrut.isNil:
          collectDescriptorCallees(expr.elimScrut[])
        if not expr.elimLength.isNil:
          collectDescriptorCallees(expr.elimLength[])
      of rnieConstructor:
        for arg in expr.ctorArgs:
          if not arg.isNil: collectDescriptorCallees(arg[])
        if not expr.ctorLength.isNil:
          collectDescriptorCallees(expr.ctorLength[])
      of rnieArgument, rniePayloadArgument, rnieLiteral,
          rniePlaceholder:
        discard
    for mapping in runtimeTypes:
      if not mapping.isRuntimeIndexedFamily: continue
      for expr in mapping.runtimeIndexedFamilyResultIndices:
        collectDescriptorCallees(expr)
      for indices in mapping.runtimeIndexedFamilyRecursiveArgumentIndices:
        for expr in indices: collectDescriptorCallees(expr)
      for indices in mapping.runtimeIndexedFamilyVectorPayloadIndices:
        for expr in indices: collectDescriptorCallees(expr)
      for dims in mapping.runtimeIndexedFamilyMatrixPayloadIndices:
        for indices in dims:
          for expr in indices: collectDescriptorCallees(expr)
      for indices in mapping.runtimeIndexedFamilyExternalPayloadIndices:
        for expr in indices: collectDescriptorCallees(expr)
      for indices in mapping.runtimeIndexedFamilyHoPayloadIndices:
        for expr in indices: collectDescriptorCallees(expr)
      for indices in
          mapping.runtimeIndexedFamilyContainerPayloadIndices:
        for expr in indices: collectDescriptorCallees(expr)
      for indices in
          mapping.runtimeIndexedFamilyContainerPayloadVecLengths:
        for expr in indices: collectDescriptorCallees(expr)
      for payloads in
          mapping.runtimeIndexedFamilyContainerPayloadChainVecLengths:
        for vecLengths in payloads:
          for expr in vecLengths: collectDescriptorCallees(expr)
    if descriptorCallees.len > 0:
      var defsByName = initTable[string, ElabDef]()
      var defNameByRefId = initTable[int, string]()
      for d in allDefs:
        defsByName[d.name] = d
        if d.name in checkedGlobals and
            not checkedGlobals[d.name].tm.isNil and
            checkedGlobals[d.name].tm.kind == tR:
          defNameByRefId[checkedGlobals[d.name].tm.refId] = d.name
      var seededNames: seq[string] = @[]
      var pending = descriptorCallees
      while pending.len > 0:
        let name = pending.pop()
        if name in seededNames or name in gatedNames or
            name in compileTimeOnlyDefs or
            name in compileTimeOnlyNames:
          continue
        if name notin defsByName: continue
        seededNames.add(name)
        let d = defsByName[name]
        # Body references register unconditionally (`dbl`'s body
        # calls `add`, whose representation proc must exist);
        # signature references skip the index-language heads, whose
        # signature-only mentions are evaluated by checked host
        # helpers and whose bodies may be unrepresentable -- the
        # same split the runtime closure census makes.
        if not d.tmTm.isNil:
          for refId in collectReferencedRefIds(d.tmTm):
            if refId in defNameByRefId:
              pending.add(defNameByRefId[refId])
        if not d.tyTm.isNil:
          for refId in collectReferencedRefIds(d.tyTm):
            if refId in defNameByRefId:
              let depName = defNameByRefId[refId]
              if depName notin ["add", "mul", "natMin", "not",
                  "ifThenElse", "suc", "boolElim"]:
                pending.add(depName)
      var seededDefs: seq[ElabDef] = @[]
      for name in seededNames:
        if codegenDefs.allIt(it.name != name):
          seededDefs.add(defsByName[name])
      codegenDefs = seededDefs & codegenDefs
  # Issue #401: host-bound postulates whose types are fully within the
  # representation fragment get direct-call forwarders, so repr-tier
  # bodies never route postulate calls through the interpreter.
  var postulateReprs: seq[PostulateReprBinding] = @[]
  for binding in bindings:
    if binding.rawValue or binding.mutableArgs: continue
    let argCount = if binding.pairResult: binding.pairArgCount
                   else: binding.eponymTypes.len - 1
    postulateReprs.add(PostulateReprBinding(
      postulateName: binding.postulateName,
      implementation: binding.implementation, argCount: argCount))
  # Issue #409: per-instantiation typed adapters for bindPostulateValue.
  # Scan the compiled definitions for applications of rawValue-bound
  # postulates. Every application must instantiate the postulate's type
  # binders at statically known types (a type reference with a runtime
  # codec, or a primitive); anything else is a named error rather than a
  # silent Value-tier fallback. The collected instantiations drive the
  # typed-adapter emission in `compileBlockProcs` (slice 2): each distinct
  # instantiation gets a Nim proc calling the user's adapter directly.
  type PostulateInstantiation = object
    postulateName: string
    typeArgNames: seq[string]
    key: string
    implementation: NimNode
    procName: string
    reprProcName: string
  proc adapterProcName409(prefix, key: string, seqNum: int): string =
    ## Block-unique adapter proc name for an instantiation key.
    var sanitized = ""
    for c in key:
      sanitized.add(if c.isAlphaNumeric: c else: '_')
    if sanitized.endsWith("_"):
      sanitized = sanitized[0 ..< sanitized.len - 1]
    prefix & sanitized & "_" & $seqNum
  inc postulateAdapterBlockSeq409
  let adapterBlockSeq = postulateAdapterBlockSeq409
  # Issue #522: name this block's postulate forwarders. A forwarder bakes
  # the block's host implementation, so it is block-scoped: the first
  # block in the compilation to emit one for a postulate keeps the plain
  # name, later blocks disambiguate instead of colliding on it.
  for i in 0 ..< postulateReprs.len:
    postulateReprs[i].forwarderName =
      postulateForwarderName522(postulateReprs[i].postulateName,
                                adapterBlockSeq)
  var rawValueInstantiations: seq[PostulateInstantiation] = @[]
  var seenInstantiationKeys = initHashSet[string]()
  var refNames409 = initTable[int, string]()
  for gname, gentry in checkedGlobals:
    if not gentry.tm.isNil and gentry.tm.kind == tR:
      refNames409[gentry.tm.refId] = gname
  var rawValuePostulates = initTable[int, string]()
  var rawValueImpls = initTable[string, NimNode]()
  for binding in bindings:
    if not binding.rawValue: continue
    if binding.postulateName notin checkedGlobals: continue
    let pentry = checkedGlobals[binding.postulateName]
    if pentry.tm.isNil or pentry.tm.kind != tR: continue
    rawValuePostulates[pentry.tm.refId] = binding.postulateName
    rawValueImpls[binding.postulateName] = binding.implementation
  proc staticTypeArgKey409(term: Term): string =
    ## Canonical key for a postulate type argument, or "" when the
    ## argument is not statically known. Slice 1 covers type references
    ## (primitives and mapped families); applied type families report
    ## their own named reason at the call site below.
    if term.isNil: return ""
    case term.kind
    of tR:
      if term.refId in refNames409:
        let tname = refNames409[term.refId]
        if tname in ["Int", "Nat", "Bool"]: return tname
        for m in runtimeTypes:
          if m.eponymName == tname: return tname
      ""
    of tApp:
      "applied:" & $term.kind
    else: ""
  proc scanRawValueApps409(term: Term) =
    if term.isNil: return
    case term.kind
    of tApp:
      var head = term
      var args: seq[Term] = @[]
      while head.kind == tApp:
        args.add(head.arg)
        head = head.fn
      args.reverse()
      if head.kind == tR and head.refId in rawValuePostulates:
        let pname = rawValuePostulates[head.refId]
        let psig = checkedGlobals[pname].ty
        # Walk the Pi spine alongside the application args; the type
        # arguments are those in type-binder positions (domain is a
        # universe).
        var sig = psig
        var pos = 0
        var typeKeys: seq[string] = @[]
        var badArg = -1
        var appliedFamily = false
        while not sig.isNil and sig.kind == tPi and pos < args.len:
          if not sig.dom.isNil and sig.dom.kind == tType:
            if args[pos].kind == tApp:
              appliedFamily = true
              badArg = pos
              break
            let k = staticTypeArgKey409(args[pos])
            if k.len == 0:
              badArg = pos
              break
            typeKeys.add(k)
          sig = sig.scope.bdy
          inc pos
        if badArg >= 0:
          if appliedFamily:
            error("bindPostulateValue '" & pname &
              "' applied at an applied type family: issue #409 typed " &
              "adapters do not yet support type families applied to " &
              "arguments (e.g. Vec Int n); bind the monomorphic " &
              "instantiation with bindPostulate instead")
          error("bindPostulateValue '" & pname &
            "' applied at a non-static type: issue #409 typed adapters " &
            "require every type argument to be a statically known type " &
            "with a runtime codec (a type variable or stuck type cannot " &
            "be adapted)")
        # Any type binder left uninstantiated is likewise non-static.
        var remaining = sig
        var uninstantiated = false
        while not remaining.isNil and remaining.kind == tPi:
          if not remaining.dom.isNil and remaining.dom.kind == tType:
            uninstantiated = true
            break
          remaining = remaining.scope.bdy
        if uninstantiated:
          error("bindPostulateValue '" & pname &
            "' applied without instantiating every type binder: issue " &
            "#409 typed adapters require a statically known " &
            "instantiation at each call site")
        let key = pname & "@" & typeKeys.join(";")
        if key notin seenInstantiationKeys:
          seenInstantiationKeys.incl(key)
          rawValueInstantiations.add(PostulateInstantiation(
            postulateName: pname, typeArgNames: typeKeys, key: key,
            implementation: rawValueImpls[pname],
            procName: adapterProcName409("eponymTypedAdapter_", key,
              adapterBlockSeq),
            reprProcName: adapterProcName409("eponymReprAdapter_", key,
              adapterBlockSeq)))
      scanRawValueApps409(term.fn)
      scanRawValueApps409(term.arg)
    of tPi, tSi, tLam:
      scanRawValueApps409(term.dom)
      scanRawValueApps409(term.scope.bdy)
    of tPair:
      scanRawValueApps409(term.pFst)
      scanRawValueApps409(term.pSnd)
      scanRawValueApps409(term.pScope.bdy)
    of tFst, tSnd, tAbsurd:
      scanRawValueApps409(term.sub)
    of tLet:
      scanRawValueApps409(term.letVal)
      scanRawValueApps409(term.letTy)
      scanRawValueApps409(term.letScope.bdy)
    of tMeta:
      for item in term.metaSpine: scanRawValueApps409(item)
    else: discard
  for d in codegenDefs:
    scanRawValueApps409(d.tyTm)
    scanRawValueApps409(d.tmTm)
  if rawValueInstantiations.len > 0:
    echo "[eponym codegen] issue #409: rawValue postulate instantiations:"
    for inst in rawValueInstantiations:
      echo "[eponym codegen]   " & inst.postulateName & "[" &
        inst.typeArgNames.join(", ") & "] -> " & inst.procName
  var adapterSpecs: seq[RawValueAdapterSpec] = @[]
  for inst in rawValueInstantiations:
    adapterSpecs.add(RawValueAdapterSpec(postulateName: inst.postulateName,
      typeArgNames: inst.typeArgNames, key: inst.key,
      implementation: inst.implementation, procName: inst.procName,
      reprProcName: inst.reprProcName))
  var cgBlock = compileBlockProcs(codegenDefs, checkedGlobals, baseDir, src,
    cgLocFile, cgUserLines, runtimeTypes, postulateReprs, allDefs,
    adapterSpecs, crossBlockExports, withheldReprNames522,
    genericProbeSuccess)
  # Issue #805: register this block's compiled helpers for typed
  # index lowering (see indexHelperReprProcs). Reset per block so a
  # later block never lowers through a proc it did not compile or
  # reuse; cross-block reused helpers are in compiledRepr too.
  indexHelperReprProcs = initTable[string, string]()
  indexHelperKinds = initTable[string,
    tuple[argIsBool: seq[bool], resultIsBool: bool,
      spineKinds: seq[int]]]()
  indexHelperNativeBool = hasNativeBoolMapping(runtimeTypes)
  for helperName, reprProc in cgBlock.compiledRepr.pairs:
    indexHelperReprProcs[helperName] = reprProc
    if helperName in checkedGlobals and
        not checkedGlobals[helperName].tm.isNil:
      try:
        let callee = definedIndexFunction(checkedGlobals,
          checkedGlobals[helperName].tm, allowGeneric = true)
        if callee.name == helperName:
          indexHelperKinds[helperName] = (argIsBool: callee.argIsBool,
            resultIsBool: callee.resultIsBool,
            spineKinds: callee.spineKinds)
      except ValueError:
        discard

  # Issue #523: preview is a read-only diagnostic.  It is deliberately
  # emitted after the normal codegen decision, so it cannot affect emitted
  # code, tier selection, or whether the block succeeds.
  let dependencyGraph = buildDefinitionDependencyGraph(checkedGlobals, allDefs)
  for d in defs:
    if d.name notin boundaryPreviewNames: continue
    let entry = cgBlock.report.getOrDefault(d.name,
      CodegenReportEntry(tier: cgtInterpreter,
        reason: "definition was outside the generated runtime closure",
        slowPaths: @[]))
    var postulateTrust = initTable[string, string]()
    for binding in bindings:
      postulateTrust[binding.postulateName] = postulateTrustLine(binding)
    let trustLines = definitionTrustLinesWithGraph(d, checkedGlobals,
      dependencyGraph, declaredPostulateNames(body), postulateTrust, runtimeTypes,
      trustedRuntimePairs, trustedRuntimeRecords)
    echo boundaryPreviewReport(d, checkedGlobals, baseDir, src, runtimeTypes,
      entry.tier, entry.reason, allDefs, trustLines)

  # Issue #579: project the same signature/check/trust report into the
  # sidecar for editor hover. This uses the actual runtime mappings and
  # postulate bindings from this eponymBlock, unlike standalone `.ep` LSP
  # queries which cannot know their enclosing Nim host context.
  var definitionHovers: seq[DefinitionHoverInfo] = @[]
  for d in defs:
    let sourceLoc = checkedDefinitionSourceLoc(body, d.name)
    if sourceLoc.line <= 0: continue
    let entry = cgBlock.report.getOrDefault(d.name,
      CodegenReportEntry(tier: cgtInterpreter,
        reason: "definition was outside the generated runtime closure",
        slowPaths: @[]))
    var postulateTrust = initTable[string, string]()
    for binding in bindings:
      postulateTrust[binding.postulateName] = postulateTrustLine(binding)
    let trustLines = definitionTrustLinesWithGraph(d, checkedGlobals,
      dependencyGraph, declaredPostulateNames(body), postulateTrust, runtimeTypes,
      trustedRuntimePairs, trustedRuntimeRecords)
    let assumptions = reachablePostulateDependenciesWithGraph(d,
      checkedGlobals, dependencyGraph)
    var checkedReport = boundaryPreviewReport(d, checkedGlobals, baseDir, src,
      runtimeTypes, entry.tier, entry.reason, allDefs, trustLines)
    let compileTimeOnlyStatus =
      if d.name in compileTimeOnlyNames:
        "explicitly marked compileTimeOnly"
      elif d.name in compileTimeOnlyDefs:
        "compileTimeOnly (" & compileTimeOnlyDefs[d.name] & ")"
      else:
        "not marked compileTimeOnly"
    checkedReport.add("Checked status:\n  " & compileTimeOnlyStatus & "\n")
    checkedReport.add("Checked term assumptions (reachable postulates):\n")
    if assumptions.len == 0:
      checkedReport.add("  none\n")
    else:
      for assumption in assumptions:
        let sourceLoc = checkedPostulateSourceLoc(body, checkedGlobals,
          assumption)
        checkedReport.add("  " & assumption)
        if sourceLoc.len > 0:
          checkedReport.add(" (" & sourceLoc & ")")
        checkedReport.add("\n")
    checkedReport.add("These are assumptions used by the checked term; the " &
      "Trust section above describes host bindings and runtime mappings.\n")
    checkedReport.add("Local postulates include their Nim source line; " &
      "imported `.ep` postulates include file, line, and column when retained.\n")
    definitionHovers.add(DefinitionHoverInfo(name: d.name,
      nimLine: sourceLoc.line, nimCol: sourceLoc.col,
      report: checkedReport))
  var runtimeEntries: seq[RuntimeEntryBinding] = @[]
  for d in codegenDefs:
    let nimEntry = cgBlock.compiledRepr.getOrDefault(d.name)
    if nimEntry.len == 0: continue
    runtimeEntries.add(RuntimeEntryBinding(sourceFile: d.loc.source,
      checkedName: d.name, nimEntry: nimEntry))
  if definitionHovers.len > 0 or runtimeEntries.len > 0:
    writeShedSidecar(nimFile, sheds, "", definitionHovers, runtimeEntries)

  # Issue #408: publish this block's compiled import-origin definitions
  # into the cross-block registry for later blocks in this compilation.
  # The repr tier is exported only when the definition's transitive
  # runtime closure references no postulate bound in this block — otherwise
  # a reusing block would silently inherit this block's host
  # implementation. The value tier is unconditional: its convention is
  # uniform and postulate refs resolve through the *caller's* bindings,
  # exactly like the slow path it replaces.
  var boundPostulateNames = initHashSet[string]()
  for b in bindings: boundPostulateNames.incl(b.postulateName)
  for d in codegenDefs:
    if d.loc.source.len == 0 or d.loc.source.startsWith("<eponymBlock>"):
      continue
    let info = cgBlock.exportInfo.getOrDefault(d.name)
    if info.valueProc == "" and info.reprProc == "": continue
    var valueProc = info.valueProc
    var reprProc = info.reprProc
    var sigSummary = info.sigSummary
    # Under requireCompiled the macro filters non-repr procs out of the
    # emitted output (interpreter-freedom), so a compiled-but-unemitted
    # value proc must not be advertised to later blocks.
    if requireCompiled: valueProc = ""
    if reprProc != "":
      var hitsBound = false
      for p in info.postulatesUsed:
        if p in boundPostulateNames: hitsBound = true; break
      if hitsBound:
        # Issue #522: the proc is emitted but not shared — its
        # deterministic name is taken for the rest of this compilation,
        # so a later block compiling the same definition locally
        # disambiguates instead of colliding on it.
        withheldReprNames522.incl(reprProc)
        reprProc = ""
        sigSummary = ""
        var entry = cgBlock.report.getOrDefault(d.name)
        entry.reason &= "; repr tier not exported cross-block: transitive " &
          "closure references a postulate bound in this block"
        cgBlock.report[d.name] = entry
        when defined(eponymCodegenReport):
          echo "[eponym codegen] " & d.name &
            ": repr tier not exported cross-block — transitive closure " &
            "references a postulate bound in this block"
    if valueProc == "" and reprProc == "": continue
    crossBlockExports[info.origin & "\x00" & d.name] =
      CrossBlockExport(valueProc: valueProc, reprProc: reprProc,
                       sigSummary: sigSummary,
                       reprTypes: info.reprTypes,
                       q0Types: if reprProc != "": info.q0Types
                                else: @[],
                       # The private body entry travels only with an
                       # exported repr tier; a withheld repr (bound
                       # postulate closure) withholds the body too.
                       reprBodySymbol: if reprProc != "":
                                         info.reprBodySymbol
                                       else: nil,
                       reprSurfaceSymbol: if reprProc != "":
                                            info.reprSurfaceSymbol
                                          else: nil,
                       reprGenericArgs: if reprProc != "":
                                          info.reprGenericArgs
                                        else: @[],
                       reprBodyOnlyGeneric: reprProc != "" and
                         info.reprBodyOnlyGeneric)

  if requireCompiled:
    # Issue #518: name the real conceptual mistake when the failing
    # definition (transitively) uses a postulate that was never host-bound.
    # A Nim programmer may not realize the Eponym signature is only half
    # of the contract: somebody must supply the host implementation via
    # bindPostulate (or the value/mutable variants) before the definition
    # can be used at runtime.
    let declaredPostulates = declaredPostulateNames(body)
    var unboundPostulates = initHashSet[string]()
    var typeBoundNames = initHashSet[string]()
    for rt in runtimeTypes:
      typeBoundNames.incl(rt.eponymName)
    for p in declaredPostulates:
      # A postulate bound via bindPostulate* has its host procedure;
      # a type postulate with a runtimeType mapping has its host
      # representation. Only term postulates with neither are "unbound".
      if p in boundPostulateNames or p in typeBoundNames: continue
      # A postulate whose type is Univ (or a Pi ending in Univ) is a TYPE
      # postulate: its missing half is a runtimeType mapping, not a host
      # procedure — the generic message (not the bindPostulate advice)
      # applies there.
      if p in checkedGlobals:
        var pty = checkedGlobals[p].ty
        while not pty.isNil and pty.kind == tPi:
          pty = pty.scope.bdy
        if not pty.isNil and pty.kind == tType:
          continue
      unboundPostulates.incl(p)
    for d in codegenDefs:
      let codegen = cgBlock.report.getOrDefault(d.name)
      if d.name in cgBlock.specializedGenericFallback:
        # Imported generic helper whose standalone emission failed
        # in this block: checked call sites specialize it (#581),
        # so the block still compiles strictly.
        continue
      if d.name notin cgBlock.compiledRepr:
        let roots = unboundPostulateRoots(d.name, unboundPostulates,
          allDefs, checkedGlobals)
        if roots.len > 0:
          let plural = roots.len > 1
          let plist = roots.mapIt("'" & it & "'").join(", ")
          let usedHow = if unboundDirectly(d.name, roots, allDefs,
            checkedGlobals): "uses" else: "transitively uses"
          error("eponymBlock: definition '" & d.name &
            "' cannot be compiled because it " & usedHow & " postulate " &
            plist & ", which ha" & (if plural: "ve" else: "s") &
            " no host implementation. A postulate is only half of the contract: " &
            "its Eponym signature must be paired with a host procedure in the same " &
            "block — e.g. bindPostulate(" & roots[0] &
            ", hostProc[, EponymType...]), bindPostulateValue(" & roots[0] &
            ", hostValue), or bindPostulateMutable(" & roots[0] &
            ", hostProc, EponymArg, EponymResult) — before any definition using it " &
            "can be used at runtime.", body)
        # A reason that already names the governing rule and the working
        # alternative (the array/seq conversion diagnostics, marked
        # selfExplaining in the structured diagnostic) must not be
        # followed by the generic runtimeType/codec/stagedType advice:
        # none of those mechanisms can change an existing Vec value's
        # representation, so the advice only misdirects.
        let guidance =
          if codegen.reasonSelfExplaining: "."
          else: ". Add a runtimeType mapping for an opaque postulated " &
            "type or a runtimeCodec boundary codec, use {.stagedType.} " &
            "for type-structure computation such as an indexed type " &
            "whose representation depends on a runtime index, or mark " &
            "the definition compileTimeOnly(name) if it is " &
            "compile-time only."
        error("eponymBlock: definition '" & d.name &
          "' checked successfully, but checking is not code generation: no " &
          "supported Nim runtime representation exists for a callable Nim proc. " &
          "The representation is unavailable because: " & codegen.reason &
          guidance, body)
      if codegen.slowPaths.len > 0:
        error("eponymBlock requireCompiled: definition '" & d.name &
          "' calls definitions outside the compiled block: " &
          codegen.slowPaths.join(", "), body)

  when defined(eponymCodegenReport):
    for d in defs:
      if d.name in compileTimeOnlyDefs:
        # Issue #401: type-level definitions never reach a backend; say
        # why they were excluded instead of reporting a fallback tier.
        echo "[eponym codegen] " & d.name &
          ": compile-time-only — " & compileTimeOnlyDefs[d.name] &
          "; excluded from the requireCompiled runtime closure"
        continue
      let entry = cgBlock.report.getOrDefault(d.name)
      let tierName = case entry.tier
        of cgtInterpreter: "interpreter fallback"
        of cgtValue: "Phase 1 Value backend"
        of cgtRepr: "Phase 2 representation backend"
      echo "[eponym codegen] " & d.name & ": " & tierName &
        " — " & entry.reason
      if entry.slowPaths.len > 0:
        echo "[eponym codegen]   runtime slow paths: " &
          entry.slowPaths.join(", ")
    # Issue #408: surface cross-block reuse of imported definitions —
    # they are not in `defs`, so the loop above never shows them.
    for d in codegenDefs:
      if d.loc.source.len == 0 or d.loc.source.startsWith("<eponymBlock>"):
        continue
      let entry = cgBlock.report.getOrDefault(d.name)
      if entry.crossBlockFrom == "": continue
      let tierName = case entry.tier
        of cgtInterpreter: "interpreter fallback"
        of cgtValue: "Phase 1 Value backend"
        of cgtRepr: "Phase 2 representation backend"
      echo "[eponym codegen] " & d.name & ": " & tierName &
        " — " & entry.reason
    for binding in postulateReprs:
      let entry = cgBlock.report.getOrDefault(binding.postulateName)
      if entry.tier == cgtRepr:
        echo "[eponym codegen] " & binding.postulateName &
          ": Phase 2 representation backend — " & entry.reason

  # Issue #522: record this block's emitted postulate forwarders, and
  # warn when a postulate is bound to a different host procedure than
  # an earlier block's. (Outside the eponymCodegenReport gate: the
  # recording drives forwarder-name disambiguation for later blocks, and
  # the warning is the issue's acceptance criterion.) A binding is
  # per-block — the Eponym signature may be shared (e.g. through an
  # imported .ep file) but each block pairs it with its own host
  # implementation — so compiled definitions that (transitively) use the
  # postulate cannot be shared across blocks with different bindings.
  # The warning names the postulate and both host procedures so the reuse
  # restriction is explicit instead of something the Nim programmer must
  # infer from source order.
  for binding in postulateReprs:
    let entry = cgBlock.report.getOrDefault(binding.postulateName)
    if entry.tier != cgtRepr: continue
    let hostRepr = repr(binding.implementation)
    for prev in postulateForwarderBlocks.getOrDefault(binding.postulateName):
      if prev.hostRepr != hostRepr:
        warning("eponymBlock: postulate '" & binding.postulateName &
          "' is bound here to '" & hostRepr & "', but an earlier " &
          "eponymBlock in this module bound it to '" & prev.hostRepr &
          "'. Postulate bindings are per-block: the Eponym signature " &
          "may be shared (for example through an imported .ep file), " &
          "but each block pairs it with its own host implementation, " &
          "so compiled definitions that (transitively) use '" &
          binding.postulateName & "' cannot be shared across blocks " &
          "with different bindings. This block emits its own forwarder " &
          "'" & binding.forwarderName & "' and compiles its own " &
          "representation-tier code; moving the blocks changes what " &
          "the cross-block registry can reuse.", body)
        break
    postulateForwarderBlocks.mgetOrPut(binding.postulateName, @[]).add(
      (blockSeq: adapterBlockSeq, hostRepr: hostRepr,
       forwarderName: binding.forwarderName))

  result = newStmtList()
  let dirLit = newLit(baseDir)
  # Issue #402: macro-generated boundary codecs for `runtimeDerive`
  # mappings, ahead of the codegen procs and typed wrappers that
  # reference them.
  for emittedProc in emittedDerivedCodecs:
    result.add(emittedProc)
  for residual in stagedResiduals:
    result.add(residual)
  for p in cgBlock.procs:
    if not requireCompiled or
        (p.kind == nnkProcDef and p[0].kind == nnkPostfix and
         (($p[0][1]).startsWith("eponymCompiledRepr_") or
          # Issue #962: a representation-compiled body that calls a
          # `bindPostulateValue` instantiation references its repr
          # adapter, which in turn calls the Value-tier typed adapter
          # (the host procedure's own signature is the raw
          # `(args, globals)` form the user explicitly bound). Both
          # adapters are part of that body's direct call chain, so
          # strict emission must keep them alongside the repr procs;
          # dropping them left the body referencing undeclared
          # identifiers.
          ($p[0][1]).startsWith("eponymReprAdapter_") or
          ($p[0][1]).startsWith("eponymTypedAdapter_"))) or
        # Issue #805: the private body entry of an import-origin
        # definition -- a genSym symbol, unnameable by Nim source,
        # referenced only from generated checked bodies/wrappers.
        (p.kind == nnkProcDef and p[0].kind == nnkSym and
         ($p[0]).startsWith("eponymCompiledRepr_")):
      result.add(p)
  # Apply generic direct-entry guards once all staged and codegen direct
  # declarations are registered, before typed/runtime wrappers are emitted.
  # Use compileBlockProcs' exact export-name registry rather than deriving a
  # public symbol from the source definition name.
  var plannedDirectExports = initHashSet[string]()
  var directBoundaryPlans: seq[tuple[directIndex: int,
    plan: RuntimeDirectBoundaryPlan, codecMappings: seq[HostRuntimeType],
    applyGenericGuards: bool]] = @[]
  for d in allDefs:
    if d.name notin cgBlock.compiledRepr: continue
    # A same-module cross-block export reuses the declaration and analyzed
    # representation from the block that emitted it. It has no local NimNode
    # to rewrite here, so register the already-analyzed entry and continue.
    if cgBlock.report.getOrDefault(d.name).crossBlockFrom.len > 0:
      let planKey = runtimeDirectBoundaryPlanKey(d.loc.source, d.name)
      if planKey notin runtimeDirectBoundaryPlans:
        error("eponymBlock runtime plan for '" & d.name &
          "': reused cross-block export has no originating boundary plan",
          body)
      let priorPlan = runtimeDirectBoundaryPlans[planKey]
      let directName = cgBlock.compiledRepr[d.name]
      let currentSignature = cgBlock.reprTypes.getOrDefault(d.name, @[])
      if priorPlan.directName != directName or
          not sameReprSignature(priorPlan.reprSignature, currentSignature):
        error("eponymBlock runtime plan for '" & d.name &
          "': reused cross-block export disagrees with its analyzed " &
          "representation plan", body)
      plannedDirectExports.incl(d.name)
      continue
    var procDecl: NimNode = nil
    for st in body:
      if st.kind == nnkProcDef and $st[0] == d.name:
        procDecl = st
        break
    if procDecl.isNil:
      procDecl = importedRuntimeProcDecl(d, checkedGlobals)
    if procDecl.isNil:
      procDecl = importedRuntimeNullaryProcDecl(d, checkedGlobals)
    if procDecl.isNil:
      if d.name in cgBlock.compiledRepr:
        error("eponymBlock runtime plan for '" & d.name &
          "': no checked source signature is available for its generated " &
          "direct representation", body)
      continue
    let generic = classifyBinders(binderCache, procDecl, runtimeTypes,
      records, allowDependentSigma = d.name in trustedRuntimePairs,
      allowGenericTypeBodyUse = true)
    let directName = cgBlock.compiledRepr[d.name]
    var directIndex = -1
    for i, p in result:
      if p.kind == nnkProcDef and p[0].kind == nnkPostfix and
          $p[0][1] == directName:
        directIndex = i
        break
    if directIndex < 0:
      if d.name in cgBlock.compiledRepr:
        error("eponymBlock runtime plan for '" & d.name &
          "': generated direct representation has no exported declaration",
          procDecl)
      continue
    # Build the source-to-host binder plan first; the boundary guard emitter
    # consumes that analyzed structure instead of re-deriving alignments.
    let directPlan = analyzeRuntimeDirectBoundaryPlan(checkedGlobals,
      d.name, directName, runtimeDeclGenericBinderNames(procDecl),
      cgBlock.reprTypes.getOrDefault(d.name, @[]), procDecl,
      result[directIndex],
      cgBlock.q0Types.getOrDefault(d.name, @[]))
    runtimeDirectBoundaryPlans[runtimeDirectBoundaryPlanKey(d.loc.source,
      d.name)] = directPlan
    directBoundaryPlans.add((directIndex: directIndex, plan: directPlan,
      codecMappings: generic.codecMappings,
      applyGenericGuards: generic.typeNames.len > 0))
    plannedDirectExports.incl(d.name)
  for sourceName in cgBlock.compiledRepr.keys:
    if sourceName notin plannedDirectExports:
      error("eponymBlock runtime plan for '" & sourceName &
        "': exported direct representation has no analyzed source signature",
        body)
  # Attach guards only after every local/reused export has an analyzed plan.
  for entry in directBoundaryPlans:
    result[entry.directIndex] = emitRuntimeDirectBoundaryGuards(entry.plan,
      result[entry.directIndex], entry.codecMappings, records,
      entry.applyGenericGuards)

  # Issue #478: wrappers re-elaborate at runtime from their source
  # literal, so they get the filled source (holey src when nothing
  # was filled). Codegen above keeps the holey src.
  let wrapperSrc = if filledSrc.len > 0: filledSrc else: src
  for d in defs:
    if d.name in compileTimeOnlyDefs:
      # Issue #401: type-level definitions have no runtime denotation —
      # no Nim proc takes or returns their unrepresentable types — so no
      # wrapper is emitted. Referencing one from Nim is a compile error,
      # which is honest: there is nothing to call.
      if d.name in compileTimeOnlyNames:
        result.add(unreconstructableRuntimeWrapper(d.name,
          "eponymBlock definition '" & d.name &
          "' is marked compileTimeOnly and has no runtime wrapper"))
      continue
    let srcLit = newLit(wrapperSrc)
    let nameLit = newLit(d.name)
    var procDecl: NimNode = nil
    for st in body:
      if st.kind == nnkProcDef and $st[0] == d.name:
        procDecl = st
        break
    if procDecl.isNil:
      # Clause-style definitions have no Nim proc declaration to supply the
      # runtime ABI. Reconstruct a simple fixed-arity signature from the
      # checked Pi type and feed it through the same codec generator.
      procDecl = importedRuntimeProcDecl(d, checkedGlobals)
    if requireCompiled and procDecl.isNil:
      error("eponymBlock: definition '" & d.name &
        "' checked successfully, but no supported Nim runtime representation " &
        "can generate a typed Nim wrapper for a callable Nim proc", body)
    # Issue #478: a gated def gets exactly one surface — a use-gated
    # wrapper carrying its declared signature — and no other wrapper
    # (typed, dynamic, or runtimeValue), so no callable path bypasses
    # the gate.
    if d.name in gatedNames:
      let reason = gatedReasons.getOrDefault(d.name, "incomplete")
      if procDecl.isNil:
        result.add(unreconstructableRuntimeWrapper(d.name, reason))
      else:
        let tw = typedRuntimeWrapper(procDecl, baseDir, wrapperSrc, d.name,
          bindings, runtimeTypes, checkedGlobals, records,
          d.name in trustedRuntimePairs,
          cgBlock.compiled, cgBlock.compiledRepr, cgBlock.reprTypes,
          compiledReprBodySymbol = cgBlock.compiledReprBodySymbol,
          compiledReprSurfaceSymbol = cgBlock.compiledReprSurfaceSymbol,
          compiledReprGenericArgs = cgBlock.compiledReprGenericArgs,
          requireCompiled = false,
          d.name in runtimeValueNames,
          analyzedDirectReprTypes(d.loc.source, d.name),
          analyzedDirectArgPaths(d.loc.source, d.name),
          analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name),
          analyzedSinkArgs = analyzedDirectSinkArgs(d.loc.source, d.name),
          binderCache = binderCache)
        if not tw.node.isNil:
          result.add(gateWrapperProc(tw.node, reason))
        else:
          result.add(unsupportedRuntimeWrapper(procDecl, d.name, runtimeTypes,
            records, d.name in trustedRuntimePairs, reason))
      continue
    if not procDecl.isNil:
      if d.name in runtimeValueNames:
        let params = procDecl[3]
        let generic = classifyBinders(binderCache, procDecl, runtimeTypes,
          records, allowDependentSigma = d.name in trustedRuntimePairs)
        var valueArity = 0
        for i in 1 ..< params.len:
          valueArity += params[i].len - 2
        let runtimeName = ident(d.name & "RuntimeValue")
        if procDecl[2].kind != nnkEmpty:
          let genericArgsSym = genSym(nskParam, "runtimeGenericArguments")
          let valueArgsSym = genSym(nskParam, "runtimeValueArguments")
          let globalsSym = genSym(nskLet, "runtimeGlobals")
          let defsSym = genSym(nskLet, "runtimeDefs")
          let bindingsSym = genSym(nskVar, "runtimeBindings")
          let nameLit = newLit(d.name)
          let dirLit = newLit(baseDir)
          let srcLit = newLit(wrapperSrc)
          let genericArity = newLit(block:
            var arity = 0
            for param in procDecl[2]:
              arity += param.len - 2
            arity)
          let valueArity = newLit(block:
            var arity = 0
            for i in 1 ..< params.len:
              arity += params[i].len - 2
            arity)
          var rawBody = newStmtList()
          rawBody.add quote do:
            if `genericArgsSym`.len != `genericArity`:
              raise newException(ValueError,
                "runtimeValue generic argument count mismatch for " & `nameLit`)
            if `valueArgsSym`.len != `valueArity`:
              raise newException(ValueError,
                "runtimeValue argument count mismatch for " & `nameLit`)
          rawBody.add(newLetStmt(globalsSym,
            newCall(bindSym"getGlobalsDir", dirLit, srcLit)))
          rawBody.add(newLetStmt(defsSym,
            newCall(bindSym"getDefsDir", dirLit, srcLit)))
          rawBody.add(newVarStmt(bindingsSym,
            newCall(bindSym"initRuntimeBindings")))
          for binding in bindings:
            rawBody.add(bindingCall(binding, bindingsSym, globalsSym,
                                    runtimeTypes, records, checkedGlobals))
          let allArgsSeq = genSym(nskLet, "allRuntimeArguments")
          rawBody.add(newLetStmt(allArgsSeq, newCall(bindSym"concat",
            newCall(bindSym"toSeq", genericArgsSym),
            newCall(bindSym"toSeq", valueArgsSym))))
          rawBody.add(newTree(nnkTupleConstr,
            newCall(bindSym"callDefValueWithBindings",
              newCall(bindSym"findDef", defsSym, nameLit), allArgsSeq,
              bindingsSym, globalsSym), globalsSym))
          var rawProc = newNimNode(nnkProcDef)
          rawProc.add(newTree(nnkPostfix, ident"*",
                              ident(d.name & "RuntimeValueRaw")))
          rawProc.add(newEmptyNode())
          rawProc.add(newEmptyNode())
          var rawFormal = newNimNode(nnkFormalParams)
          rawFormal.add(bindSym"RuntimeValueResult")
          rawFormal.add(newIdentDefs(genericArgsSym,
            newTree(nnkBracketExpr, ident"openArray", bindSym"RuntimeValue"),
            newEmptyNode()))
          rawFormal.add(newIdentDefs(valueArgsSym,
            newTree(nnkBracketExpr, ident"openArray", bindSym"RuntimeValue"),
            newEmptyNode()))
          rawProc.add(rawFormal)
          rawProc.add(newEmptyNode())
          rawProc.add(newEmptyNode())
          rawProc.add(rawBody)
          result.add(rawProc)
        let globalsSym = genSym(nskLet, "runtimeGlobals")
        let defsSym = genSym(nskLet, "runtimeDefs")
        let bindingsSym = genSym(nskVar, "runtimeBindings")
        let argsSym = genSym(nskParam, "runtimeArguments")
        var genericValues = newNimNode(nnkBracket)
        if generic.error.len == 0:
          for genericArg in genericRuntimeValueArgs(generic, globalsSym,
              runtimeTypes, records):
            genericValues.add(copyNimTree(genericArg))
        let runtimeArgsSym = newCall(bindSym"prependRuntimeArgs",
          newTree(nnkPrefix, ident"@", genericValues), argsSym)
        let expectedArity = newLit(valueArity)
        var bindingStatements = newStmtList()
        for binding in bindings:
          bindingStatements.add(bindingCall(binding, bindingsSym, globalsSym,
                                            runtimeTypes, records,
                                            checkedGlobals))
        var rawBody = newStmtList()
        rawBody.add quote do:
          if `argsSym`.len != `expectedArity`:
            raise newException(ValueError,
              "runtimeValue argument count mismatch for " & `nameLit`)
        rawBody.add quote do:
            let `globalsSym` = getGlobalsDir(`dirLit`, `srcLit`)
            let `defsSym` = getDefsDir(`dirLit`, `srcLit`)
            var `bindingsSym` = initRuntimeBindings()
        rawBody.add(bindingStatements)
        rawBody.add quote do:
            (callDefValueWithBindings(findDef(`defsSym`, `nameLit`), `runtimeArgsSym`,
                                      `bindingsSym`), `globalsSym`)
        if generic.error.len == 0:
          var rawProc = newNimNode(nnkProcDef)
          rawProc.add(newTree(nnkPostfix, ident("*"), runtimeName))
          rawProc.add(newEmptyNode())
          rawProc.add(copyNimTree(generic.genericParams))
          var rawFormal = newNimNode(nnkFormalParams)
          rawFormal.add(bindSym"RuntimeValueResult")
          rawFormal.add(newIdentDefs(argsSym,
            newTree(nnkBracketExpr, ident"openArray", bindSym"RuntimeValue"),
            newEmptyNode()))
          rawProc.add(rawFormal)
          rawProc.add(newEmptyNode())
          rawProc.add(newEmptyNode())
          rawProc.add(rawBody)
          result.add(rawProc)
        if valueArity == 0 and generic.error.len == 0:
          var forwarderBody = newStmtList()
          var rawCallee: NimNode = copyNimTree(runtimeName)
          if generic.genericNames.len > 0:
            var genericCallArgs = newNimNode(nnkBracket)
            for genericName in generic.genericNames:
              genericCallArgs.add(copyNimTree(genericName))
            rawCallee = newTree(nnkBracketExpr, rawCallee, genericCallArgs)
          forwarderBody.add(newCall(rawCallee, newNimNode(nnkBracket)))
          var forwarder = newNimNode(nnkProcDef)
          forwarder.add(newTree(nnkPostfix, ident("*"),
                                ident(d.name & "RuntimeValue")))
          forwarder.add(newEmptyNode())
          forwarder.add(copyNimTree(generic.genericParams))
          var forwarderFormal = newNimNode(nnkFormalParams)
          forwarderFormal.add(bindSym"RuntimeValueResult")
          forwarder.add(forwarderFormal)
          forwarder.add(newEmptyNode())
          forwarder.add(newEmptyNode())
          forwarder.add(forwarderBody)
          result.add(forwarder)
        else:
          let allowDependentSigma = d.name in trustedRuntimePairs
          let typedValueWrapper = typedRuntimeValueWrapper(procDecl,
            baseDir, wrapperSrc, d.name, bindings, runtimeTypes, checkedGlobals,
            records, allowDependentSigma, cgBlock.compiled,
            binderCache = binderCache,
            analyzedReprTypes = analyzedDirectReprTypes(d.loc.source,
              d.name),
            analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name))
          if not typedValueWrapper.isNil:
            result.add(typedValueWrapper)
      let allowDependentSigma = d.name in trustedRuntimePairs
      let typedWrapper = typedRuntimeWrapper(procDecl, baseDir, wrapperSrc, d.name,
        bindings, runtimeTypes, checkedGlobals, records, allowDependentSigma,
        cgBlock.compiled, cgBlock.compiledRepr, cgBlock.reprTypes,
        compiledReprBodySymbol = cgBlock.compiledReprBodySymbol,
        compiledReprSurfaceSymbol = cgBlock.compiledReprSurfaceSymbol,
        compiledReprGenericArgs = cgBlock.compiledReprGenericArgs,
        requireCompiled = requireCompiled,
        forceValueBackend = d.name in runtimeValueNames,
        analyzedDirectReprTypes(d.loc.source, d.name),
        analyzedDirectArgPaths(d.loc.source, d.name),
        analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name),
        analyzedSinkArgs = analyzedDirectSinkArgs(d.loc.source, d.name),
        binderCache = binderCache)
      if not typedWrapper.node.isNil:
        result.add(typedWrapper.node)
      else:
        if requireCompiled:
          error("eponymBlock requireCompiled: no typed runtime wrapper for '" &
            d.name & "': " & typedWrapper.reason, procDecl)
        result.add(unsupportedRuntimeWrapper(procDecl, d.name, runtimeTypes,
          records, allowDependentSigma,
          failureReason = typedWrapper.reason))
      let dynamicWrapper = dynamicGenericRuntimeWrapper(procDecl, baseDir,
        src, d.name, bindings, runtimeTypes, checkedGlobals, records,
        allowDependentSigma, binderCache = binderCache,
        analyzedReprTypes = analyzedDirectReprTypes(d.loc.source, d.name),
        analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name))
      if not dynamicWrapper.isNil and not requireCompiled:
        result.add(dynamicWrapper)
      let addTypedDynamicGenericValueOverloads =
        not requireCompiled and not allowDependentSigma and
        hasCodecBackedDynamicValueBinder(procDecl, runtimeTypes, records)
      if addTypedDynamicGenericValueOverloads:
        let typedDynamicGenericValueWrapper = dynamicGenericRuntimeWrapper(
          procDecl, baseDir, wrapperSrc, d.name, bindings, runtimeTypes,
          checkedGlobals, records, allowDependentSigma = true,
          allowGenericFunctionValues = true, binderCache = binderCache,
          analyzedReprTypes = analyzedDirectReprTypes(d.loc.source, d.name),
          analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name))
        if not typedDynamicGenericValueWrapper.isNil:
          result.add(typedDynamicGenericValueWrapper)
      if d.name in runtimeValueNames:
        let dynamicRuntimeValueWrapper = dynamicGenericRuntimeWrapper(procDecl,
          baseDir, wrapperSrc, d.name, bindings, runtimeTypes, checkedGlobals,
          records, allowDependentSigma, returnRuntimeValue = true,
          binderCache = binderCache,
          analyzedReprTypes = analyzedDirectReprTypes(d.loc.source, d.name),
          analyzedQ0Types = analyzedDirectQ0Types(d.loc.source, d.name))
        if not dynamicRuntimeValueWrapper.isNil:
          result.add(dynamicRuntimeValueWrapper)
        else:
          let generic = classifyBinders(binderCache, procDecl, runtimeTypes,
            records, allowDependentSigma = d.name in trustedRuntimePairs)
          if generic.error.len > 0:
            error("eponymBlock runtimeValue wrapper '" & d.name & "': " &
              generic.error, procDecl)
        if addTypedDynamicGenericValueOverloads:
          let typedDynamicGenericValueRuntimeValueWrapper =
            dynamicGenericRuntimeWrapper(procDecl, baseDir, wrapperSrc, d.name,
              bindings, runtimeTypes, checkedGlobals, records,
              allowDependentSigma = true, returnRuntimeValue = true,
              allowGenericFunctionValues = true, binderCache = binderCache,
              analyzedReprTypes = analyzedDirectReprTypes(d.loc.source,
                d.name),
              analyzedQ0Types = analyzedDirectQ0Types(d.loc.source,
                d.name))
          if not typedDynamicGenericValueRuntimeValueWrapper.isNil:
            result.add(typedDynamicGenericValueRuntimeValueWrapper)
      continue
    if d.name in runtimeValueNames:
      result.add(rawRuntimeValueWrapper(baseDir, wrapperSrc, d.name,
        checkedLambdaArity(d), bindings,
        runtimeTypes, records, checkedGlobals))
    result.add(unreconstructableRuntimeWrapper(d.name))
  for requested in runtimeValueNames:
    var localDef = false
    for d in defs:
      if d.name == requested:
        localDef = true
        break
    if not localDef:
      var importedDef: ElabDef
      for d in allDefs:
        if d.name == requested:
          importedDef = d
          break
      if importedDef.name.len > 0:
        let importedDecl = importedRuntimeProcDecl(importedDef,
          checkedGlobals)
        if not importedDecl.isNil:
          let typedImportedWrapper = typedRuntimeWrapper(importedDecl,
            baseDir, wrapperSrc, requested, bindings, runtimeTypes, checkedGlobals,
            records, false, cgBlock.compiled, cgBlock.compiledRepr,
            cgBlock.reprTypes,
            compiledReprBodySymbol = cgBlock.compiledReprBodySymbol,
            compiledReprSurfaceSymbol = cgBlock.compiledReprSurfaceSymbol,
            compiledReprGenericArgs = cgBlock.compiledReprGenericArgs,
            analyzedReprTypes = analyzedDirectReprTypes(importedDef.loc.source,
              requested),
            analyzedArgPaths = analyzedDirectArgPaths(importedDef.loc.source,
              requested),
            analyzedQ0Types = analyzedDirectQ0Types(importedDef.loc.source,
              requested),
            analyzedSinkArgs = analyzedDirectSinkArgs(
              importedDef.loc.source, requested),
            binderCache = binderCache)
          if not typedImportedWrapper.node.isNil:
            result.add(typedImportedWrapper.node)
          let typedImportedValueWrapper = typedRuntimeValueWrapper(
            importedDecl, baseDir, wrapperSrc, requested, bindings, runtimeTypes,
            checkedGlobals, records, false, initTable[string, string](),
            binderCache = binderCache,
            analyzedReprTypes = analyzedDirectReprTypes(
              importedDef.loc.source, requested),
            analyzedQ0Types = analyzedDirectQ0Types(
              importedDef.loc.source, requested))
          if not typedImportedValueWrapper.isNil:
            result.add(typedImportedValueWrapper)
        result.add(rawRuntimeValueWrapper(baseDir, wrapperSrc, requested,
          checkedLambdaArity(importedDef), bindings, runtimeTypes, records,
          checkedGlobals,
          if not importedDecl.isNil and
              importedDecl[2].kind != nnkEmpty: "RuntimeValueRaw"
          else: "RuntimeValue"))


macro eponymBlock*(body: untyped): untyped =
  eponymBlockExpansion(body, true)

when defined(eponymRuntimeBridgeTests):
  # Test-only harness for legacy Value bridge unit coverage. It is excluded
  # from normal package builds; user-facing `eponymBlock` is always strict.
  macro eponymRuntimeBridgeTestBlock*(body: untyped): untyped =
    eponymBlockExpansion(body, false)

macro eponym*(src: string): untyped =
  ## Elaborate and typecheck a surface program at compile time.
  ## On success expands to nothing; on failure compilation stops with an
  ## error pointing at the eponym"..." literal.
  let s = src.strVal  # src is a string literal (enforced by the signature)
  try:
    discard elabCheck(s)
  except ElabError as e:
    error("eponym elaboration error: " & e.msg, src)
  except ParseError as e:
    error("eponym parse error: " & e.msg, src)
  result = newStmtList()

when isMainModule:
  eponym"""
proc twice (A : Univ) (f : A -> A) (x : A) : A =
  f (f x)
proc pairSwap (A : Univ) (B : Univ) (p : Sig(u: A, B)) : Sig(v: B, A) =
  (snd p, fst p)
"""
  echo "ok: eponym macro accepts well-typed programs at compile time"
