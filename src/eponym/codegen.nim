## Phase 1 codegen (Issue #329): naive Value-level backend.
##
## Compiles erased, closed core `Term`s to Nim AST that manipulates `Value`s
## directly: constructors become `Value` constructions, eliminators become
## case dispatches. Same semantics as the `evalWhnf` interpreter, but no
## dispatch loop over `Term` nodes and no per-call re-walk of the definition's
## term (today every wrapper call re-runs `evalWithBindings` on the def term).
##
## Runs at macro-expansion time (inside the Nim VM): pure functions over
## `Term`, no module-level state. Per-definition tiering: a definition
## outside the supported fragment gets no compiled proc and keeps today's
## interpreter wrapper. The typed-wrapper calling convention is unchanged;
## only the wrapper body's evaluation call is rerouted.
##
## Issue #330 adds a representation-specialized tier on top: definitions
## whose signatures map to plain host representations (the int fragment:
## Eponym types mapped to Nim `int` via `runtimeType` — `Int`, `Nat`, `Bool`)
## get an additional `eponymCompiledRepr_<name>(p1: int, ...): int` proc
## whose body is direct host code — primitive Int ops become Nim arithmetic,
## Nat/Bool constructors become int literals and arithmetic, `natElim`
## becomes an iterative fold and `boolElim` a conditional, calls become
## direct calls. The typed wrapper prefers the repr proc when the boundary
## is the identity (all-int formals and result), skipping the Value
## conversions.
##
## Supported fragment (anything else -> interpreter fallback):
## - all term forms except `tMeta` (rejected already by erasure)
## - `tR` to postulates / data constructors: neutral value or bindings lookup
## - `tR` to definitions compiled in the same block: direct recursive call
## - `tR` to other definitions: a cross-block direct call when the callee
##   was exported by an earlier block in the same compilation (issue #408),
##   else the slow path through `callValueFuncDir`
## - eliminators (`wRed`): fully applied via a generated
##   `eponymElim_<name>` proc holding the static case dispatch over the
##   registered reduction rules; emitted constructor labels are validated
##   against that table before code is returned; partially-applied or bare
##   eliminator references eta-expand into nested `vHostFunc` closures
##   over the missing arguments (issue #407)
## - `tPrim`: primitive Int ops via the existing `vPrim` accumulation
##
## Deliberate deviations from the interpreter (all unreachable in checked
## code, documented here):
## - `syn` fields are approximate (never nil, but not substituted): semantics
##   live in `whnf`; `syn` is only a fallback for runtime type inference.
## - an eliminator scrutinee whose spine length is not exactly
##   `nParams + ctorArity` yields a stuck neutral instead of proceeding with
##   a short environment (the interpreter would raise `IndexDefect` there).
## - refIds are baked in as integer literals. `compileBlockProcs` validates
##   every emitted id against the current Globals table and refuses to emit
##   code if it cannot resolve the id to its expected name.
## - reduction-rule contractum templates are compiled as written (unerased):
##   erasure is a closed-term pass and templates are open. This matches the
##   interpreter, which fires `fireRed` on the unerased template.

import std/[tables, macros, algorithm, sequtils, strutils, sets]
import eponym_init   # Term, Value, WhnfKind, smart constructors
import preterm       # Quantity
import elab          # ElabDef, Globals, GEntry
import erasure       # eraseQ0Arguments
import eponym_embed  # callValueFuncDir, initRuntimeBindings (bindSym targets)
import usage_check  # countVarUses for the #413 chain-lift linearity check

proc copyTreePreservingSymbols*(node: NimNode): NimNode =
  ## Deep copy that shares `nnkSym` leaves. `copyNimTree` demotes a
  ## genSym symbol to a plain ident of its base name, which no longer
  ## resolves to the generated proc -- fatal for the private body
  ## entry (#805), whose symbol is threaded through the cross-block
  ## registry and referenced from copied direct entries. Sharing the
  ## symbol leaf is safe: it is a reference, not a container.
  if node.isNil: return nil
  if node.kind == nnkSym: return node
  result = newNimNode(node.kind)
  result.copyLineInfo(node)
  for child in node:
    result.add(copyTreePreservingSymbols(child))
  case node.kind
  of nnkIdent, nnkSym:
    result = node
  of nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit,
      nnkUIntLit, nnkUInt8Lit, nnkUInt16Lit, nnkUInt32Lit, nnkUInt64Lit:
    result.intVal = node.intVal
  of nnkFloatLit, nnkFloat32Lit, nnkFloat64Lit, nnkFloat128Lit:
    result.floatVal = node.floatVal
  of nnkStrLit, nnkRStrLit, nnkTripleStrLit:
    result.strVal = node.strVal
  of nnkCharLit:
    result.intVal = node.intVal
  else:
    discard

type
  NatIndexPlanKind* = enum
    nipLiteral  # a literal length
    nipLeaf     # a denoted binder / record field, already resolved to
                # its host expression by the classifying analysis
    nipSucc, nipAdd, nipMul, nipMin  # checked host arithmetic
    nipProject  # `fst`/`snd` of a denoted Sigma value
    nipIf       # conditional over a denoted Bool (typed surface only;
                # the direct analysis compiles the eliminator term)
    nipCall     # a defined helper's compiled representation proc
                # (typed surface only, same reason)
    nipNatElim  # `natElim` over a denoted Nat: zero/step/scrutinee
                # subplans, the step classified with the predecessor
                # and induction hypothesis as placeholder leaves;
                # lowering is the iterative fold, so the obligation
                # is evaluable from values already present. The
                # motive is not evaluated: a dependent motive whose
                # result carrier stays the canonical int (Nat/Bool
                # index position) admits exactly as a constant one
                # (#581 Gate 3)
    nipOptionElim # `optionElim` over a denoted Option value:
                # none/some/scrutinee subplans, the some branch
                # classified with the element as a placeholder leaf
    nipSeqElim  # `listElim`/`vecElim` over a denoted seq value:
                # nil/cons/scrutinee subplans, the cons branch
                # classified with element, tail length (vecElim),
                # and induction hypothesis as placeholder leaves;
                # a step mentioning the tail value itself stays
                # fail-closed (no tail view is materialized)
    nipHost     # a host expression the direct analysis compiled from
                # the checked index term itself (conditional, defined
                # function, or any other compilable shape)

  NatIndexPlan* = ref object
    ## The one Vec length-index language both boundary analyses admit
    ## (#805 consolidation). The direct analysis classifies the checked
    ## index `Term`; the typed analysis classifies the surface AST;
    ## both produce this plan and `lowerNatIndexPlan` is the only
    ## lowering to checked host arithmetic. Before this, each analysis
    ## carried its own index language and they drifted: a signature-only
    ## `mul(n, m)` index was admitted typed and rejected direct (#858),
    ## a `boolElim` conditional the reverse, and a parenthesized index
    ## `Vec[Nat, (n)]` elaborated and direct-compiled while the typed
    ## wrapper rejected it as undenoted. A shape added to the language
    ## now lands in one classifier per input syntax plus this lowering,
    ## and a disagreement between the boundaries is a classifier bug,
    ## not a second language.
    case kind*: NatIndexPlanKind
    of nipLiteral:
      literal*: int
    of nipLeaf, nipHost:
      hostExpr*: NimNode
    of nipSucc:
      operand*: NatIndexPlan
    of nipAdd, nipMul, nipMin:
      left*, right*: NatIndexPlan
    of nipProject:
      base*: NatIndexPlan
      component*: int
    of nipIf:
      condition*: NimNode
      thenPlan*, elsePlan*: NatIndexPlan
    of nipCall:
      callee*: string
      calleeIsDefName*: bool
        ## Template plans (#805 Gate 1) record the checked
        ## definition's name; the typed adapter resolves it to the
        ## helper's compiled representation proc. Surface-classified
        ## plans record that proc name directly.
      resultIsBool*: bool
        ## A Bool-result call recorded as a defined-function
        ## argument template; resolution converts its result to the
        ## canonical carrier. Nat-index calls leave this false.
      args*: seq[NatIndexPlan]
    of nipNatElim, nipOptionElim, nipSeqElim:
      elimZero*, elimStep*, elimScrut*: NatIndexPlan
      elimElemIsBool*: bool
        ## Option/seq element is Bool: the typed surface element is
        ## a native `bool`, the direct element the canonical int;
        ## lowering canonicalizes through `ord` either way.
      elimPlaceholderNames*: seq[string]
        ## Step placeholder leaf names in role order (natElim
        ## [k, ih], optionElim [x], seqElim [x, ih, i]); empty
        ## selects the fixed classifier names. Descriptor
        ## eliminator indices (#581) record unique names per node
        ## so a nested fold's step can reference an outer fold's
        ## placeholders without the inner substitution capturing
        ## them.


proc descriptorElimCode*(expr: RuntimeNatIndexExpr,
    zeroCode, stepCode, scrutCode: NimNode): NimNode
  ## Forward: defined with the index-plan lowering below; the
  ## descriptor evaluators above it share the one fold lowering.

type
  ReprKind* = enum
    repUnit # `unitTy` mapped to Nim `tuple[]` (issue #864): a real,
      # storable zero-information carrier — unlike `void`, it composes
      # in containers, Sigma components, and callback signatures. The
      # type has exactly one value, so no boundary validation exists.
    repInt  # Eponym type mapped to Nim `int` via plain runtimeType
    repBool # canonical Eponym Bool mapped to Nim `bool`
    repSeq  # `Vec`/`List` family mapped to Nim `seq[element]`
    repArray  # fixed/symbolic-length `Vec` family mapped to Nim `array[n, element]`
    repOption  # `Option` family mapped to Nim `Option[element]`
    repIndexedNat # transparent indexed family; retains tag and index
    repOpaque  # Issue #401: any other concrete `runtimeType` mapping is an
      # identity representation over its declared host type. Covers atomic
      # postulated types (`Promise` -> `PaxosPromise`) and applied families
      # declared at the family level (`Chan s` -> `PaxosChannel` for every
      # session index `s`): family indices are dropped from the host
      # signature, exactly as `Vec A n` maps to one `seq[int]`. Declaring
      # one host type for a whole family asserts the host layout is
      # index-independent; the checker cannot verify host layout, so this
      # is trusted (see docs/trust-model.md).
    repSigma  # Issue #401: a dependent `Sig` over representation
      # components maps to the host tuple of the components. The second
      # component's representation is selected with its index-dependence
      # on the first component erased: sound precisely when the component
      # mappings are index-independent (e.g. an opaque family), and
      # honestly rejected when a live index (a `Vec` length) would mention
      # the bound value.
    repFunc  # Issue #407 slice 3: a function type maps to a `{.closure.}`
      # Nim proc type over the representation types, flattened across
      # curried binders (`Pi x:A. Pi y:B. C` is `proc (x: reprA, y: reprB):
      # reprC {.closure.}`, matching both the multi-parameter closures
      # `cgReprElimClosure` emits and the uncurried compiled defs, which
      # Nim converts implicitly). Lets closure values (partially-applied
      # eliminators) cross definition boundaries as ordinary proc values.
      # Dependency of the codomain on the bound value is erased exactly as
      # for `repSigma`: honestly rejected in live index positions.

  ReprTrustClass* = enum
    ## What the boundary must trust at one signature position (#805):
    ## the checked structure itself, a declared host correspondence, a
    ## postulate-declared type whose values only host code produces, or
    ## custom codec code. Ordered weakest-last so a composite position
    ## aggregates to the strongest trust it contains.
    rtcChecked       # structure/values verified by checked code + plan
    rtcOpaqueHost    # declared host type correspondence is trusted
    rtcPostulateBound # postulate-declared type; host produces values
    rtcCodec         # custom encoder/decoder behavior is trusted

  ReprCapability* = enum
    ## Operations the plan admits at one signature position (#805).
    rcapTransport  # value crosses / is stored as its host carrier
    rcapInspect    # checked code constructs/eliminates the structure
    rcapValidate   # boundary checks a scalar or indexed value on entry
    rcapValidateShape # boundary must check a live Vec length
    rcapInvoke     # callable; invocation adapter may wrap each call

  ReprConversion* = enum
    ## What crossing the boundary does to the value (#805). Ordered so
    ## a composite position aggregates to its strongest conversion.
    rconvIdentity    # carrier passes unchanged, no check
    rconvValidating  # carrier passes unchanged after a domain check
    rconvAdapting    # wrapper/adapter transforms or wraps the value

  ReprRecordField* = object
    ## One field of a structurally mapped record (#865): the declared
    ## field name (the host object/tuple field), the checked field type
    ## with earlier fields opened as markers, and its representation.
    name*: string
    marker*: int  # marker refId naming this field in later field types
    ty*: Term
    rt*: ReprType

  ReprType* = object
    ## The host representation of one signature position (a non-q0
    ## binder domain or the result type). `checkedType` retains the exact
    ## checked Eponym type alongside its host layout: two types can share a
    ## Nim carrier while requiring different boundary obligations.
    kind*: ReprKind
    checkedType*: Term
    identityName*: string  # nominal head of checkedType ("Nat", "List",
      # "Sig", "Pi"); "" for a type variable or unheaded term
    identityRef*: int  # head refId, or -1 when identityName is structural
    sourcePath*: string  # position in the rooted signature plan, e.g.
      # "arg0", "result.elem", "arg1.sigma1", "arg0.cod.dom"; "" when the
      # descriptor was built outside a rooted signature (internal plans)
    isVector*: bool  # for repSeq: from runtimeVector (length-indexed)
    index*: Term  # for repSeq+isVector: the length index term
    arrayLen*: int  # for repArray: the literal length, or -1 when symbolic
    arrayLenName*: string  # for symbolic repArray: the emitted static param
    arrayLenSurfaceName*: string  # source binder name for typed wrapper spelling
    arrayLenTerm*: Term  # for symbolic repArray: the source length term
    elem*: ref ReprType  # for repSeq/repArray/repOption: the element representation
    hostType*: NimNode  # for repOpaque: the declared Nim type AST
    sigmaFields*: seq[ReprType]  # for repSigma: the component reprs
    sigmaMarker*: int  # for repSigma/repFunc: marker refId naming the
      # bound value inside the second component's / codomain's checked
      # type/index terms
    sigmaBinderName*: string  # for repSigma: the Sig binder name as
      # written, recorded so the adapter resolves dependent index
      # denotations against the plan, not the surface AST (#805)
    indexPlan*: NatIndexPlan  # for repSeq+isVector (and symbolic
      # repArray): the length index classified from the checked term
      # against the recorded binder environment at signature-plan
      # construction (#805 Gate 1); leaves are binder-name or
      # Sigma/Pi-marker placeholder idents the adapter resolves
      # against its overrides. Conditional indices record their
      # Bool condition template and defined-function indices their
      # callee definition; nil only outside that template language,
      # where the surface classifier remains the bounded fallback
    recordFields*: seq[ReprRecordField]  # for repOpaque over a mapped
      # record (#865): the structural field plan. Empty for a genuinely
      # opaque mapping; non-empty means the boundary validates fields
      # in declared order, dependent Vec lengths against earlier fields
    funcDom*: ref ReprType  # for repFunc: the domain representation
    funcCod*: ref ReprType  # for repFunc: the codomain representation
    funcBinderName*: string  # for repFunc: the Pi binder name as
      # written, recorded so the typed wrapper's surface proc type is
      # spelled from the plan (#805 roadmap (4)); "" or "_" is an
      # anonymous (arrow) binder, spelled `runtimeCallbackArg<i>` at
      # its flattened telescope position
    checkedDependentVecCallback*: bool  # wrapper validates each invocation
    trustClass*: ReprTrustClass  # aggregated over children (#805)
    capabilities*: set[ReprCapability]  # admitted operations (#805)
    conversion*: ReprConversion  # boundary conversion (#805)
    planClassified: bool  # recursive capability obligations are recorded

  Q0SlotPlan* = object
    ## Recorded classification of one quantity-0 Pi binder slot (#805
    ## Gate 1 row 3): whether the erased binder's checked domain has a
    ## representation plan, and that plan when it does. Aligned with
    ## the checked Pi telescope (generic binders included), so wrapper
    ## emitters read the q0 witness-formal decision -- formal spelled
    ## from the plan, or no formal at all -- from this record instead
    ## of re-deciding it by walking the surface AST. `present` false
    ## covers runtime/generic slots and q0 domains outside the
    ## representation fragment (proofs), which cross erased with a
    ## unit witness and no Nim formal.
    present*: bool
    rt*: ReprType

  InternalIndexedVecCallbackSpec = object
    ## Narrow internal-only shape used by a Vec eliminator fold. This is
    ## deliberately not part of `reprTypeOf`: callbacks with these dependent
    ## types must not cross a Nim boundary without a validating adapter.
    reprType: ReprType
    inputElem: ReprType
    outputElem: ReprType

proc boxRepr*(rt: ReprType): ref ReprType =
  ## Box a representation type for a `repFunc` field.
  new(result)
  result[] = rt

type
  CgUnsupported* = object of CatchableError
    ## Raised when a term is outside the compilable fragment. Caught at the
    ## definition boundary; the definition keeps its interpreter wrapper.
    ## `path` is the runtime-plan source path of the failing signature
    ## position when the raising site knows it (Gate 1 diagnostic
    ## consolidation: one structured authority instead of each boundary
    ## re-deriving position from prose). `selfExplaining` marks a reason
    ## that already names the governing rule and the working alternative,
    ## so presenters must not append generic runtimeType/codec advice.
    path*: string
    selfExplaining*: bool

  CodegenTier* = enum
    cgtInterpreter, cgtValue, cgtRepr

  CodegenReportEntry* = object
    tier*: CodegenTier
    reason*: string
    reasonPath*: string
      ## Runtime-plan path of the position `reason` blames, when known.
    reasonSelfExplaining*: bool
      ## `reason` already names the rule and alternative; no generic
      ## advice may be appended by presenters.
    slowPaths*: seq[string]
    crossBlockFrom*: string
      ## Issue #408: non-empty when this definition reuses a proc emitted
      ## by an earlier eponymBlock in the same compilation, of the form
      ## "<proc> from <origin>"; empty for locally compiled definitions.

  CrossBlockExport* = object
    ## Issue #408: one entry of the compile-time cross-block export
    ## registry. An earlier eponymBlock in the same Nim module published
    ## the emitted proc names of an import-origin definition; a later
    ## block reuses them via direct calls instead of re-emitting (which
    ## would be a redefinition error, since emitted proc names are
    ## deterministic in the definition name). Registry key:
    ## `loc.source & "\x00" & name`.
    valueProc*: string  ## "" when the def was not value-compiled
    reprProc*: string   ## "" when the def was not repr-compiled
    sigSummary*: string ## human-readable repr signature
    reprTypes*: seq[ReprType] ## exact checked identities and recursive layout
    q0Types*: seq[Q0SlotPlan] ## recorded q0 slot classification (#805)
    reprGenericArgs*: seq[string]
      ## Issue #581: wrapper-scope names of the repr proc's generic
      ## parameters in order, for explicit instantiation when a type
      ## parameter is mentioned only in the body (no call can infer it).
    reprBodyOnlyGeneric*: bool
    reprSurfaceSymbol*: NimNode
      ## #581 Gate 4: genSym symbol of the private surface-callback
      ## entry (scalar Bool-as-int callback parameters at their
      ## surface spelling, conversion inlined at invoke sites), or
      ## nil. Threaded like `reprBodySymbol` so a later block's
      ## converting wrapper passes the host callback through
      ## unwrapped instead of allocating a conversion closure.
    reprBodySymbol*: NimNode
      ## Issue #805: genSym symbol of the private body entry (Bool
      ## canonicality discharged) for an import-origin definition, or
      ## nil. Threaded through the registry so a later block's checked
      ## bodies and converting wrappers call it instead of revalidating
      ## Bool leaves checked code already holds canonically. A genSym
      ## symbol is unnameable by ordinary Nim code in any module, so
      ## threading it does not publish an unchecked API (#917).

  CrossBlockExportInfo* = object
    ## Issue #408: what one compileBlockProcs invocation publishes about
    ## an import-origin definition it compiled, for the macro to register
    ## into the cross-block registry.
    origin*: string     ## the def's loc.source (the .ep file it came from)
    valueProc*: string
    reprProc*: string
    sigSummary*: string
    reprTypes*: seq[ReprType]
    q0Types*: seq[Q0SlotPlan] ## recorded q0 slot classification (#805)
    reprBodySymbol*: NimNode ## private body-entry symbol, or nil (#805)
    reprSurfaceSymbol*: NimNode ## private surface-callback entry, or nil (#581)
    reprGenericArgs*: seq[string] ## generic parameter names, in order (#581)
    reprBodyOnlyGeneric*: bool
    postulatesUsed*: seq[string]
      ## Names of postulates in the definition's transitive runtime
      ## closure, for the repr-tier bound-postulate exclusion rule.

  CgRefKind* = enum
    cgkPostulate  # postulate, type former, or anything neutral
    cgkCtor       # data constructor (neutral spine growth)
    cgkElim       # eliminator with a registered reduction rule
    cgkDefn       # definition (compiled or slow path)

  CgElimCase* = object
    contractum*: Term  # contractum template; context [ctor vars, elim vars]
    ctorArity*: int   # number of constructor args (params excluded); -1 if unknown

  CgRef* = object
    name*: string
    refId*: int
    case kind*: CgRefKind
    of cgkElim:
      nargs*: int
      nParams*: int
      cases*: Table[int, CgElimCase]  # ctor refId -> case
      elimQuantities*: seq[Quantity]
    of cgkDefn:
      compiledProc*: string  # "" = not compiled in this block
      piQuantities*: seq[Quantity]
      piIsTypeBinder*: seq[bool]  # Univ binder per Pi position (#581)
    of cgkCtor:
      famRefId*: int  # Issue #330: the data family's refId when the
                      # constructor's result type is atomic; -1 otherwise.
                      # Lets the repr tier recognize int-mapped families'
                      # canonical constructors.
    else: discard

  RawValueAdapterSpec* = object
    ## Issue #409: one statically-known instantiation of a
    ## `bindPostulateValue`-bound postulate, as collected by the
    ## `eponymBlock` macro's instantiation scan. `typeArgNames` are the
    ## canonical type names in Pi-spine order; `key` is the full
    ## `postulateName@k1;k2` key; `implementation` is the user's
    ## `(args: seq[Value], globals: Globals): Value` Nim proc; `procName`
    ## is the macro-assigned (block-unique) adapter proc name.
    postulateName*: string
    typeArgNames*: seq[string]
    key*: string
    implementation*: NimNode
    procName*: string
    reprProcName*: string
      ## Issue #409 slice 3: macro-assigned (block-unique) name for the
      ## repr-tier adapter proc of this instantiation (the `int -> int`
      ## style forwarder that encodes its arguments, calls the Value-tier
      ## adapter, and decodes the result).

  PostulateAdapter* = object
    ## Issue #409: an emitted typed adapter, registered on CodegenCtx by
    ## postulate refId. `isTypeBinder` classifies the postulate's Pi spine
    ## (outermost first): type-binder positions carry baked type witnesses
    ## in the adapter body, the rest become the adapter's Value parameters
    ## in spine order. `typeKey` is `typeArgNames.join(";")`.
    key*: string
    typeKey*: string
    procName*: string
    isTypeBinder*: seq[bool]

  ReprPostulateAdapter* = object
    ## Issue #409 slice 3: an emitted repr-tier adapter, registered on
    ## CodegenCtx by postulate refId, one per statically-known
    ## instantiation of a `bindPostulateValue`-bound postulate whose value
    ## binders and result all denote the int representation. `isTypeBinder`
    ## classifies the postulate's Pi spine (outermost first) exactly like
    ## `PostulateAdapter`: type-binder positions are erased (their
    ## witnesses are baked into the Value-tier adapter this one calls),
    ## value positions become the adapter's `int` formals in spine order.
    ## `typeKey` is `typeArgNames.join(";")`. `cgReprApp` reroutes
    ## fully-applied call sites whose type arguments match to a direct
    ## call; codecs run only on the adapter's value boundary.
    key*: string
    typeKey*: string
    procName*: string
    isTypeBinder*: seq[bool]

  CodegenCtx* = object
    generatedSymCount: int
    refs*: Table[int, CgRef]
    inlineGenericDefs*: Table[int, ElabDef]
    reprTypeVars*: seq[NimNode]
      ## Nim type parameters in the current generic definition, innermost
      ## first. A nil entry is a runtime/erased term binder; a non-nil entry
      ## maps a checked `Univ` binder to its host generic type.
    elimSuffix*: string
      ## Per-block suffix for emitted eliminator proc names: two
      ## blocks in one module may both compile the same eliminator
      ## in the Value tier, and the plain `eponymElim_<name>` would
      ## redefine. Assigned once per `buildCodegenCtx`.
    reprEnvBaseLen*: int
      ## Length of the definition body's runtime environment. The body
      ## environment omits implicit/erased binders that `reprTypeVars`
      ## still slots, so local-binder padding in `reprTypeVarsAtEnv`
      ## must count from this base, not from `reprTypeVars.len`.
    baseDir*: string
    src*: string
    postulateRefs*: Table[int, bool]
      ## refIds declared by `postulate` (vs data/definition), so plan
      ## classification can distinguish postulate-bound types from
      ## opaque host mappings of checked data types (#805).
    badElims*: Table[int, bool]   # elim refIds unusable (cycles, bad templates)
    usedElims*: Table[int, bool]  # elim refIds referenced by compiled code
    reps*: Table[int, HostRuntimeType]
      ## Issue #330 representation spec: type/family refId -> host runtime
      ## mapping from the block's runtimeType/runtimeVector/... declarations.
      ## The emitter consults this to compile bodies against host
      ## representations (seq, Option, opaque Nim types) instead of Values;
      ## definitions whose types have no entry keep the Phase 1 Value backend.
    reprProcs*: Table[int, tuple[name: string, arity: int,
                                 sig: seq[ReprType],
                                 genericParams: NimNode,
                                 staticPositions: seq[bool],
                                 bodyOnlyGeneric: bool]]
      ## Issue #330 repr tier: def refId -> (emitted proc name, int arity)
      ## for definitions compiled against host representations directly.
      ## Pre-assigned before compiling a body so recursion resolves.
      ## Issue #401: also holds postulate forwarders (see
      ## `compilePostulateProcRepr`), so in-body calls to bound postulates
      ## become direct calls.
    reprBodySymbols*: Table[int, NimNode]
      ## Issue #805: def refId -> genSym symbol of its private
      ## checked-body entry (every boundary check discharged), for
      ## definitions compiled in this block or reused through the
      ## cross-block registry. Checked-body call sites select it:
      ## every value inside checked code is canonical (boundary
      ## entries, postulate forwarders, and callback invocation
      ## adapters validate on entry; constructors produce canonical
      ## values), so the callee's re-validation is redundant. The
      ## checked entry remains the one authority for host callers.
    reprPostulateQtys*: Table[int, seq[Quantity]]
    reprPostulateIndexPositions*: Table[int, seq[bool]]
      ## Issue #401: postulate refId -> Pi-binder quantities for postulate
      ## forwarders, so call sites skip q0 arguments exactly like the
      ## `cgkDefn` path skips them via `piQuantities`.
    postulateAdapters*: Table[int, seq[PostulateAdapter]]
      ## Issue #409: postulate refId -> emitted typed adapters, one per
      ## statically-known instantiation of a `bindPostulateValue`-bound
      ## postulate. `cgAppChain` reroutes fully-applied call sites whose
      ## type arguments match an adapter's key to a direct call.
    postulateReprAdapters*: Table[int, seq[ReprPostulateAdapter]]
      ## Issue #409 slice 3: postulate refId -> emitted repr-tier
      ## adapters, one per statically-known instantiation whose value
      ## binders and result all denote the int representation.
      ## `cgReprApp` reroutes fully-applied call sites whose type
      ## arguments match an adapter's key to a direct call of the repr
      ## forwarder (codecs only on the value boundary).
    binderReprTypes: seq[tuple[node: NimNode, rt: ReprType]]
      ## Issue #805: representation type of each runtime binder symbol
      ## placed in a codegen environment, keyed by the symbol node itself
      ## (gensyms are unique, so entries never collide across definitions;
      ## a binder whose type was never registered simply has no entry).
      ## `cgReprApp` consults this for a variable-headed application: the
      ## callback binder's domain representation is the expected closure
      ## type for a lambda argument, exactly as a compiled definition's
      ## formal or a beta-reduced binder's domain already supplies it.
    expectSeqVec: bool
      ## Issue #805: set while compiling an argument whose expected
      ## representation is a `seq`-based Vec (a callback domain), so a
      ## literal-length `cons` chain builds a `seq` instead of the
      ## `array` it builds in first-order positions. This is
      ## representation selection at the construction site, not an
      ## array/sequence coercion of an existing value.
    recordPlans: Table[int, seq[tuple[name: string, ty: Term, marker: int]]]
      ## Issue #865: record type refId -> declared fields (name, checked
      ## type with earlier fields opened as markers, own marker), derived
      ## in `buildCodegenCtx` from the `mk<Record>` constructor type.
      ## Only for records with a concrete `runtimeType` mapping.
    recordPlanStack: ref seq[int]  # ref: reprTypeOf takes ctx by value
      ## Records currently being planned; a recursive occurrence keeps
      ## the plain opaque carrier instead of recursing forever.
    expectedRepr: ReprType
    hasExpectedRepr: bool
      ## Issue #805: the representation descriptor of the position
      ## currently being compiled, when the enclosing construction
      ## knows it (a Sigma component from the pair's codomain scope, a
      ## container element, a callback/formal domain, a closure
      ## codomain). A dependent Sigma `Sig(k: Nat, Vec[T, k])` denotes
      ## the host tuple `(int, seq[T])` even when the first component
      ## is a literal, so a literal-length `cons` chain in the second
      ## component must build a `seq`, not the `array` its literal
      ## length would select in a first-order position. Constructors
      ## (`cons`/`nil`/`some`/pair) consume and refine this descriptor
      ## for their children; it never licenses coercing an existing
      ## value between array and seq representations.

proc eraseQ0ForCodegen(ctx: CodegenCtx, tm: Term,
                       preserveQ0Apps = initHashSet[int]()): Term =
  ## Erase with Nat's numeral constructors registered, so conversion
  ## during erasure inference equates Nat literals with suc-chains
  ## (#115) exactly as elaboration did. Without this, an eliminator
  ## branch constructing a literal-length Vec fails erasure against
  ## a motive spelling the length as a suc-chain and the definition
  ## never reaches either backend.
  var zeroId = -1
  var sucId = -1
  var natId = -1
  for refId, r in ctx.refs.pairs:
    if r.kind == cgkCtor and r.famRefId in ctx.refs and
        ctx.refs[r.famRefId].name == "Nat":
      natId = r.famRefId
      if r.name == "zero": zeroId = refId
      elif r.name == "suc": sucId = refId
  eraseQ0ArgumentsPreserving(tm, preserveQ0Apps, zeroId, sucId, natId)

proc registerBinderReprType(ctx: var CodegenCtx, node: NimNode,
                            rt: ReprType) =
  ctx.binderReprTypes.add((node: node, rt: rt))

proc binderReprType(ctx: CodegenCtx,
                    node: NimNode): tuple[found: bool, rt: ReprType] =
  for i in countdown(ctx.binderReprTypes.high, 0):
    if ctx.binderReprTypes[i].node == node:
      return (found: true, rt: ctx.binderReprTypes[i].rt)
  (found: false, rt: ReprType(kind: repInt))

const arraySeqConversionRule =
  "no O(n) array/sequence conversion is inserted at any boundary: " &
  "construction sites select the expected shape, but an existing Vec " &
  "value cannot change representation"
const arraySeqRuntimeLengthAlternative =
  "denoting the length at runtime (a length binder the body computes " &
  "with) makes the Vec cross as seq on both sides, and a cons-built " &
  "Vec at the call site already selects the seq shape"

proc runtimePathDiagnostic*(message, path: string): string =
  ## Add the stable recursive runtime-plan path to a boundary diagnostic.
  ## Surface-facing prose may change, but this suffix remains queryable by
  ## tests and callers that need to identify the failing signature position.
  if path.len == 0: message
  else: message & " [runtime path: " & path & "]"

proc cgUnsupported*(message: string, path = "",
                    selfExplaining = false): ref CgUnsupported =
  ## The one constructor for structured boundary diagnostics: message
  ## text carries the stable `[runtime path: ...]` suffix when a plan
  ## path is known, and the structured fields travel with the exception
  ## so report/macro presenters never re-derive them from prose.
  let suffix = "[runtime path: " & path & "]"
  result = newException(CgUnsupported,
    if path.len == 0 or suffix in message: message
    else: runtimePathDiagnostic(message, path))
  result.path = path
  result.selfExplaining = selfExplaining

proc rejectArraySeqVecMismatch(ctx: CodegenCtx, arg: Term,
                               env: seq[NimNode], dom: ReprType) =
  ## A literal/static-length Vec in a first-order position crosses as a
  ## Nim array, while callback signatures stay `seq`-based. Passing one
  ## representation where the other is expected would need an
  ## array/sequence conversion, which the boundary rules forbid: unlike
  ## the explicitly selected Bool-as-int carrier mapping (scalar
  ## canonicalization at a `runtimeType(Bool, int)` boundary), copying
  ## an array into a seq (or back) is an O(n) conversion, and there are
  ## no O(n) sequence/array conversions at any boundary. Fail closed
  ## naming the rule and the working alternative instead of emitting
  ## ill-typed Nim or inserting the copy.
  if arg.isNil or arg.kind != tV or arg.idx < 0 or arg.idx >= env.len:
    return
  let (found, argRt) = ctx.binderReprType(env[arg.idx])
  if not found: return
  if argRt.kind == repArray and dom.kind == repSeq and dom.isVector:
    let rule = arraySeqConversionRule
    let alternative = arraySeqRuntimeLengthAlternative
    raise cgUnsupported(
      "Vec value crosses between array and seq-based callback " &
      "representations without a coercion: callbacks stay seq-based " &
      "while a literal/static-length first-order Vec crosses as a Nim " &
      "array, and " & rule & "; " & alternative,
      if dom.sourcePath.len > 0: dom.sourcePath else: "callback.arg",
      selfExplaining = true)
  if argRt.kind == repSeq and argRt.isVector and dom.kind == repArray:
    let rule = arraySeqConversionRule
    raise cgUnsupported(
      "Vec value crosses between seq-based callback and array " &
      "representations without a coercion: a seq-based Vec cannot flow " &
      "into a literal/static-length array position, and " & rule &
      "; consume it with vecElim, or denote the length at runtime so " &
      "the position crosses as seq",
      if dom.sourcePath.len > 0: dom.sourcePath else: "callback.arg",
      selfExplaining = true)

proc existingValueRepr(ctx: CodegenCtx, t: Term,
                       env: seq[NimNode]): tuple[found: bool, rt: ReprType] =
  ## The representation of a term that denotes an already-existing host
  ## value (a binder, a Sigma projection of one, a call of a compiled
  ## definition or of a callback binder), as opposed to a constructor
  ## application whose representation is still selectable at the
  ## construction site. `found = false` when the shape is not one of
  ## these or its representation was never registered.
  if t.isNil: return (false, ReprType(kind: repInt))
  case t.kind
  of tV:
    if t.idx < 0 or t.idx >= env.len:
      return (false, ReprType(kind: repInt))
    ctx.binderReprType(env[t.idx])
  of tFst, tSnd:
    if t.kind == tFst:
      # Record field projection (#865): `fst (snd^i v)` is field i of
      # the mapped record v; the tail itself has no host carrier.
      var root = t.sub
      var index = 0
      while not root.isNil and root.kind == tSnd:
        root = root.sub
        inc index
      let (rootFound, rootRt) = ctx.existingValueRepr(root, env)
      if rootFound and rootRt.recordFields.len > index:
        return (true, rootRt.recordFields[index].rt)
    let (found, sub) = ctx.existingValueRepr(t.sub, env)
    if not found or sub.kind != repSigma or sub.sigmaFields.len != 2:
      return (false, ReprType(kind: repInt))
    (true, sub.sigmaFields[if t.kind == tFst: 0 else: 1])
  of tR:
    if t.refId in ctx.reprProcs and ctx.reprProcs[t.refId].arity == 0 and
        ctx.reprProcs[t.refId].sig.len > 0:
      (true, ctx.reprProcs[t.refId].sig[^1])
    else:
      (false, ReprType(kind: repInt))
  of tApp:
    var head = t
    var argc = 0
    while not head.isNil and head.kind == tApp:
      inc argc
      head = head.fn
    if head.isNil: return (false, ReprType(kind: repInt))
    if head.kind == tR and head.refId in ctx.reprProcs and
        ctx.reprProcs[head.refId].sig.len > 0:
      return (true, ctx.reprProcs[head.refId].sig[^1])
    # A callback binder (possibly projected out of a Sigma) applied to
    # its full flattened arity returns its codomain representation.
    let (found, headRt) = ctx.existingValueRepr(head, env)
    if not found or headRt.kind != repFunc:
      return (false, ReprType(kind: repInt))
    var cur = headRt
    var doms = 0
    while cur.kind == repFunc:
      inc doms
      cur = cur.funcCod[]
    if argc == doms:
      (true, cur)
    else:
      (false, ReprType(kind: repInt))
  else:
    (false, ReprType(kind: repInt))

proc rejectExistingArraySeqMismatch(ctx: CodegenCtx, t: Term,
                                    env: seq[NimNode], expected: ReprType,
                                    position: string) =
  ## An existing array/seq Vec value placed where the descriptor
  ## expects the other representation would need a coercion, which
  ## the boundary rules forbid; fail closed with a named reason
  ## instead of emitting ill-typed Nim. Constructor applications are
  ## not existing values: they select the expected representation at
  ## the construction site and never reach this check as a mismatch.
  let (found, rt) = ctx.existingValueRepr(t, env)
  if not found: return
  # Only a literal-length array descriptor is certainly an array host
  # shape: a static-length (`arrayLen < 0`) descriptor also covers
  # definitions whose length binder turned out to be a runtime
  # parameter with the seq representation, so seq values flowing into
  # those positions are the existing coherent paths, not mismatches.
  if (rt.kind == repArray and rt.arrayLen >= 0 and
        expected.kind == repSeq and expected.isVector) or
      (rt.kind == repSeq and rt.isVector and expected.kind == repArray and
        expected.arrayLen >= 0):
    let rule = arraySeqConversionRule
    let alternative = arraySeqRuntimeLengthAlternative
    let planPos = if expected.sourcePath.len > 0:
        " (plan position " & expected.sourcePath &
          (if expected.identityName.len > 0:
             ": " & expected.identityName else: "") & ")"
      else: ""
    raise cgUnsupported(
      "existing Vec value crosses between array and seq " &
      "representations in " & position & " without a coercion: " &
      rule & "; " & alternative & planPos,
      if expected.sourcePath.len > 0: expected.sourcePath
      else: "compiler." & position,
      selfExplaining = true)

proc cgName*(defName: string): string =
  ## The emitted proc name for a compiled definition.
  "eponymCompiled_" & defName

proc nextCodegenSym(ctx: var CodegenCtx, kind: NimSymKind,
    base: string): NimNode =
  inc ctx.generatedSymCount
  genSym(kind, base & $ctx.generatedSymCount)

proc collectRefIds(t: Term, acc: var Table[int, bool])

proc validateBakedRefIds*(globals: Globals,
                          bakedIds: Table[int, string]) =
  ## Validate emitted integer literals (including constructor IDs used as
  ## eliminator dispatch labels) against the global names in the codegen
  ## context. `bakedIds` includes references and IDs embedded in
  ## non-reference positions such as `case` labels.
  var namesByRefId = initTable[int, string]()
  for name, entry in globals.pairs:
    if entry.tm != nil and entry.tm.kind == tR:
      namesByRefId[entry.tm.refId] = name
  for refId, expectedName in bakedIds.pairs:
    let actualName = namesByRefId.getOrDefault(refId, "")
    if actualName != expectedName:
      raise newException(CgUnsupported,
        "baked refId " & $refId & " expected global '" & expectedName &
        "' but resolves to '" & actualName & "'")

var elimBlockCounter {.compileTime.} = 0

proc elimProcName*(ctx: CodegenCtx, elimName: string): string =
  ## The emitted proc name for a compiled eliminator, unique to
  ## this block's codegen context.
  "eponymElim_" & elimName & ctx.elimSuffix

proc countPiBinders(ty: Term): int =
  ## Count the syntactic Pi binders of a (zonked) type. Constructor spines at
  ## runtime carry one argument per binder (implicits are inserted by
  ## elaboration, q0 binders survive erasure as unit), so this is the
  ## constructor's runtime arity.
  var t = ty
  while t != nil and t.kind == tPi:
    inc result
    t = t.scope.bdy

proc codegenMentionsBound(ty: Term, depth = 0): bool =
  if ty.isNil: return false
  case ty.kind
  of tV: ty.idx == depth
  of tPi, tSi, tLam:
    codegenMentionsBound(ty.dom, depth) or
      codegenMentionsBound(ty.scope.bdy, depth + 1)
  of tApp:
    codegenMentionsBound(ty.fn, depth) or codegenMentionsBound(ty.arg, depth)
  of tPair:
    codegenMentionsBound(ty.pFst, depth) or codegenMentionsBound(ty.pSnd, depth) or
      codegenMentionsBound(ty.pScope.bdy, depth + 1)
  of tFst, tSnd, tAbsurd: codegenMentionsBound(ty.sub, depth)
  of tLet: codegenMentionsBound(ty.letVal, depth) or codegenMentionsBound(ty.letTy, depth)
  else: false

proc postulateIndexPositions(globals: Globals, ty: Term,
                             expectedArgCount: int): seq[bool] =
  ## Per-Pi-binder flags: leading primitive binders used later, dropped
  ## only while the spine still has more binders than the binding
  ## declares as value arguments. The count guard is the same one as
  ## `stripLeadingIndexBinders` in eponym_embed — without it, a primitive
  ## *value* argument that is also used later (e.g. `powQ`'s exponent
  ## `n: Int`, used in `scaleDim n d`) would be dropped from the host
  ## call. Once a binder fails any condition the leading run ends: all
  ## later binders are value binders.
  var rest = ty
  var remainingBinders = countPiBinders(ty)
  while not rest.isNil and rest.kind == tPi:
    let primitive = rest.dom.kind == tR and
      ["Nat", "Int", "Bool"].anyIt(it in globals and
        not globals[it].tm.isNil and globals[it].tm.kind == tR and
        globals[it].tm.refId == rest.dom.refId)
    let isIndex = primitive and remainingBinders > expectedArgCount and
      codegenMentionsBound(rest.scope.bdy)
    result.add(isIndex)
    if not isIndex:
      break
    rest = rest.scope.bdy
    dec remainingBinders
  while not rest.isNil and rest.kind == tPi:
    result.add(false)
    rest = rest.scope.bdy

proc piQuantities(ty: Term): seq[Quantity] =
  ## Quantities of a checked Pi telescope, outermost first.
  var t = ty
  while t != nil and t.kind == tPi:
    result.add(t.qty)
    t = t.scope.bdy

proc piIsTypeBinder(globals: Globals, ty: Term): seq[bool] =
  ## Univ-binder flag per Pi position, outermost first (#581): a
  ## generic definition's type arguments are instantiations, not
  ## runtime arguments of its compiled representation proc.
  let univId = if "Univ" in globals and not globals["Univ"].tm.isNil:
      globals["Univ"].tm.refId else: -1
  var t = ty
  while t != nil and t.kind == tPi:
    result.add(not t.dom.isNil and (t.dom.kind == tType or
      (t.dom.kind == tR and univId >= 0 and t.dom.refId == univId)))
    t = t.scope.bdy

proc familyRefIdOf(ctorTy: Term): int =
  ## The data family's refId from a constructor's type: walk the Pi
  ## telescope to the result type, then through the family application
  ## spine to its head; the head refId when atomic, else -1. (Issue
  ## #330 v3: `nil : Pi(A: Univ, Vec A zero)` and
  ## `none : Pi(A: Univ, Option A)` have application-headed results.)
  var t = ctorTy
  while t != nil and t.kind == tPi:
    t = t.scope.bdy
  while t != nil and t.kind == tApp:
    t = t.fn
  if t != nil and t.kind == tR: t.refId else: -1

proc isInlineGenericDef(ctx: CodegenCtx, d: ElabDef): bool =
  ## A universe binder is a compile-time type parameter. Definitions
  ## with one are specialized by beta-reducing their body at compiled call
  ## sites, so they need no standalone runtime representation or wrapper.
  var ty = d.tyTm
  var body = d.tmTm
  while not ty.isNil and ty.kind == tPi and not body.isNil and
      body.kind == tLam:
    if not ty.dom.isNil and (ty.dom.kind == tType or
        (ty.dom.kind == tR and ty.dom.refId in ctx.refs and
         ctx.refs[ty.dom.refId].name == "Univ")):
      return true
    ty = ty.scope.bdy
    body = body.scope.bdy

proc buildCodegenCtx*(globals: Globals, baseDir, src: string,
                     runtimeTypes: seq[HostRuntimeType] = @[],
                     definitions: seq[ElabDef] = @[]): CodegenCtx =
  ## Resolve every global reference to its codegen treatment. `runtimeTypes`
  ## is the block's codec mapping (issue #330 representation spec); each
  ## named Eponym type/family resolves to its refId for emitter lookup.
  inc elimBlockCounter
  result = CodegenCtx(refs: initTable[int, CgRef](), baseDir: baseDir,
    elimSuffix: "_" & $elimBlockCounter,
    src: src, postulateRefs: initTable[int, bool](),
    badElims: initTable[int, bool](),
    inlineGenericDefs: initTable[int, ElabDef](),
    reprTypeVars: @[],
    usedElims: initTable[int, bool](),
    reps: initTable[int, HostRuntimeType](),
    reprProcs: initTable[int, tuple[name: string, arity: int, sig: seq[ReprType],
                                    genericParams: NimNode,
                                    staticPositions: seq[bool],
                                    bodyOnlyGeneric: bool]](),
    reprBodySymbols: initTable[int, NimNode](),
    reprPostulateQtys: initTable[int, seq[Quantity]](),
    reprPostulateIndexPositions: initTable[int, seq[bool]](),
    postulateAdapters: initTable[int, seq[PostulateAdapter]](),
    postulateReprAdapters: initTable[int, seq[ReprPostulateAdapter]](),
    recordPlans: initTable[int,
      seq[tuple[name: string, ty: Term, marker: int]]](),
    recordPlanStack: new(seq[int]))
  var refIdToName = initTable[int, string]()
  for name, e in globals.pairs:
    if e.tm != nil and e.tm.kind == tR:
      refIdToName[e.tm.refId] = name
  for mapping in runtimeTypes:
    if mapping.eponymName in globals:
      let e = globals[mapping.eponymName]
      if e.tm != nil and e.tm.kind == tR:
        result.reps[e.tm.refId] = mapping
  # Issue #865: derive the structural field plan for every mapped
  # record. A `record R` declaration elaborates to a transparent
  # iterated Sigma plus `mkR` (positional constructor, Pi domains are
  # the fields in order, binder names are the field names) and `R.<f>`
  # projections. Requiring the constructor and every projection keeps
  # an ordinary opaque type that happens to have an `mk<Name>` helper
  # from being planned as a record. Field types are opened with a
  # distinct marker per earlier field, exactly as `reprTypeOf` opens
  # a dependent Sigma codomain, so a later field's Vec length index
  # mentioning an earlier field can be evaluated at the boundary.
  for refId, mapping in result.reps.pairs:
    if mapping.isRuntimeVector or mapping.isRuntimeList or
        mapping.isRuntimeOption or mapping.isRuntimeVariant or
        mapping.isRuntimeIndexedNat or mapping.isRuntimeIndexedFamily or
        mapping.isRuntimeCodec or
        (mapping.nimType.kind in {nnkIdent, nnkSym} and
         $mapping.nimType in ["int", mapping.eponymName]):
      continue
    let mkName = "mk" & mapping.eponymName
    if mkName notin globals or globals[mkName].ty.isNil:
      continue
    var fields: seq[tuple[name: string, ty: Term, marker: int]] = @[]
    var cty = globals[mkName].ty
    var ok = true
    while not cty.isNil and cty.kind == tPi:
      if cty.qty == q0 or cty.scope.adv.len == 0:
        ok = false; break
      let marker = -10000 - fields.len
      fields.add((name: cty.scope.adv, ty: cty.dom, marker: marker))
      cty = subst(cty.scope.bdy, 0, Term(kind: tR, refId: marker))
    if not ok or fields.len == 0 or cty.isNil or cty.kind != tR or
        cty.refId != refId:
      continue
    for f in fields:
      if (mapping.eponymName & "." & f.name) notin globals:
        ok = false; break
    if ok:
      result.recordPlans[refId] = fields
  # Data type formers also carry isPostulate; a family with checked
  # constructors is not postulate-bound for plan classification.
  var dataFamilies = initTable[int, bool]()
  for name, e in globals.pairs:
    if e.isDataConstructor and e.ty != nil:
      let fam = familyRefIdOf(e.ty)
      if fam >= 0: dataFamilies[fam] = true
  for name, e in globals.pairs:
    if e.tm == nil or e.tm.kind != tR:
      continue
    let refId = e.tm.refId
    if e.isPostulate and refId notin dataFamilies:
      result.postulateRefs[refId] = true
    if e.isElim and e.tm.refVal != nil and
        e.tm.refVal.whnf.kind == wRed:
      let rule = e.tm.refVal.whnf.rule
      var cases = initTable[int, CgElimCase]()
      for ctorId, tmpl in rule.cases.pairs:
        var arity = -1
        let ctorName = refIdToName.getOrDefault(ctorId, "")
        if ctorName in globals and globals[ctorName].ty != nil:
          arity = countPiBinders(globals[ctorName].ty) - rule.nParams
        cases[ctorId] = CgElimCase(contractum: tmpl, ctorArity: arity)
      result.refs[refId] = CgRef(name: name, refId: refId, kind: cgkElim,
        nargs: rule.nargs, nParams: rule.nParams, cases: cases,
        elimQuantities: piQuantities(e.ty))
    elif e.isDataConstructor:
      var fam = -1
      if name in globals and globals[name].ty != nil:
        fam = familyRefIdOf(globals[name].ty)
      result.refs[refId] = CgRef(name: name, refId: refId, kind: cgkCtor,
        famRefId: fam)
    elif e.tm.refIsDefn:
      result.refs[refId] = CgRef(name: name, refId: refId, kind: cgkDefn,
        compiledProc: "", piQuantities: piQuantities(e.ty),
        piIsTypeBinder: piIsTypeBinder(globals, e.ty))
    else:
      result.refs[refId] = CgRef(name: name, refId: refId, kind: cgkPostulate)
  for d in definitions:
    if d.name in globals and not globals[d.name].tm.isNil and
        globals[d.name].tm.kind == tR and result.isInlineGenericDef(d):
      result.inlineGenericDefs[globals[d.name].tm.refId] = d

proc constLit(c: Const): NimNode =
  ## Enum field (not `$c`, which renders display strings like "?").
  let field = case c
    of cStar: "cStar"
    of cOne: "cOne"
    of cVoid: "cVoid"
    of cZero: "cZero"
  newDotExpr(bindSym"Const", ident(field))

proc qtyLit(q: Quantity): NimNode =
  newDotExpr(bindSym"Quantity", ident($q))

proc primOpLit(op: PrimOp): NimNode =
  newDotExpr(bindSym"PrimOp", ident($op))

proc bracketOf(items: seq[NimNode]): NimNode =
  ## `@[items...]` as AST.
  var bracket = newNimNode(nnkBracket)
  for it in items: bracket.add(it)
  newTree(nnkPrefix, ident"@", bracket)

proc cg(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
        bnd: NimNode): NimNode  # forward

proc cgLambda(psym, bodyCode: NimNode): NimNode =
  ## `proc (psym: Value): Value = bodyCode`, via quote so the irregular
  ## nnkLambda shape stays the compiler's problem. Captures outer syms
  ## (verified: nested capture coerces to the {.closure.} parameter type).
  quote do:
    proc (`psym`: Value): Value = `bodyCode`

proc cgNullaryLambda(bodyCode: NimNode): NimNode =
  ## `proc (): Value = bodyCode` for generated q0 closures.
  quote do:
    proc (): Value = `bodyCode`

proc cgElimClosure(ctx: var CodegenCtx, r: CgRef, elimRefId: int,
                   provided: seq[Term], env: seq[NimNode],
                   bnd: NimNode): NimNode =
  ## Eta-expand a partially-applied (or bare) eliminator into nested host
  ## closures (issue #407). The provided arguments are evaluated
  ## left-to-right at the creation site — matching the interpreter's strict
  ## application order — and each missing argument becomes one
  ## `proc (Value): Value` parameter; the innermost body is the saturated
  ## `eponymElim_<name>` dispatch call. The result is an ordinary
  ## `vHostFunc` closure value: it can be stored, passed to compiled
  ## definitions, returned, and applied later with `vAppWithBindings`.
  ## Like every other Value-backend closure, the missing parameters are
  ## plain `Value`s, so quantity-0 binders and type-level positions (the
  ## motive) need no special treatment here.
  ctx.usedElims[elimRefId] = true
  let missing = r.nargs - provided.len
  var preStmts = newStmtList()
  var argSyms: seq[NimNode] = @[]
  for a in provided:
    let s = genSym(nskLet, "cgElimPart")
    preStmts.add(newLetStmt(s, cg(ctx, a, env, bnd)))
    argSyms.add(s)
  var paramSyms: seq[NimNode] = @[]
  for i in 0 ..< missing:
    paramSyms.add(genSym(nskParam, "cgElimMiss"))
  var body = newCall(ident(elimProcName(ctx, r.name)),
    bracketOf(argSyms & paramSyms), bnd)
  for i in countdown(paramSyms.high, 0):
    body = newCall(bindSym"vHostFunc", cgLambda(paramSyms[i], body))
  if preStmts.len == 0:
    return body
  preStmts.add(body)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(preStmts)
  blk

proc postulateTypeArgKey409(ctx: CodegenCtx, term: Term): string =
  ## Issue #409: canonical key for a postulate type argument at a codegen
  ## call site, mirroring the macro scan's `staticTypeArgKey409`. A bare
  ## type reference with a runtime codec (or a primitive) yields its type
  ## name; anything else yields "" (no adapter match, keep the fold).
  if term.isNil: return ""
  if term.kind == tR and term.refId in ctx.refs:
    let tname = ctx.refs[term.refId].name
    if tname in ["Int", "Nat", "Bool"]: return tname
    if term.refId in ctx.reps: return tname
  ""

proc cgAppChain(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
                bnd: NimNode): NimNode =
  ## Compile `tApp` chains. Everything folds through `vCompiledAppWithBindings`
  ## (preserving the interpreter's evaluation order exactly) except
  ## fully-applied eliminators, which become calls to the eliminator's
  ## generated proc (itself a static case dispatch).
  var argTerms: seq[Term] = @[]
  var head = t
  while head.kind == tApp:
    argTerms.add(head.arg)
    head = head.fn
  var appArgs: seq[Term] = @[]
  for i in countdown(argTerms.high, 0):
    appArgs.add(argTerms[i])
  if head.kind == tR and head.refId in ctx.refs:
    let r = ctx.refs[head.refId]
    if r.kind == cgkElim:
      if head.refId in ctx.badElims:
        raise newException(CgUnsupported,
          "eliminator '" & r.name & "' is not compilable")
      if appArgs.len < r.nargs:
        # Issue #407: a partially-applied eliminator eta-expands into a
        # closure over the missing arguments (an ordinary vHostFunc value).
        return cgElimClosure(ctx, r, head.refId, appArgs, env, bnd)
      ctx.usedElims[head.refId] = true
      var argCodes: seq[NimNode] = @[]
      for a in appArgs[0 ..< r.nargs]:
        argCodes.add(cg(ctx, a, env, bnd))
      var acc = newCall(ident(elimProcName(ctx, r.name)), bracketOf(argCodes), bnd)
      # Over-application: the motive result is itself a function (a
      # clause definition's rest arguments), applied to the extra
      # spine arguments through the uniform fold, mirroring the repr
      # tier's over-applied eliminator handling.
      for i in r.nargs ..< appArgs.len:
        acc = newCall(bindSym"vCompiledAppWithBindings", acc,
          cg(ctx, appArgs[i], env, bnd), bnd)
      return acc
  if head.kind == tR and head.refId in ctx.postulateAdapters:
    # Issue #409: a fully-applied call to a `bindPostulateValue`-bound
    # postulate whose type arguments match an emitted typed adapter becomes
    # a direct call, skipping the `postulateValue` bindings-table lookup
    # and the per-argument `vCompiledAppWithBindings` fold. Anything else
    # (partial application, non-static type argument — the macro scan
    # rejects those, but eliminator contractums are unscanned) keeps the
    # uniform fold below.
    for adapter in ctx.postulateAdapters[head.refId]:
      if appArgs.len != adapter.isTypeBinder.len: continue
      var keys: seq[string] = @[]
      var ok = true
      for i in 0 ..< appArgs.len:
        if adapter.isTypeBinder[i]:
          let k = postulateTypeArgKey409(ctx, appArgs[i])
          if k.len == 0:
            ok = false
            break
          keys.add(k)
      if not ok: continue
      if keys.join(";") != adapter.typeKey: continue
      var call = newCall(ident(adapter.procName), bnd)
      for i in 0 ..< appArgs.len:
        if not adapter.isTypeBinder[i]:
          call.add(cg(ctx, appArgs[i], env, bnd))
      return call
  # Uniform fold: evaluate the head, then each argument left to right,
  # applying as we go — exactly the interpreter's order.
  # Issue #479 (pre-existing; surfaced by #478's sheds_demo migration):
  # a compiled def proc consumes its q0 Pi binders internally (unit
  # witnesses from q0Args), so a caller folding onto it must NOT pass
  # those arguments again: double consumption shifts every later
  # argument and sticks the application (a generic identity called at
  # a type argument applied the type as the value, then stuck applying
  # the value as a function). The slow path is different: the
  # interpreter closure keeps all binders, so its fold passes every
  # argument.
  # Only the LEADING q0 run is skipped, not every q0 position: the
  # proc is called with empty args here, and its Pi loop applies q0
  # witnesses only while canBind holds — i.e. until the first ω
  # binder, which sets canBind false. A non-leading q0 binder is never
  # consumed by the proc, so the fold must still pass it; skipping it
  # misbinds every later argument (regression caught by
  # convex_opt_vec, whose callees interleave runtime and q0 binders).
  var skipQ0: seq[bool] = @[]
  if head.kind == tR and head.refId in ctx.refs:
    let r = ctx.refs[head.refId]
    if r.kind == cgkDefn and r.compiledProc.len > 0:
      var leading = true
      for i in 0 ..< appArgs.len:
        let isQ0 = i < r.piQuantities.len and r.piQuantities[i] == q0
        skipQ0.add(leading and isQ0)
        if not isQ0: leading = false
  var acc = cg(ctx, head, env, bnd)
  for i, a in appArgs:
    if i < skipQ0.len and skipQ0[i]: continue
    acc = newCall(bindSym"vCompiledAppWithBindings", acc, cg(ctx, a, env, bnd), bnd)
  acc

proc cg(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
        bnd: NimNode): NimNode =
  if t.isNil:
    raise newException(CgUnsupported, "nil term")
  case t.kind
  of tV:
    if t.idx < 0 or t.idx >= env.len:
      raise newException(CgUnsupported,
        "de Bruijn index " & $t.idx & " out of range")
    env[t.idx]
  of tR:
    if t.refId notin ctx.refs:
      raise newException(CgUnsupported,
        "reference id " & $t.refId & " not in codegen scope")
    let r = ctx.refs[t.refId]
    case r.kind
    of cgkPostulate, cgkCtor:
      newCall(bindSym"postulateValue", newLit(t.refId), bnd)
    of cgkElim:
      # Issue #407: a bare eliminator reference is the fully-eta-expanded
      # closure (every argument missing).
      if t.refId in ctx.badElims:
        raise newException(CgUnsupported,
          "eliminator '" & r.name & "' is not compilable")
      return cgElimClosure(ctx, r, t.refId, @[], env, bnd)
    of cgkDefn:
      if r.compiledProc.len > 0:
        # The definition's value: the compiled proc applied to no args.
        # Callers apply arguments themselves via the fold, preserving the
        # interpreter's head-before-args evaluation order.
        newCall(ident(r.compiledProc), bracketOf(@[]), bnd)
      else:
        # Slow path: the definition's value from the runtime globals,
        # mirroring evalWhnf's tR/defn case (resolved by refId, so synthetic
        # definitions like record projections resolve too). Callers apply
        # arguments themselves via the fold, preserving the interpreter's
        # head-before-args evaluation order.
        newCall(bindSym"defnValue",
          newLit(ctx.baseDir), newLit(ctx.src), newLit(t.refId), bnd)
  of tC:
    case t.c
    of cVoid: newCall(bindSym"unitValue")
    of cStar: newCall(bindSym"vStar")
    else: newCall(bindSym"constValue", constLit(t.c))
  of tInt: newCall(bindSym"vInt", newLit(t.intVal))
  of tNatLit: newCall(bindSym"vNatLit", newLit(t.natLitVal))
  of tNatSing: newCall(bindSym"natSingValue", newLit(t.natSingVal))
  of tType: newCall(bindSym"vType", newLit(t.lvl))
  of tPrim:
    # primTy is never read at runtime (only stored in syn); pass a dummy
    # type term rather than evaluating the annotation.
    newCall(bindSym"vPrim", primOpLit(t.primOp),
      newCall(bindSym"tmC", constLit(cStar)))
  of tPi, tSi:
    let psym = genSym(nskParam, "cgTyArg")
    let domCode = cg(ctx, t.dom, env, bnd)
    let bodyCode = cg(ctx, t.scope.bdy, @[psym] & env, bnd)
    let maker = if t.kind == tPi: bindSym"piValue" else: bindSym"siValue"
    newCall(maker, domCode, newLit(t.scope.adv), qtyLit(t.qty),
      cgLambda(psym, bodyCode))
  of tLam:
    if t.qty == q0:
      # q0 binders carry type-level/witness information but no runtime value.
      # Keep a placeholder in the compiler's de Bruijn environment so outer
      # variables retain their indices, while emitting an actually nullary
      # host closure. Erasure guarantees that no computational occurrence of
      # this binder survives into `bodyCode`.
      let bodyCode = cg(ctx, t.scope.bdy,
        @[newCall(bindSym"unitValue")] & env, bnd)
      newCall(bindSym"vHostFunc0", cgNullaryLambda(bodyCode),
        newLit(t.scope.adv))
    else:
      let psym = genSym(nskParam, "cgLamArg")
      let bodyCode = cg(ctx, t.scope.bdy, @[psym] & env, bnd)
      newCall(bindSym"vHostFunc", cgLambda(psym, bodyCode))
  of tPair:
    newCall(bindSym"pairValue",
      cg(ctx, t.pFst, env, bnd), cg(ctx, t.pSnd, env, bnd))
  of tFst: newCall(bindSym"fstValue", cg(ctx, t.sub, env, bnd))
  of tSnd: newCall(bindSym"sndValue", cg(ctx, t.sub, env, bnd))
  of tAbsurd: newCall(bindSym"absurdValue", cg(ctx, t.sub, env, bnd))
  of tApp: cgAppChain(ctx, t, env, bnd)
  of tLet:
    let vsym = genSym(nskLet, "cgLet")
    let vcode = cg(ctx, t.letVal, env, bnd)
    let bcode = cg(ctx, t.letScope.bdy, @[vsym] & env, bnd)
    var blk = newNimNode(nnkBlockStmt)
    blk.add(newEmptyNode())
    var stmts = newStmtList()
    stmts.add(newLetStmt(vsym, vcode))
    stmts.add(bcode)
    blk.add(stmts)
    blk
  of tMeta:
    raise newException(CgUnsupported,
      "unresolved metavariable ?m" & $t.metaId)

proc collectRefIds(t: Term, acc: var Table[int, bool]) =
  ## Collect every `tR` refId occurring in `t` (through binders).
  if t.isNil: return
  case t.kind
  of tR:
    acc[t.refId] = true
  of tPi, tSi, tLam:
    collectRefIds(t.dom, acc)
    collectRefIds(t.scope.bdy, acc)
  of tPair:
    collectRefIds(t.pFst, acc)
    collectRefIds(t.pSnd, acc)
  of tApp:
    collectRefIds(t.fn, acc)
    collectRefIds(t.arg, acc)
  of tFst, tSnd, tAbsurd:
    collectRefIds(t.sub, acc)
  of tLet:
    collectRefIds(t.letVal, acc)
    collectRefIds(t.letTy, acc)
    collectRefIds(t.letScope.bdy, acc)
  of tPrim:
    collectRefIds(t.primTy, acc)
  else: discard

proc collectReferencedRefIds*(t: Term): seq[int] =
  ## Return the reference IDs used by a checked term, including under binders.
  var ids = initTable[int, bool]()
  collectRefIds(t, ids)
  for id in ids.keys:
    result.add(id)

proc hasTVar(t: Term): bool =
  ## True when `t` contains a de Bruijn variable (`tV`): the term is open
  ## and cannot be evaluated in an empty environment.
  if t.isNil: return false
  case t.kind
  of tV: return true
  of tR: return false
  of tPi, tSi, tLam:
    return hasTVar(t.dom) or hasTVar(t.scope.bdy)
  of tPair:
    return hasTVar(t.pFst) or hasTVar(t.pSnd)
  of tApp:
    return hasTVar(t.fn) or hasTVar(t.arg)
  of tFst, tSnd, tAbsurd:
    return hasTVar(t.sub)
  of tLet:
    return hasTVar(t.letVal) or hasTVar(t.letTy) or hasTVar(t.letScope.bdy)
  of tPrim:
    return hasTVar(t.primTy)
  else: return false

proc collectRefIdsWhittled(t: Term, acc: var Table[int, bool]) =
  ## Collect every `tR` refId occurring in `t`, plus the whnf heads of
  ## type-level applications. Issue #546: a signature mentioning `F i`
  ## where the family `F` reduces to a mapped type (e.g. `Nat`) must report
  ## the mapping, so we evaluate each application and record the head of
  ## its weak-head normal form when it is a reference. Evaluation failures
  ## (open terms, stuck postulates) fall back to the syntactic collection.
  ## Issue #550: when the application mentions a bound variable, the
  ## empty-environment evaluator cannot run (`tV` raises `IndexDefect`,
  ## which is not a `CatchableError`). Peel the application spine instead:
  ## when the head is closed, evaluate it and apply one fresh neutral per
  ## syntactic argument. Heads that reduce independently of their arguments
  ## (e.g. `F b` with `F = λb. Nat`) then report their reduction-reachable
  ## mapping; heads stuck on the neutral contribute nothing.
  if t.isNil: return
  case t.kind
  of tR:
    acc[t.refId] = true
  of tApp:
    collectRefIdsWhittled(t.fn, acc)
    collectRefIdsWhittled(t.arg, acc)
    if not hasTVar(t):
      try:
        let v = eval(t, @[])
        if v.whnf.kind == wRef:
          acc[whnfRefId(v)] = true
      except CatchableError:
        discard
    else:
      var head = t
      var nargs = 0
      while not head.isNil and head.kind == tApp:
        head = head.fn
        inc nargs
      if not head.isNil and not hasTVar(head):
        try:
          var hv = eval(head, @[])
          var i = 0
          while hv.whnf.kind == wLam and i < nargs:
            # neutralVar: a stuck reference head whose negative refId never
            # names a real definition, so it can never be mistaken for a
            # mapped type. (Issue #550: reduce a closed family head applied
            # to bound variables.)
            hv = whnfScopeApply(hv, neutralVar(0))
            inc i
          if hv.whnf.kind == wRef and whnfRefId(hv) >= 0:
            acc[whnfRefId(hv)] = true
        except CatchableError:
          discard
  of tPi, tSi, tLam:
    collectRefIdsWhittled(t.dom, acc)
    collectRefIdsWhittled(t.scope.bdy, acc)
  of tPair:
    collectRefIdsWhittled(t.pFst, acc)
    collectRefIdsWhittled(t.pSnd, acc)
  of tFst, tSnd, tAbsurd:
    collectRefIdsWhittled(t.sub, acc)
  of tLet:
    collectRefIdsWhittled(t.letVal, acc)
    collectRefIdsWhittled(t.letTy, acc)
    collectRefIdsWhittled(t.letScope.bdy, acc)
  of tPrim:
    collectRefIdsWhittled(t.primTy, acc)
  else: discard

# Mapping classifiers are defined here (moved 2026-11-03, issue #545)
# so that definitionTrustLines can use them.
proc isPlainIntMapping*(m: HostRuntimeType): bool =
  ## True when the mapping is a plain `runtimeType ... -> int` (not a
  ## vector/list/option/variant/codec mapping): the host representation
  ## is exactly Nim `int` with the identity boundary conversion.
  not m.isRuntimeVector and not m.isRuntimeList and
    not m.isRuntimeOption and not m.isRuntimeVariant and
    not m.isRuntimeIndexedNat and not m.isRuntimeCExpr and
    not m.isRuntimeCodec and
    m.nimType.kind in {nnkIdent, nnkSym} and $m.nimType == "int"

proc isNativeBoolMapping(m: HostRuntimeType): bool =
  ## Canonical Bool has a direct native representation only when explicitly
  ## mapped to Nim bool. Bool mapped to int keeps its established encoding.
  not m.isRuntimeVector and not m.isRuntimeList and
    not m.isRuntimeOption and not m.isRuntimeVariant and
    not m.isRuntimeIndexedNat and not m.isRuntimeCExpr and
    not m.isRuntimeCodec and m.eponymName == "Bool" and
    m.nimType.kind in {nnkIdent, nnkSym} and $m.nimType == "bool"

proc hasNativeBoolMapping(ctx: CodegenCtx): bool =
  for _, m in ctx.reps.pairs:
    if m.isNativeBoolMapping: return true
  false

proc boolToIndexCode(ctx: CodegenCtx, code: NimNode): NimNode =
  ## Checked Bool value -> Bool family index carrier (#867): native
  ## bool lowers through `ord`; Bool-as-int validates canonicality so
  ## a noncanonical host value cannot become a node index.
  if ctx.hasNativeBoolMapping:
    newCall(ident"ord", code)
  else:
    newCall(bindSym"runtimeBoolIndexValue", code)

proc indexToBoolCode(ctx: CodegenCtx, code: NimNode): NimNode =
  ## Bool family index carrier -> checked Bool value: the stored int
  ## validates canonical before it re-enters checked code as a Bool
  ## field, under either Bool mapping.
  let checked = newCall(bindSym"runtimeBoolIndexValue", code)
  if ctx.hasNativeBoolMapping:
    newTree(nnkInfix, ident"!=", checked, newLit(0))
  else:
    checked

proc isBuiltinIntMapping*(m: HostRuntimeType): bool =
  ## True when the mapping is a built-in type (`Nat`/`Int`/`Bool`) with a
  ## plain `int` representation. Issue #551: a user-defined opaque type
  ## mapped to `int` is a user assertion, not a built-in guarantee, so it
  ## must not get the narrow built-in trust wording -- it falls through to
  ## the opaque wording with the aliasing/lifetime caveat. (Codegen keeps
  ## using `isPlainIntMapping`: a user assertion of `int` representation
  ## is still honored as `repInt`.)
  m.isPlainIntMapping and m.eponymName in ["Nat", "Int", "Bool"]

proc isTypeVariableMapping*(m: HostRuntimeType): bool =
  ## True for `runtimeType(T, T)`-style mappings whose host type is a bare
  ## type variable rather than a concrete host type: there is no identity
  ## representation to compile against.
  m.nimType.kind in {nnkIdent, nnkSym} and $m.nimType == m.eponymName

proc isOpaqueIdentityMapping*(m: HostRuntimeType): bool =
  ## True when the mapping declares a concrete host type used as-is, with
  ## no conversion: a plain `runtimeType` that is not an int mapping, not a
  ## vector/list/option/variant/codec mapping, not a type variable, and not
  ## carrying a trusted record codec (the codec defines the boundary
  ## semantics, including dependent-index checks, so the mapping is not an
  ## identity representation). Issue #401: these become the `repOpaque`
  ## representation kind.
  not m.isRuntimeVector and not m.isRuntimeList and
    not m.isRuntimeOption and not m.isRuntimeVariant and
    not m.isRuntimeIndexedNat and not m.isRuntimeCExpr and
    not m.isRuntimeCodec and not m.isPlainIntMapping and
    not m.isTypeVariableMapping and not m.hasRecordCodec

proc isTypeFormerTy(ty: Term): bool =
  ## True when ty is a universe or a Pi spine ending in a universe: the
  ## postulate declares a type (Nat, Vec, ...), not a term-level trust
  ## boundary. Issue #544: cross-block reporting only names term-level
  ## postulates, so imported type formers are not misreported as trust.
  var t = ty
  while not t.isNil and t.kind == tPi:
    t = t.scope.bdy
  not t.isNil and t.kind == tType

type DefinitionDependencyGraph* = object
  ## Shared call graph for per-definition trust projections. A macro block
  ## builds this once before producing hover metadata for all local defs.
  refToName: Table[int, string]
  callees: Table[string, seq[string]]

proc buildDefinitionDependencyGraph*(globals: Globals,
                                     allDefs: seq[ElabDef]):
    DefinitionDependencyGraph =
  result.refToName = initTable[int, string]()
  for name, entry in globals:
    if not entry.tm.isNil and entry.tm.kind == tR:
      result.refToName[entry.tm.refId] = name
  result.callees = initTable[string, seq[string]]()
  for definition in allDefs:
    var refs = initTable[int, bool]()
    collectRefIds(definition.tmTm, refs)
    for refId in refs.keys:
      if refId in result.refToName:
        result.callees.mgetOrPut(definition.name, @[]).add(
          result.refToName[refId])

proc reachableDependencyPaths(d: ElabDef,
    graph: DefinitionDependencyGraph): Table[string, string] =
  ## Traverse the prebuilt definition call graph and retain one path parent
  ## for each reachable global.
  result = initTable[string, string]()
  var queue = @[d.name]
  result[d.name] = ""
  while queue.len > 0:
    let current = queue.pop()
    for callee in graph.callees.getOrDefault(current, @[]):
      if callee in result: continue
      result[callee] = current
      queue.add(callee)

proc definitionTrustLinesWithGraph*(d: ElabDef, globals: Globals,
    graph: DefinitionDependencyGraph,
    declaredPostulates: HashSet[string], postulateTrust: Table[string, string],
    runtimeTypes: seq[HostRuntimeType],
    trustedPairs, trustedRecords: HashSet[string]): seq[string] =
  ## Return the explicit host trust boundaries reachable from one definition.
  let via = reachableDependencyPaths(d, graph)
  var reachable: seq[string] = @[]
  for name in via.keys:
    if name in declaredPostulates: reachable.add(name)
  reachable.sort()
  for name in reachable:
    if name in postulateTrust:
      result.add(postulateTrust[name])
  # Issue #544: a reachable postulate not declared in this block is a
  # cross-block trust boundary (its binding lives in the defining block,
  # so this block has no trust line for it). Report it honestly rather
  # than staying silent; type formers are not trust boundaries.
  var external: seq[string] = @[]
  for name in via.keys:
    if name in declaredPostulates: continue
    if name notin globals or not globals[name].isPostulate: continue
    if isTypeFormerTy(globals[name].ty): continue
    external.add("postulate " & name & ": trust boundary declared in " &
      "another block (reached through " & via[name] & ")")
  external.sort()
  result.add(external)

  var typeNames = initHashSet[string]()
  var typeRefs = initTable[int, bool]()
  collectRefIdsWhittled(d.tyTm, typeRefs)
  for refId in typeRefs.keys:
    if refId in graph.refToName:
      typeNames.incl(graph.refToName[refId])
  var mapped: seq[string] = @[]
  for mapping in runtimeTypes:
    if mapping.eponymName notin typeNames: continue
    if mapping.isRuntimeCodec:
      mapped.add("runtimeCodec(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): custom encoder/decoder behavior is trusted")
    elif mapping.isBuiltinIntMapping:
      # Issue #545: built-in scalar representations (Nat/Int -> int) are
      # identity value-type representations — aliasing and lifetime rules
      # are not meaningful for them, so they get the narrower promise.
      # Issue #551: user-defined opaque types mapped to int are user
      # assertions, not built-in guarantees, so they use the opaque
      # wording below.
      mapped.add("runtimeType(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): identity int representation; " &
        "the Eponym/Nim correspondence is trusted")
    elif not mapping.isRuntimeVector and not mapping.isRuntimeList and
        not mapping.isRuntimeOption and not mapping.isRuntimeVariant and
        not mapping.isRuntimeIndexedNat:
      mapped.add("runtimeType(" & mapping.eponymName & ", " &
        mapping.nimType.repr & "): Nim/Eponym type correspondence is trusted; " &
        "host identity, aliasing, and lifetime rules remain with the caller")
  mapped.sort()
  result.add(mapped)

  var pairNames: seq[string] = @[]
  for name in typeNames:
    if name in trustedPairs: pairNames.add(name)
  pairNames.sort()
  for name in pairNames:
    result.add("runtimePairTrusted(" & name & "): typed wrappers trust " &
      "dependent Sigma index relationships not reconstructed by codecs")
  var recordNames: seq[string] = @[]
  for name in typeNames:
    if name in trustedRecords: recordNames.add(name)
  recordNames.sort()
  for name in recordNames:
    result.add("runtimeRecordTrusted(" & name & "): typed wrappers trust " &
      "dependent record relationships not checked by field codecs")

proc definitionTrustLines*(d: ElabDef, globals: Globals, allDefs: seq[ElabDef],
    declaredPostulates: HashSet[string], postulateTrust: Table[string, string],
    runtimeTypes: seq[HostRuntimeType],
    trustedPairs, trustedRecords: HashSet[string]): seq[string] =
  ## Compatibility wrapper for callers producing one compiler report.
  let graph = buildDefinitionDependencyGraph(globals, allDefs)
  definitionTrustLinesWithGraph(d, globals, graph, declaredPostulates,
    postulateTrust, runtimeTypes, trustedPairs, trustedRecords)

proc reachablePostulateDependenciesWithGraph*(d: ElabDef, globals: Globals,
    graph: DefinitionDependencyGraph): seq[string] =
  ## Names of term-level postulates reachable from a checked definition.
  ## Reuse the macro's checked call graph when projecting reports for every
  ## local definition in an eponymBlock.
  let via = reachableDependencyPaths(d, graph)
  for name in via.keys:
    if name notin globals or not globals[name].isPostulate: continue
    if isTypeFormerTy(globals[name].ty): continue
    result.add(name)
  result.sort()

proc reachableAllPostulateDependenciesWithGraph*(d: ElabDef, globals: Globals,
    graph: DefinitionDependencyGraph): seq[string] =
  ## Names of every reachable postulate, including type formers. Trust-policy
  ## verifiers use this stricter view; compiler boundary reports retain the
  ## term-only projection above.
  let via = reachableDependencyPaths(d, graph)
  for name in via.keys:
    if name in globals and globals[name].isPostulate: result.add(name)
  result.sort()

proc reachablePostulateDependencies*(d: ElabDef, globals: Globals,
                                    allDefs: seq[ElabDef]): seq[string] =
  ## Compatibility helper for a one-off query such as standalone `.ep` hover.
  let graph = buildDefinitionDependencyGraph(globals, allDefs)
  reachablePostulateDependenciesWithGraph(d, globals, graph)

proc collectRuntimeRefIds(t: Term, acc: var Table[int, bool],
    refs: Table[int, CgRef]) =
  ## Collect every `tR` refId occurring in a *runtime term position* of an
  ## erased term. Binder domains, `let` types, pair type annotations, and
  ## primop types are type positions and skipped; quantity-0 arguments are
  ## already unit after erasure. A fully applied eliminator's parameter
  ## and motive arguments are type positions too: the motive is never
  ## evaluated (#581 Gate 3), so a defined motive referenced only there
  ## does not enter the runtime closure. A `tPi`/`tSi` occurring as a
  ## term (a type passed as an explicit `Univ` argument) is walked
  ## conservatively.
  if t.isNil: return
  case t.kind
  of tR:
    acc[t.refId] = true
  of tPi, tSi:
    collectRuntimeRefIds(t.dom, acc, refs)
    collectRuntimeRefIds(t.scope.bdy, acc, refs)
  of tLam:
    collectRuntimeRefIds(t.scope.bdy, acc, refs)
  of tPair:
    collectRuntimeRefIds(t.pFst, acc, refs)
    collectRuntimeRefIds(t.pSnd, acc, refs)
  of tApp:
    var head = t
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if not head.isNil and head.kind == tR and head.refId in refs and
        refs[head.refId].kind == cgkElim and
        args.len == refs[head.refId].nargs:
      acc[head.refId] = true
      for i, arg in args:
        if i <= refs[head.refId].nParams:
          continue
        collectRuntimeRefIds(arg, acc, refs)
    else:
      collectRuntimeRefIds(t.fn, acc, refs)
      collectRuntimeRefIds(t.arg, acc, refs)
  of tFst, tSnd, tAbsurd:
    collectRuntimeRefIds(t.sub, acc, refs)
  of tLet:
    collectRuntimeRefIds(t.letVal, acc, refs)
    collectRuntimeRefIds(t.letScope.bdy, acc, refs)
  of tMeta:
    for arg in t.metaSpine: collectRuntimeRefIds(arg, acc, refs)
  else: discard

proc elimDispatchCase(procNode: NimNode): NimNode =
  ## Find the generated case over a scrutinee's constructor refId.
  if procNode.isNil: return nil
  if procNode.kind == nnkCaseStmt and procNode.len > 0 and
      procNode[0].kind == nnkCall and procNode[0].len > 0 and
      $procNode[0][0] == "whnfRefId":
    return procNode
  for child in procNode:
    result = elimDispatchCase(child)
    if not result.isNil: return

proc countCallsNamed(node: NimNode, name: string): int =
  if node.isNil: return 0
  if node.kind in {nnkCall, nnkCommand, nnkCallStrLit} and node.len > 0 and
      $node[0] == name:
    inc result
  for child in node:
    result += countCallsNamed(child, name)

proc containsIntLiteral(node: NimNode, value: int): bool =
  if node.isNil: return false
  if node.kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
      nnkInt64Lit} and node.intVal == value:
    return true
  for child in node:
    if containsIntLiteral(child, value): return true

proc collectSpineKindIndices(node: NimNode, indices: var seq[int]) =
  if node.isNil: return
  if node.kind == nnkCall and node.len == 3 and $node[0] == "whnfSpineKind" and
      node[2].kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
                       nnkInt64Lit}:
    indices.add(node[2].intVal.int)
  for child in node:
    collectSpineKindIndices(child, indices)

proc containsCallNamed(node: NimNode, name: string): bool =
  countCallsNamed(node, name) > 0

proc countIdentsNamed(node: NimNode, name: string): int =
  if node.isNil: return 0
  if node.kind in {nnkIdent, nnkSym} and $node == name:
    inc result
  for child in node:
    result += countIdentsNamed(child, name)

proc validateCtorBranchShape(r: CgRef, ctorId: int,
                             cs: CgElimCase, branch: NimNode) =
  ## The generated branch must reject malformed constructor spines as stuck
  ## eliminators instead of indexing past the runtime spine.
  var guard: NimNode
  proc findGuard(node: NimNode) =
    if node.isNil or not guard.isNil: return
    if node.kind == nnkIfExpr and node.len >= 2 and
        node[0].kind == nnkElifBranch:
      let cond = node[0][0]
      if containsCallNamed(cond, "whnfSpineLen"):
        guard = node
        return
    for child in node:
      findGuard(child)
  findGuard(branch)
  if guard.isNil:
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
      " has no spine-shape guard")
  let cond = guard[0][0]
  let total = r.nParams + cs.ctorArity
  if not containsIntLiteral(cond, total):
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
      " does not check its expected spine length")
  var indices: seq[int] = @[]
  collectSpineKindIndices(cond, indices)
  indices.sort()
  if indices.len != cs.ctorArity:
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
      " does not check every constructor argument")
  for i, actual in indices:
    if actual != r.nParams + i:
      raise newException(CgUnsupported,
        "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
        " checks the wrong constructor-spine position")
  if countIdentsNamed(cond, "eApp") != cs.ctorArity:
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
      " does not require application eliminations for its constructor arguments")
  if guard.len < 2 or guard[1].kind != nnkElse or
      not containsCallNamed(guard[1], "stuckElim"):
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' constructor refId " & $ctorId &
      " does not preserve malformed spines as stuck eliminators")

proc validateElimDispatchCoverage*(r: CgRef, procNode: NimNode) =
  ## Translation validation: the generated constructor-tag dispatch must
  ## have exactly one branch for every kernel-validated reduction rule, plus
  ## a default branch for unknown constructors. Every branch must also guard
  ## the expected spine shape and preserve malformed spines as stuck values.
  ## This checks the emitted AST, not only the source loop that constructs it.
  if r.kind != cgkElim:
    raise newException(CgUnsupported,
      "dispatch validation requested for non-eliminator '" & r.name & "'")
  let dispatch = elimDispatchCase(procNode)
  if dispatch.isNil:
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' has no constructor dispatch")
  var expected = initTable[int, CgElimCase]()
  for ctorId in r.cases.keys:
    expected[ctorId] = r.cases[ctorId]
  var actual = initTable[int, bool]()
  var hasDefault = false
  for i in 1 ..< dispatch.len:
    let branch = dispatch[i]
    case branch.kind
    of nnkOfBranch:
      if branch.len < 2 or branch[0].kind notin {
          nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit}:
        raise newException(CgUnsupported,
          "compiled eliminator '" & r.name &
          "' has a non-literal constructor dispatch label")
      let ctorId = branch[0].intVal.int
      if ctorId notin expected:
        raise newException(CgUnsupported,
          "compiled eliminator '" & r.name & "' dispatches unregistered " &
          "constructor refId " & $ctorId)
      if ctorId in actual:
        raise newException(CgUnsupported,
          "compiled eliminator '" & r.name & "' dispatches constructor refId " &
          $ctorId & " more than once")
      validateCtorBranchShape(r, ctorId, expected[ctorId], branch[1])
      actual[ctorId] = true
    of nnkElse:
      if hasDefault:
        raise newException(CgUnsupported,
          "compiled eliminator '" & r.name & "' has duplicate default branches")
      hasDefault = true
    else:
      raise newException(CgUnsupported,
        "compiled eliminator '" & r.name & "' has an unexpected dispatch branch")
  for ctorId in expected.keys:
    if ctorId notin actual:
      raise newException(CgUnsupported,
        "compiled eliminator '" & r.name &
        "' dispatch does not cover registered constructor refId " & $ctorId)
  if not hasDefault:
    raise newException(CgUnsupported,
      "compiled eliminator '" & r.name & "' has no default dispatch branch")

proc detectBadElims(ctx: var CodegenCtx) =
  ## Mark eliminators that cannot be compiled: those in reference cycles,
  ## with unknown constructor arities, or whose contractum templates fall
  ## outside the fragment. Runs before any definition is compiled, so a
  ## failing eliminator can never strand an already-compiled caller.
  # 1. reference cycles among eliminators (through templates)
  var elimDeps = initTable[int, Table[int, bool]]()
  for refId, r in ctx.refs.pairs:
    if r.kind != cgkElim: continue
    var acc = initTable[int, bool]()
    for _, cs in r.cases.pairs:
      var ids = initTable[int, bool]()
      collectRefIds(cs.contractum, ids)
      for id in ids.keys:
        if id != refId and id in ctx.refs and
            ctx.refs[id].kind == cgkElim:
          acc[id] = true
    elimDeps[refId] = acc
  var emitted = initTable[int, bool]()
  var progress = true
  while progress:
    progress = false
    for refId, deps in elimDeps.pairs:
      if emitted.getOrDefault(refId, false): continue
      var ready = true
      for dep in deps.keys:
        if dep in elimDeps and not emitted.getOrDefault(dep, false):
          ready = false
          break
      if ready:
        emitted[refId] = true
        progress = true
  for refId in elimDeps.keys:
    if not emitted.getOrDefault(refId, false):
      ctx.badElims[refId] = true
  # 2. dry-run every template; anything outside the fragment marks the elim.
  #    Iterated: a template referencing a newly-bad eliminator is bad too.
  var changed = true
  while changed:
    changed = false
    for refId, r in ctx.refs.pairs:
      if r.kind != cgkElim or refId in ctx.badElims: continue
      var dryCtx = CodegenCtx(refs: ctx.refs, baseDir: "", src: "",
        elimSuffix: ctx.elimSuffix,
        postulateRefs: ctx.postulateRefs,
        badElims: ctx.badElims, usedElims: initTable[int, bool](),
        reps: ctx.reps,
        reprProcs: initTable[int, tuple[name: string, arity: int, sig: seq[ReprType],
                                        genericParams: NimNode,
                                        staticPositions: seq[bool],
                                        bodyOnlyGeneric: bool]]())
      try:
        for _, cs in r.cases.pairs:
          if cs.ctorArity < 0:
            raise newException(CgUnsupported, "unknown constructor arity")
          var tmplEnv: seq[NimNode] = @[]
          for j in 0 ..< cs.ctorArity + r.nargs - 1:
            tmplEnv.add(genSym(nskLet, "cgDry"))
          discard cg(dryCtx, cs.contractum, tmplEnv,
            genSym(nskParam, "cgDryBnd"))
      except CgUnsupported:
        ctx.badElims[refId] = true
        changed = true

proc compileElimProc(ctx: var CodegenCtx, elimRefId: int): NimNode =
  ## Generate `eponymElim_<name>`: static case dispatch over the registered
  ## reduction rules, mirroring `fireRed`. `args` are the elim arguments in
  ## application order, last = scrutinee.
  let r = ctx.refs[elimRefId]
  let argsSym = ident"cgProcArgs"
  let bndSym = ident"cgProcBindings"
  var formal = newNimNode(nnkFormalParams)
  formal.add(bindSym"Value")
  formal.add(newIdentDefs(argsSym,
    newTree(nnkBracketExpr, ident"seq", bindSym"Value"), newEmptyNode()))
  formal.add(newIdentDefs(bndSym, bindSym"RuntimeBindings", newEmptyNode()))
  var procNode = newNimNode(nnkProcDef)
  procNode.add(newTree(nnkPostfix, ident"*", ident(elimProcName(ctx, r.name))))
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  procNode.add(formal)
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  var lets = newStmtList()
  var argSyms: seq[NimNode] = @[]
  for i in 0 ..< r.nargs:
    let s = genSym(nskLet, "cgElimArg")
    argSyms.add(s)
    lets.add(newLetStmt(s, newTree(nnkBracketExpr, argsSym, newLit(i))))
  let ss = argSyms[^1]
  let elimArgSyms = argSyms[0 ..< argSyms.high]
  let stuckCall = newCall(bindSym"stuckElim", newLit(elimRefId),
    bracketOf(argSyms))
  var innerCase = newNimNode(nnkCaseStmt)
  innerCase.add(newCall(bindSym"whnfRefId", ss))
  for ctorId, cs in r.cases.pairs:
    # (arity was validated by detectBadElims)
    let m = cs.ctorArity
    let total = r.nParams + m
    var cond = newCall(bindSym"==",
      newCall(bindSym"whnfSpineLen", ss), newLit(total))
    for i in r.nParams ..< total:
      cond = newTree(nnkInfix, ident"and", cond,
        newCall(bindSym"==",
          newCall(bindSym"whnfSpineKind", ss, newLit(i)),
          newDotExpr(bindSym"ElimVKind", ident"eApp")))
    var tmplEnv: seq[NimNode] = @[]
    for j in 0 ..< m:
      tmplEnv.add(newCall(bindSym"whnfSpineArg", ss,
        newLit(r.nParams + m - 1 - j)))
    for j in 0 ..< elimArgSyms.len:
      tmplEnv.add(elimArgSyms[elimArgSyms.high - j])
    let tmplCode = cg(ctx, cs.contractum, tmplEnv, bndSym)
    var branch = newNimNode(nnkOfBranch)
    branch.add(newLit(ctorId))
    branch.add(newTree(nnkStmtList,
      newTree(nnkIfExpr,
        newTree(nnkElifBranch, cond, tmplCode),
        newTree(nnkElse, stuckCall))))
    innerCase.add(branch)
  var innerElse = newNimNode(nnkElse)
  innerElse.add(newTree(nnkStmtList, stuckCall))
  innerCase.add(innerElse)
  var outerCase = newNimNode(nnkCaseStmt)
  outerCase.add(newCall(bindSym"whnfKind", ss))
  var wRefBranch = newNimNode(nnkOfBranch)
  wRefBranch.add(newDotExpr(bindSym"WhnfKind", ident"wRef"))
  wRefBranch.add(newTree(nnkStmtList, innerCase))
  outerCase.add(wRefBranch)
  var outerElse = newNimNode(nnkElse)
  outerElse.add(newTree(nnkStmtList, stuckCall))
  outerCase.add(outerElse)
  lets.add(outerCase)
  procNode.add(lets)
  validateElimDispatchCoverage(r, procNode)
  procNode

proc compileDefProcWithReason*(d: ElabDef, ctx: var CodegenCtx,
                     locFile: string, locLine: int,
                     failureReason: var string,
                     failurePath: var string,
                     failureSelfExplaining: var bool): NimNode =
  ## Compile one definition to `proc eponymCompiled_<name>(args: seq[Value],
  ## bindings: RuntimeBindings, q0Args: seq[Value]): Value`. Returns nil when the definition is
  ## outside the supported fragment (caller keeps the interpreter wrapper).
  ##
  ## The emitted proc computes the definition's value with direct code, then
  ## applies runtime Pi arguments from `args` and q0 witnesses from `q0Args`.
  ## q0 values stay separate from the computational argument vector, while
  ## remaining available to instantiate dependent runtime types.
  ## As `compileDefProc`, and report why the definition did not compile.
  failurePath = ""
  failureSelfExplaining = false
  if d.tmTm.isNil:
    failurePath = "body"
    failureReason = runtimePathDiagnostic(
      "definition has no checked body", failurePath)
    return nil
  let erased =
    try: ctx.eraseQ0ForCodegen(d.tmTm)
    except ValueError as e:
      failurePath = "body"
      failureReason = runtimePathDiagnostic(
        "quantity erasure failed: " & e.msg, failurePath)
      return nil
  let argsSym = ident"cgProcArgs"
  let bndSym = ident"cgProcBindings"
  let q0ArgsSym = ident"cgProcQ0Args"
  var formal = newNimNode(nnkFormalParams)
  formal.add(bindSym"Value")
  formal.add(newIdentDefs(argsSym,
    newTree(nnkBracketExpr, ident"seq", bindSym"Value"), newEmptyNode()))
  formal.add(newIdentDefs(bndSym, bindSym"RuntimeBindings", newEmptyNode()))
  formal.add(newIdentDefs(q0ArgsSym,
    newTree(nnkBracketExpr, ident"seq", bindSym"Value"),
    newTree(nnkPrefix, ident"@", newNimNode(nnkBracket))))
  var procNode = newNimNode(nnkProcDef)
  procNode.add(newTree(nnkPostfix, ident"*", ident(cgName(d.name))))
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  procNode.add(formal)
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  let accSym = genSym(nskVar, "cgAcc")
  let argIdxSym = genSym(nskVar, "cgArgIdx")
  let q0ArgIdxSym = genSym(nskVar, "cgQ0ArgIdx")
  let canBindSym = genSym(nskVar, "cgCanBind")
  let bodyCode =
    try: cg(ctx, erased, @[], bndSym)
    except CgUnsupported as e:
      # Operation-lowering failure inside the body (#805 row 8): the
      # structured path is the body unless the raising site knew a
      # signature position; presenters read the fields, not the prose.
      failurePath = if e.path.len > 0: e.path else: "body"
      failureSelfExplaining = e.selfExplaining
      failureReason = runtimePathDiagnostic(e.msg, failurePath)
      return nil
  var inner = newStmtList()
  inner.add(newVarStmt(accSym, bodyCode))
  inner.add(newVarStmt(argIdxSym, newLit(0)))
  inner.add(newVarStmt(q0ArgIdxSym, newLit(0)))
  inner.add(newVarStmt(canBindSym, newLit(true)))
  for qty in piQuantities(d.tyTm):
    var bindStmts = newStmtList()
    if qty == q0:
      let q0Witness = genSym(nskLet, "cgQ0Witness")
      let hasQ0Witness = newTree(nnkInfix, ident"<", q0ArgIdxSym,
        newCall(bindSym"len", q0ArgsSym))
      bindStmts.add(newLetStmt(q0Witness,
        newTree(nnkIfExpr,
          newTree(nnkElifBranch, hasQ0Witness,
            newTree(nnkBracketExpr, q0ArgsSym, q0ArgIdxSym)),
          newTree(nnkElse, newCall(bindSym"unitValue")))))
      bindStmts.add(newAssignment(accSym,
        newCall(bindSym"vCompiledAppWithBindings", accSym,
          q0Witness, bndSym)))
      bindStmts.add(newCall(bindSym"inc", q0ArgIdxSym))
    else:
      bindStmts.add(newAssignment(accSym,
        newCall(bindSym"vCompiledAppWithBindings", accSym,
          newTree(nnkBracketExpr, argsSym, argIdxSym), bndSym)))
      bindStmts.add(newCall(bindSym"inc", argIdxSym))
    let cond = if qty == q0:
      canBindSym
    else:
      newTree(nnkInfix, ident"and", canBindSym,
        newTree(nnkInfix, ident"<", argIdxSym,
          newCall(bindSym"len", argsSym)))
    var branches = newNimNode(nnkIfStmt)
    branches.add(newTree(nnkElifBranch, cond, bindStmts))
    if qty != q0:
      branches.add(newTree(nnkElse, newStmtList(
        newAssignment(canBindSym, newLit(false)))))
    inner.add(branches)
  let restSym = genSym(nskForVar, "cgExtraArgIdx")
  inner.add(newTree(nnkForStmt, restSym,
    newTree(nnkInfix, ident"..<", argIdxSym, newCall(bindSym"len", argsSym)),
    newStmtList(newAssignment(accSym,
      newCall(bindSym"vCompiledAppWithBindings", accSym,
        newTree(nnkBracketExpr, argsSym, restSym), bndSym)))))
  inner.add(accSym)
  # Source positions (issue #329 acceptance): runtime errors raised while
  # evaluating compiled code report the definition's source location.
  # locLine is the definition's line in the user's file (not the
  # elaborator's string-relative loc).
  procNode.setLineInfo(LineInfo(filename: locFile, line: locLine, column: 0))
  procNode.add(inner)
  procNode

proc compileDefProc*(d: ElabDef, ctx: var CodegenCtx,
                     locFile: string, locLine: int): NimNode =
  ## Compatibility entrypoint for callers that do not need fallback details.
  var ignoredReason = ""
  var ignoredPath = ""
  var ignoredSelfExplaining = false
  compileDefProcWithReason(d, ctx, locFile, locLine, ignoredReason,
    ignoredPath, ignoredSelfExplaining)

# ---------------------------------------------------------------------------
# Issue #330: representation-specialized tier.
#
# Definitions whose entire signature maps to plain host representations are
# compiled to procs that operate on those representations directly — no
# `Value` allocation, no interpreter dispatch, so Nim's optimizer sees real
# code. The typed wrapper calls the repr proc with the host arguments as-is
# (the boundary conversion becomes the identity); definitions outside the
# fragment keep the Phase 1 Value backend.
#
# v1 closed fragment: Eponym types mapped to Nim `int` via plain
# `runtimeType` (covers `Int` and its `tPrim` arithmetic).
# v2 adds `Nat` and `Bool`: `tNatLit` literals, canonical constructors
# (`zero`/`suc` as ints; `true`/`false` as ints or native bools according
# to the Bool mapping),
# and match-compiled eliminators (`natElim` as an iterative fold,
# `boolElim` as a conditional).
# v3 adds `Vec`/`List` as `seq[element]` and `Option` as `Option[element]`:
# the canonical constructors (`nil`/`cons`, `none`/`some`) build host
# collections, and match-compiled eliminators (`vecElim`/`listElim` as
# folds, `optionElim` as a conditional) consume them. Scalar int and opaque
# host elements are supported, as are nested Vecs and one non-dependent
# two-field Sigma layer over scalar/opaque leaves.
# ---------------------------------------------------------------------------

proc cgReprName*(defName: string): string =
  ## The emitted proc name for a representation-specialized definition.
  "eponymCompiledRepr_" & defName

proc reprKindOf(ctx: CodegenCtx, refId: int): ReprKind =
  ## The representation kind for a type/family refId. Raises CgUnsupported
  ## when the mapping is absent or outside the fragment.
  if refId notin ctx.reps:
    raise newException(CgUnsupported,
      "type has no runtime representation mapping")
  let m = ctx.reps[refId]
  if m.isPlainIntMapping:
    return repInt
  if m.isNativeBoolMapping:
    return repBool
  if m.isRuntimeVector or m.isRuntimeList:
    return repSeq
  if m.isRuntimeOption:
    return repOption
  if m.isRuntimeIndexedNat:
    return repIndexedNat
  if m.isRuntimeIndexedFamily:
    # A parameterized unindexed family (#867) is a transparent
    # node like an indexed one -- its layout template substitutes
    # per instantiation and the descriptor validator checks
    # payload domains -- while a parameter-free unindexed family
    # keeps the opaque transport it has always had. An unindexed
    # group member (#867) is a shared group node whose family tag
    # and fixed index 0 the boundary must check, so it is a
    # transparent node too.
    return if m.runtimeIndexedFamilyHasIndex or
        m.runtimeIndexedFamilyParameterCount > 0 or
        m.isRuntimeIndexedFamilyGroup: repIndexedNat
      else: repOpaque
  if m.isRuntimeCExpr:
    return repOpaque
  if m.isRuntimeVariant:
    raise newException(CgUnsupported,
      "RuntimeVariant mapping for '" & m.eponymName & "' supports the " &
      "checked Value boundary, but direct representation codegen does not " &
      "lower data-family constructors or eliminators")
  if m.isOpaqueIdentityMapping or m.isRuntimeCodec:
    # A codec-mapped type (#805 remainder (d)) enters the direct plan
    # as its declared host carrier, like an opaque identity mapping:
    # checked code transports the carrier but cannot inspect it --
    # constructors/eliminators of the family stay outside the
    # fragment and reject by name -- and the encoder/decoder pair
    # remains the trusted correspondence at the Value boundary,
    # which is what `classifyReprPlan` records as `rtcCodec` /
    # `rconvAdapting`. Before this, a codec position never entered
    # the plan at all: the definition fell to the Value tier (and
    # strict compilation rejected it) even when the body only
    # transported the value, and the `codec` trust class was
    # unreachable through admission. A `runtimeRecordTrusted`
    # mapping stays excluded: its generated codec promises
    # dependent field-relation checks at the wrapper (issue #401),
    # which the direct plan cannot yet discharge -- admitting it as
    # an opaque carrier silently dropped that validation
    # (dependent-record fields, #865, is where the plan learns it).
    return repOpaque
  if m.hasRecordCodec and refId in ctx.recordPlans:
    # A trusted dependent record (#865): the direct plan validates the
    # field obligations it can (Vec lengths against earlier fields,
    # scalar domains); relationships it cannot check remain the
    # declared trust opt-in, recorded in the trust lines.
    return repOpaque
  raise newException(CgUnsupported,
    "runtime representation outside the fragment")

proc recordFieldAccess*(hostType: NimNode, fieldName: string,
                        value: NimNode, index: int): NimNode =
  ## Host access for a record field (#865): a flat tuple mapping is
  ## indexed positionally (its field names need not match), an object
  ## mapping is accessed by the declared field name — the same
  ## correspondence the typed record codec already assumes.
  if hostType.kind == nnkTupleTy:
    newTree(nnkBracketExpr, copyNimTree(value), newLit(index))
  else:
    newDotExpr(copyNimTree(value), ident(fieldName))

proc recordFieldAccess*(rt: ReprType, value: NimNode, index: int): NimNode =
  recordFieldAccess(rt.hostType, rt.recordFields[index].name, value, index)

const sigmaMarkerRefId = -401
  ## Impossible refId used as the Sigma-bound-variable marker when opening
  ## a `tSi` codomain for representation selection (issue #401). `subst`
  ## leaves `tR` nodes alone, so the marker is never shifted or dropped.

proc reprScalarBoundaryGuard(ctx: CodegenCtx, eponymType: Term,
    value: NimNode, dischargeBool = false): NimNode =
  ## Plain-int Nat and Bool representations need domain checks at exported
  ## repr-proc boundaries, including scalar fields inside structural Sigma
  ## tuples. Int is intentionally unrestricted.
  ## `dischargeBool` (#805) omits the Bool canonicality guard: the body
  ## entry is only called by a typed wrapper whose adapter plan already
  ## converted each Bool leaf `bool -> 0/1`, canonical by construction,
  ## so re-validating it pays a second check for a discharged
  ## obligation. Nat is identity-surface and never discharged.
  if eponymType.isNil: return nil
  case eponymType.kind
  of tR:
    if eponymType.refId notin ctx.reps: return nil
    let mapping = ctx.reps[eponymType.refId]
    if not mapping.isPlainIntMapping: return nil
    case mapping.eponymName
    of "Nat": return newCall(bindSym"validateRuntimeNatPayload", value)
    of "Bool":
      if dischargeBool: return nil
      return newCall(bindSym"validateRuntimeBoolIntPayload", value)
    else: return nil
  of tSi:
    let firstValue = newTree(nnkBracketExpr, copyNimTree(value), newLit(0))
    let firstGuard = reprScalarBoundaryGuard(ctx, eponymType.dom, firstValue,
      dischargeBool)
    let secondType = subst(eponymType.scope.bdy, 0,
      Term(kind: tR, refId: sigmaMarkerRefId))
    let secondValue = newTree(nnkBracketExpr, copyNimTree(value), newLit(1))
    let secondGuard = reprScalarBoundaryGuard(ctx, secondType, secondValue,
      dischargeBool)
    if firstGuard.isNil and secondGuard.isNil: return nil
    result = newStmtList()
    if not firstGuard.isNil: result.add(firstGuard)
    if not secondGuard.isNil: result.add(secondGuard)
  else:
    return nil

proc reprTypeOf(ctx: CodegenCtx, t: Term, allowArray = false,
                typeVars: seq[NimNode] = @[], markerDepth = 0): ReprType
proc sameReprType(a, b: ReprType): bool
proc reprTypeMentionsMarker(t: Term, markerRefId: int): bool

proc compositionalCollectionElemSupported(ctx: CodegenCtx, rt: ReprType,
    ty: Term): bool =
  ## A collection constructor may contain another supported constructor.
  ## Keep the Eponym family and ReprType descriptor aligned at every step;
  ## do not infer List/Vec identity from their shared `seq` carrier.
  if ty.isNil: return false
  case rt.kind
  of repUnit, repInt, repBool, repOpaque:
    return true
  of repFunc:
    # `reprTypeOf` has already established the function's direct signature and
    # rejected codomains with live dependencies. Callable values have their
    # own collection operation and wrapper rules.
    return not rt.funcDom.isNil and not rt.funcCod.isNil
  of repOption, repSeq:
    if (rt.kind == repOption and rt.elem.isNil) or
        (rt.kind == repSeq and rt.elem.isNil):
      return false
    var head = ty
    var args: seq[Term] = @[]
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.kind != tR or head.refId notin ctx.reps: return false
    let mapping = ctx.reps[head.refId]
    if rt.kind == repOption:
      return mapping.isRuntimeOption and args.len == 1 and
        compositionalCollectionElemSupported(ctx, rt.elem[], args[0])
    if rt.isVector:
      return mapping.isRuntimeVector and args.len == 2 and
        compositionalCollectionElemSupported(ctx, rt.elem[], args[0])
    return mapping.isRuntimeList and args.len == 1 and
      compositionalCollectionElemSupported(ctx, rt.elem[], args[0])
  of repSigma:
    if ty.kind == tR and ty.refId in ctx.reps:
      let mapping = ctx.reps[ty.refId]
      if not mapping.isRuntimeCodec or mapping.runtimeProductFieldTypes.len == 0 or
          mapping.runtimeProductFieldTypes.len != rt.sigmaFields.len:
        return false
      for i, fieldTy in mapping.runtimeProductFieldTypes:
        if not compositionalCollectionElemSupported(ctx, rt.sigmaFields[i], fieldTy):
          return false
      return true
    if rt.sigmaFields.len != 2 or ty.kind != tSi: return false
    # Dependent Sigma admission (dependence only in Vec length indices
    # computable from the first component) is decided when the
    # descriptor is built; the boundary plan validates the length
    # against the first component.
    let secondType = subst(ty.scope.bdy, 0,
      Term(kind: tR, refId: rt.sigmaMarker))
    compositionalCollectionElemSupported(ctx, rt.sigmaFields[0], ty.dom) and
      compositionalCollectionElemSupported(ctx, rt.sigmaFields[1], secondType)
  of repIndexedNat:
    # Indexed-family element (#867): `reprTypeOf` already admitted the
    # index term (literal/direct/suc/add/mul/natMin/conditional
    # for Nat, literal/direct/not/conditional for Bool); the boundary plan validates each element's stored
    # index against it, so the element composes like any other
    # validating leaf. Keep the family aligned: the checked type must
    # be that family's application.
    var head = ty
    var args: seq[Term] = @[]
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    if head.kind != tR or head.refId notin ctx.reps: return false
    let mapping = ctx.reps[head.refId]
    (mapping.isRuntimeIndexedFamily or mapping.isRuntimeIndexedNat) and
      args.len == mapping.runtimeIndexedFamilyParameterCount +
        (if mapping.runtimeIndexedFamilyHasIndex or
            not mapping.isRuntimeIndexedFamily: 1 else: 0)
  of repArray:
    # Fixed-array element (a literal/static-length Vec nested in a
    # collection): the element descriptor recurses the same way; the
    # array length itself is static, so no length obligation arises.
    if rt.elem.isNil: return false
    var head = ty
    var args: seq[Term] = @[]
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.kind != tR or head.refId notin ctx.reps: return false
    let mapping = ctx.reps[head.refId]
    mapping.isRuntimeVector and args.len == 2 and
      compositionalCollectionElemSupported(ctx, rt.elem[], args[0])

proc reprTypeVarsAtEnv(ctx: CodegenCtx, env: seq[NimNode]): seq[NimNode] =
  ## Add slots for locally opened term binders that are visible to the
  ## representation emitter but absent from the enclosing definition's
  ## type-variable telescope.
  let localBinders = max(0, env.len - ctx.reprEnvBaseLen)
  newSeq[NimNode](localBinders) & ctx.reprTypeVars

proc collectionElemRepr(ctx: CodegenCtx, t: Term, what = "collection",
                         typeVars: seq[NimNode] = @[],
                         markerDepth = 0): ReprType =
  ## Require a recursively supported descriptor for every collection child.
  ## This lets existing constructors compose without adding a whitelist case
  ## for each List/Option/Vec nesting, while preserving separate indexed and
  ## dependent-Sigma admission rules.
  if t.isNil:
    raise newException(CgUnsupported,
      what & " element type outside the representation fragment")
  result = ctx.reprTypeOf(t, typeVars = typeVars, markerDepth = markerDepth)
  if not compositionalCollectionElemSupported(ctx, result, t):
    raise newException(CgUnsupported,
      what & " element type outside the compositional representation fragment")

proc reprTypeMentionsMarker(t: Term, markerRefId: int): bool =
  ## Does the marker reference survive anywhere in `t`? Used to detect a
  ## Sigma codomain whose live index positions mention the bound value.
  if t.isNil: return false
  case t.kind
  of tR: t.refId == markerRefId
  of tV: false
  of tPi, tSi, tLam:
    reprTypeMentionsMarker(t.dom, markerRefId) or
      reprTypeMentionsMarker(t.scope.bdy, markerRefId)
  of tPair:
    reprTypeMentionsMarker(t.pFst, markerRefId) or
      reprTypeMentionsMarker(t.pSnd, markerRefId) or
      reprTypeMentionsMarker(t.pScope.bdy, markerRefId)
  of tApp:
    reprTypeMentionsMarker(t.fn, markerRefId) or
      reprTypeMentionsMarker(t.arg, markerRefId)
  of tFst, tSnd, tAbsurd:
    reprTypeMentionsMarker(t.sub, markerRefId)
  of tC: false
  of tLet:
    reprTypeMentionsMarker(t.letVal, markerRefId) or
      reprTypeMentionsMarker(t.letTy, markerRefId) or
      reprTypeMentionsMarker(t.letScope.bdy, markerRefId)
  of tMeta:
    t.metaSpine.anyIt(reprTypeMentionsMarker(it, markerRefId))
  of tPrim:
    reprTypeMentionsMarker(t.primTy, markerRefId)
  else: false

proc reprTypeLiveMentionsMarker(rt: ReprType, markerRefId: int): bool =
  ## Does the marker survive in a *live* position of the representation?
  ## Opaque families drop their indices, so mentions there are harmless;
  ## only `Vec` length indices (checked at the boundary) are live.
  case rt.kind
  of repSeq:
    rt.isVector and reprTypeMentionsMarker(rt.index, markerRefId)
  of repIndexedNat:
    reprTypeMentionsMarker(rt.index, markerRefId)
  of repArray:
    false
  of repSigma:
    rt.sigmaFields.anyIt(reprTypeLiveMentionsMarker(it, markerRefId))
  of repFunc:
    reprTypeLiveMentionsMarker(rt.funcDom[], markerRefId) or
      reprTypeLiveMentionsMarker(rt.funcCod[], markerRefId)
  of repOpaque:
    rt.recordFields.anyIt(reprTypeLiveMentionsMarker(it.rt, markerRefId))
  else: false

proc reprLiveMarkerOnlyVecIndices(rt: ReprType, markerRefId: int): bool =
  ## A dependent Sigma is admitted when every live mention of its first
  ## component in the second component is a `Vec` length index or an
  ## indexed-family index (#867) whose value the boundary plan can
  ## compute from the first component's host value (see
  ## `sigmaIndexMarkerOk`, applied to both index languages by the
  ## admission sites): the tuple layout is then index-independent
  ## (`seq` carries no length, the family node carries its index) and
  ## the boundary plan validates each length/index against the first
  ## component. Other live positions remain fail-closed.
  case rt.kind
  of repSeq:
    (rt.elem.isNil or reprLiveMarkerOnlyVecIndices(rt.elem[], markerRefId))
  of repArray, repOption:
    rt.elem.isNil or reprLiveMarkerOnlyVecIndices(rt.elem[], markerRefId)
  of repSigma:
    rt.sigmaFields.allIt(reprLiveMarkerOnlyVecIndices(it, markerRefId))
  of repOpaque:
    rt.recordFields.allIt(reprLiveMarkerOnlyVecIndices(it.rt, markerRefId))
  of repFunc:
    reprLiveMarkerOnlyVecIndices(rt.funcDom[], markerRefId) and
      reprLiveMarkerOnlyVecIndices(rt.funcCod[], markerRefId)
  of repIndexedNat:
    true
  else:
    true

proc collectVecIndexTerms(rt: ReprType, terms: var seq[Term]) =
  ## Every `Vec` length index term and indexed-family index term
  ## (#867) in a representation descriptor: both are index positions
  ## a dependent Sigma/record admission must prove computable from
  ## the earlier component/field.
  case rt.kind
  of repIndexedNat:
    if not rt.index.isNil:
      terms.add(rt.index)
  of repSeq:
    if rt.isVector and not rt.index.isNil:
      terms.add(rt.index)
    if not rt.elem.isNil:
      collectVecIndexTerms(rt.elem[], terms)
  of repArray, repOption:
    if not rt.elem.isNil:
      collectVecIndexTerms(rt.elem[], terms)
  of repSigma:
    for field in rt.sigmaFields:
      collectVecIndexTerms(field, terms)
  of repOpaque:
    for field in rt.recordFields:
      collectVecIndexTerms(field.rt, terms)
  of repFunc:
    if not rt.funcDom.isNil:
      collectVecIndexTerms(rt.funcDom[], terms)
    if not rt.funcCod.isNil:
      collectVecIndexTerms(rt.funcCod[], terms)
  else:
    discard

proc natElimConstantMotive(ctx: CodegenCtx, motive: Term): string =
  ## The result type name of a `natElim` index whose motive is the
  ## constant `lam(k: Nat) => Nat` / `=> Bool` (#581 Gate 3), or
  ## "elim" for any other motive. The motive is never evaluated:
  ## the checker has already placed the fold in a Nat or Bool
  ## index position, so its result carrier is the canonical int
  ## either way, and a dependent or defined motive whose branches
  ## classify in the index language evaluates through the same
  ## fold. A motive whose result shape is not that carrier cannot
  ## occur in an index position the checker accepted.
  if motive.isNil or motive.kind != tLam: return "elim"
  let body = motive.scope.bdy
  if body.isNil or body.kind != tR or body.refId notin ctx.refs:
    return "elim"
  let name = ctx.refs[body.refId].name
  if name in ["Nat", "Bool"]: name else: "elim"

proc elimSpine(ctx: CodegenCtx, t: Term):
    tuple[headName: string, args: seq[Term]] =
  result = ("", @[])
  if t.isNil or t.kind != tApp: return
  var head = t
  var args: seq[Term] = @[]
  while not head.isNil and head.kind == tApp:
    args.add(head.arg)
    head = head.fn
  args.reverse()
  if head.isNil or head.kind != tR or head.refId notin ctx.refs:
    return
  result = (ctx.refs[head.refId].name, args)

proc natElimIndexParts(ctx: CodegenCtx, t: Term):
    tuple[resultName: string, zero, stepBody, scrut: Term] =
  ## Decompose a `natElim(motive, zero, lam(k) => lam(ih) => body,
  ## scrut)` index application, or resultName "" outside that shape.
  result = ("", nil, nil, nil)
  let (headName, args) = ctx.elimSpine(t)
  if headName != "natElim" or args.len != 4:
    return
  let step = args[2]
  if step.isNil or step.kind != tLam or step.scope.bdy.isNil or
      step.scope.bdy.kind != tLam:
    return
  result = (ctx.natElimConstantMotive(args[0]), args[1],
    step.scope.bdy.scope.bdy, args[3])

type ElimIndexParts* = object
  ## A non-`natElim` eliminator computing an index (#581 Gate 3):
  ## `optionElim`/`listElim`/`vecElim` over a denoted container
  ## value, or `eqElim` whose value is its base branch (every Eq
  ## proof computes to `refl`, so the dependent motive's result is
  ## the base, evaluable without the proof). The motive is never
  ## evaluated, as for `natElim`.
  head*: string
  elemIsBool*: bool
  elemIsGeneric*: bool
  zero*: Term       ## none/nil branch, or the eqElim base
  stepBody*: Term   ## some/cons branch body (nil for eqElim)
  scrut*: Term      ## denoted container value (nil for eqElim)

proc termMentionsVar(t: Term, idx: int): bool =
  ## Does `t` mention de Bruijn variable `idx`, accounting for
  ## binders inside `t`?
  if t.isNil: return false
  case t.kind
  of tV: t.idx == idx
  of tPi, tSi, tLam:
    termMentionsVar(t.dom, idx) or
      termMentionsVar(t.scope.bdy, idx + 1)
  of tPair:
    termMentionsVar(t.pFst, idx) or termMentionsVar(t.pSnd, idx) or
      termMentionsVar(t.pScope.bdy, idx + 1)
  of tApp:
    termMentionsVar(t.fn, idx) or termMentionsVar(t.arg, idx)
  of tFst, tSnd, tAbsurd:
    termMentionsVar(t.sub, idx)
  of tLet:
    termMentionsVar(t.letVal, idx) or termMentionsVar(t.letTy, idx) or
      termMentionsVar(t.letScope.bdy, idx + 1)
  of tMeta:
    t.metaSpine.anyIt(termMentionsVar(it, idx))
  else:
    false

proc elimIndexParts(ctx: CodegenCtx, t: Term): ElimIndexParts =
  ## Decompose an `optionElim`/`listElim`/`vecElim`/`eqElim` index
  ## application, or head "" outside those shapes. A seq step may
  ## mention the tail value in payload position (#581 Gate 3):
  ## the fold lowering materializes the suffix carrier.
  result = ElimIndexParts(head: "")
  let (headName, args) = ctx.elimSpine(t)
  case headName
  of "optionElim", "listElim":
    if args.len != 5: return
    let step = args[3]
    if step.isNil or step.kind != tLam: return
    var body = step.scope.bdy
    if headName == "listElim":
      if body.isNil or body.kind != tLam or body.scope.bdy.isNil or
          body.scope.bdy.kind != tLam:
        return
      body = body.scope.bdy.scope.bdy
    result.head = headName
    result.zero = args[2]
    result.stepBody = body
    result.scrut = args[4]
  of "vecElim":
    if args.len != 6: return
    let step = args[3]
    if step.isNil or step.kind != tLam or step.scope.bdy.isNil or
        step.scope.bdy.kind != tLam or
        step.scope.bdy.scope.bdy.isNil or
        step.scope.bdy.scope.bdy.kind != tLam:
      return
    let body = step.scope.bdy.scope.bdy.scope.bdy.scope.bdy
    result.head = headName
    result.zero = args[2]
    result.stepBody = body
    result.scrut = args[5]
  of "eqElim":
    if args.len != 6: return
    result.head = headName
    result.zero = args[3]
    return
  else:
    return
  let elemTy = args[0]
  if not elemTy.isNil and elemTy.kind == tR and
      elemTy.refId in ctx.refs and
      ctx.refs[elemTy.refId].name == "Bool":
    result.elemIsBool = true
  elif not elemTy.isNil and elemTy.kind == tV:
    result.elemIsGeneric = true

proc elimStepMentionsElem(parts: ElimIndexParts): bool =
  ## Does the step/some branch mention its element binder? A
  ## generic element type then has no known host carrier for the
  ## placeholder (a Bool instantiation would need `ord`), so
  ## classifiers reject that combination by name.
  if parts.stepBody.isNil: return false
  case parts.head
  of "optionElim": termMentionsVar(parts.stepBody, 0)
  of "listElim": termMentionsVar(parts.stepBody, 2)
  of "vecElim": termMentionsVar(parts.stepBody, 2)
  else: false

proc scrutineeDenoted(t: Term): bool =
  ## A container scrutinee the boundary already holds: a binder, a
  ## Sigma/record marker, or a projection chain rooted at one.
  if t.isNil: return false
  var root = t
  while not root.isNil and root.kind in {tFst, tSnd}:
    root = root.sub
  not root.isNil and (root.kind == tV or
    (root.kind == tR and root.refId <= -401))

proc payloadIndexArgTerm(ctx: CodegenCtx, t: Term): bool =
  ## A payload-typed index argument / compound container
  ## scrutinee term (#581 Gate 3): a denoted binder or projection,
  ## a built-in container constructor application over scalar or
  ## payload arguments (`cons Nat 1 xs`), or a defined-function
  ## application over scalar/payload/type arguments
  ## (`append Nat xs ys`). Evaluation compiles the term through
  ## the representation backend over carriers the boundary
  ## already holds; anything else (lambda, postulate head,
  ## eliminator) stays outside.
  if scrutineeDenoted(t): return true
  if t.isNil or t.kind != tApp: return false
  var head = t
  var args: seq[Term] = @[]
  while not head.isNil and head.kind == tApp:
    args.add(head.arg)
    head = head.fn
  args.reverse()
  if head.isNil or head.kind != tR or head.refId notin ctx.refs:
    return false
  let entry = ctx.refs[head.refId]
  if entry.kind == cgkCtor:
    if entry.name notin ["cons", "nil", "some", "none"]:
      return false
  elif entry.kind != cgkDefn:
    return false
  for arg in args:
    if arg.isNil: return false
    if scrutineeDenoted(arg) or ctx.payloadIndexArgTerm(arg):
      continue
    # Scalar or type argument: literal, constructor, arithmetic,
    # or a type expression (its head is a family/parameter).
    case arg.kind
    of tNatLit, tV, tType:
      continue
    of tR:
      continue
    of tApp:
      var argHead = arg
      while not argHead.isNil and argHead.kind == tApp:
        argHead = argHead.fn
      if argHead.isNil or argHead.kind notin {tR, tV}:
        return false
    of tPi, tSi, tLam:
      continue # type argument
    else:
      return false
  true

proc sigmaIndexMarkerOk(ctx: CodegenCtx, t: Term, markerRefId: int,
                        bareOk, projOk: bool, scrutOk = false): bool =
  ## May this `Vec` length index mention a dependent Sigma's bound
  ## value? The boundary plan evaluates the index against the first
  ## component's host value, so the mention must denote a Nat leaf of
  ## that value by structural means only: the value itself when the
  ## first component is a runtime Nat (`bareOk`), or a `fst`/`snd`
  ## projection chain rooted at it when the first component is a Sigma
  ## tuple (`projOk`) — in each case under Nat arithmetic
  ## (`suc`/`add`/`mul`/`natMin`, `not`, or a `boolElim`
  ## conditional over a Bool leaf), or the bound value itself as
  ## an `optionElim`/`listElim`/`vecElim` scrutinee when the first
  ## component is a container the boundary already holds
  ## (`scrutOk`), or an `eqElim` base mentioning it. The checker
  ## guarantees a projection chain used as a length index lands on
  ## a Nat leaf. Stored-callback applications over the bound value
  ## stay fail-closed: boundary validation does not run host code
  ## to learn the expected length.
  if t.isNil: return true
  case t.kind
  of tR:
    t.refId != markerRefId or bareOk
  of tNatLit, tInt, tV:
    true
  of tFst, tSnd:
    if projOk:
      var root = t.sub
      while not root.isNil and root.kind in {tFst, tSnd}:
        root = root.sub
      if not root.isNil and root.kind == tR and
          root.refId == markerRefId:
        return true
    ctx.sigmaIndexMarkerOk(t.sub, markerRefId, bareOk, projOk, scrutOk)
  of tApp:
    var head = t
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if not head.isNil and head.kind == tR and head.refId in ctx.refs and
        ((ctx.refs[head.refId].name in ["suc", "not"] and
          args.len == 1) or
         (ctx.refs[head.refId].name in ["add", "mul", "natMin"] and
          args.len == 2)):
      return args.allIt(ctx.sigmaIndexMarkerOk(it, markerRefId,
        bareOk, projOk, scrutOk))
    if not head.isNil and head.kind == tR and head.refId in ctx.refs and
        ((ctx.refs[head.refId].name == "boolElim" and args.len == 4) or
         (ctx.refs[head.refId].name == "ifThenElse" and
          args.len in {3, 4})):
      # Conditional index (#867): the boundary evaluates it as host
      # arithmetic over the first component's Bool leaf, the same
      # checked evaluation the descriptor conditional performs; no
      # checked code runs. The motive/type argument carries no
      # marker dependence that matters (it is not evaluated).
      let parts = if ctx.refs[head.refId].name == "boolElim":
          @[args[1], args[2], args[3]]
        else:
          @[args[^3], args[^2], args[^1]]
      return parts.allIt(ctx.sigmaIndexMarkerOk(it, markerRefId,
        bareOk, projOk, scrutOk))
    let elim = ctx.natElimIndexParts(t)
    if elim.resultName != "":
      # Eliminator-computed index (#581 Gate 3): the motive is not
      # evaluated, so the fold evaluates from the bound value's
      # host value through the shared plan; zero/step/scrutinee
      # mentions of the marker must each denote as in the
      # arithmetic language. The step body's
      # predecessor/induction-hypothesis binders are de Bruijn
      # leaves, not marker mentions.
      return ctx.sigmaIndexMarkerOk(elim.zero, markerRefId, bareOk,
          projOk, scrutOk) and
        ctx.sigmaIndexMarkerOk(elim.stepBody, markerRefId, bareOk,
          projOk, scrutOk) and
        ctx.sigmaIndexMarkerOk(elim.scrut, markerRefId, bareOk,
          projOk, scrutOk)
    let otherElim = ctx.elimIndexParts(t)
    if otherElim.head == "eqElim":
      # The base is the value; motive, endpoints, and proof are
      # not evaluated, so marker mentions there do not matter.
      return ctx.sigmaIndexMarkerOk(otherElim.zero, markerRefId,
        bareOk, projOk, scrutOk)
    if otherElim.head != "":
      # Container eliminator over a denoted value: branches
      # mention the marker as in the arithmetic language, and
      # the scrutinee denotes the bound container itself (or a
      # projection of it, or another denoted binder).
      if otherElim.elemIsGeneric and
          elimStepMentionsElem(otherElim):
        return false
      let scrutIsMarker = not otherElim.scrut.isNil and
        otherElim.scrut.kind == tR and
        otherElim.scrut.refId == markerRefId
      return ctx.sigmaIndexMarkerOk(otherElim.zero, markerRefId,
          bareOk, projOk, scrutOk) and
        ctx.sigmaIndexMarkerOk(otherElim.stepBody, markerRefId,
          bareOk, projOk, scrutOk) and
        (if scrutIsMarker: scrutOk
         else: ctx.sigmaIndexMarkerOk(otherElim.scrut, markerRefId,
           bareOk, projOk, scrutOk))
    if not head.isNil and head.kind == tR and head.refId in ctx.refs and
        ctx.refs[head.refId].kind == cgkDefn:
      # Defined-function index over the bound value (#581):
      # `length xs` where xs is the container binder. The
      # boundary plan calls the callee's compiled representation
      # proc over the argument's host carrier, the same
      # evaluation descriptor defined-function indices use; a
      # bare marker argument denotes that carrier when the
      # binder is a container (scrutOk) or scalar (bareOk).
      return args.allIt(ctx.sigmaIndexMarkerOk(it, markerRefId,
        bareOk or scrutOk, projOk, scrutOk))
    not reprTypeMentionsMarker(t, markerRefId)
  else:
    not reprTypeMentionsMarker(t, markerRefId)

type SigmaMarkerEnv* = Table[int, int]
  ## Marker refId -> position in a boundary-check environment (appended
  ## after the Pi binders, so existing de Bruijn indices are unchanged).
  ## Each dependent Sigma node records where its first component's host
  ## value sits, so Vec length indices mentioning it can be evaluated.

proc resolveSigmaMarkers(t: Term, markers: SigmaMarkerEnv): Term =
  ## Replace Sigma-bound-variable markers in an index term with the de
  ## Bruijn positions of the corresponding first-component values.
  if t.isNil or markers.len == 0: return t
  case t.kind
  of tR:
    if t.refId in markers: vv(markers[t.refId]) else: t
  of tPi, tSi, tLam:
    mkBinder(t.kind, resolveSigmaMarkers(t.dom, markers),
      Scope(adv: t.scope.adv,
            bdy: resolveSigmaMarkers(t.scope.bdy, markers)),
      t.impl, t.qty, t.peg)
  of tPair:
    tmPair(resolveSigmaMarkers(t.pFst, markers),
           resolveSigmaMarkers(t.pSnd, markers), t.pScope.adv,
           resolveSigmaMarkers(t.pScope.bdy, markers))
  of tApp:
    tmApp(resolveSigmaMarkers(t.fn, markers),
          resolveSigmaMarkers(t.arg, markers))
  of tFst: tmFst(resolveSigmaMarkers(t.sub, markers))
  of tSnd: tmSnd(resolveSigmaMarkers(t.sub, markers))
  of tAbsurd: tmAbsurd(resolveSigmaMarkers(t.sub, markers))
  of tLet:
    tmLet(resolveSigmaMarkers(t.letVal, markers),
          resolveSigmaMarkers(t.letTy, markers), t.letScope.adv,
          resolveSigmaMarkers(t.letScope.bdy, markers))
  of tMeta:
    tmMeta(t.metaId, t.metaSpine.mapIt(resolveSigmaMarkers(it, markers)))
  of tPrim:
    Term(kind: tPrim, primOp: t.primOp,
         primTy: resolveSigmaMarkers(t.primTy, markers))
  else: t

proc offsetSigmaMarkers(markers: SigmaMarkerEnv, by: int): SigmaMarkerEnv =
  result = initTable[int, int]()
  for k, v in markers: result[k] = v + by

proc isRuntimeBoolIndexTerm(ctx: CodegenCtx, term: Term): bool

proc isIndexTypeArgument(ctx: CodegenCtx, term: Term): bool =
  ## A type argument in a generic defined-function index spine
  ## (`gDbl Nat n`, #581): a type former reference or an applied
  ## type former. Shape-only admission; the lowering drops it via
  ## the callee's recorded type-binder positions, and a value
  ## argument mistaken for one fails closed there.
  if term.isNil: return false
  var head = term
  while not head.isNil and head.kind == tApp:
    head = head.fn
  not head.isNil and (head.kind == tType or
    (head.kind == tR and head.refId in ctx.refs and
     ctx.refs[head.refId].kind == cgkPostulate))

proc isRuntimeNatIndexTerm(ctx: CodegenCtx, term: Term): bool =
  ## The indexed-family host layout erases the index, but checked wrappers
  ## still need a runtime expression for its expected value. Keep that
  ## expression language deliberately small and bounded.
  if term.isNil: return false
  case term.kind
  of tV, tNatLit:
    return true
  of tFst, tSnd:
    # A Nat leaf projected from a dependent Sigma/record marker
    # (`Fam[fst q]`), mirroring the Vec length language, or from
    # an enclosing Sigma binder (`Fam[fst s]` in a deep container
    # IH type): the boundary plan already classifies projection
    # chains rooted at a recorded binder.
    var root = term.sub
    while not root.isNil and root.kind in {tFst, tSnd}:
      root = root.sub
    return not root.isNil and (root.kind == tV or
      (root.kind == tR and root.refId <= -401))
  of tR:
    return term.refId <= -401 or
      (term.refId in ctx.refs and ctx.refs[term.refId].name == "zero")
  of tApp:
    var head = term
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tR or head.refId notin ctx.refs:
      return false
    case ctx.refs[head.refId].name
    of "suc":
      return args.len == 1 and ctx.isRuntimeNatIndexTerm(args[0])
    of "add", "mul", "natMin":
      return args.len == 2 and ctx.isRuntimeNatIndexTerm(args[0]) and
        ctx.isRuntimeNatIndexTerm(args[1])
    of "boolElim":
      return args.len == 4 and ctx.isRuntimeBoolIndexTerm(args[3]) and
        ctx.isRuntimeNatIndexTerm(args[1]) and
        ctx.isRuntimeNatIndexTerm(args[2])
    of "ifThenElse":
      return args.len in {3, 4} and
        ctx.isRuntimeBoolIndexTerm(args[^3]) and
        ctx.isRuntimeNatIndexTerm(args[^2]) and
        ctx.isRuntimeNatIndexTerm(args[^1])
    of "natElim":
      # Eliminator-computed index (#581 Gate 3): branches and
      # scrutinee in the index language, motive not evaluated;
      # the expected index folds at the boundary through the plan.
      let elim = ctx.natElimIndexParts(term)
      return elim.resultName in ["Nat", "elim"] and
        ctx.isRuntimeNatIndexTerm(elim.zero) and
        ctx.isRuntimeNatIndexTerm(elim.stepBody) and
        ctx.isRuntimeNatIndexTerm(elim.scrut)
    of "optionElim", "listElim", "vecElim", "eqElim":
      let elim = ctx.elimIndexParts(term)
      if elim.head == "": return false
      if elim.head == "eqElim":
        return ctx.isRuntimeNatIndexTerm(elim.zero)
      return ctx.payloadIndexArgTerm(elim.scrut) and
        not (elim.elemIsGeneric and elimStepMentionsElem(elim)) and
        ctx.isRuntimeNatIndexTerm(elim.zero) and
        ctx.isRuntimeNatIndexTerm(elim.stepBody)
    else:
      # Defined-function index (#867): `DFam[dbl(n)]` evaluates
      # through the callee's compiled representation proc at the
      # boundary, like a Vec length index. Admission is shape-only
      # here; an uncompiled or generic callee fails closed by name
      # where the expected index is lowered.
      return ctx.refs[head.refId].kind == cgkDefn and
        args.allIt(ctx.isRuntimeNatIndexTerm(it) or
          ctx.isRuntimeBoolIndexTerm(it) or
          ctx.isIndexTypeArgument(it) or
          ctx.payloadIndexArgTerm(it))
  else:
    return false

proc isRuntimeBoolIndexTerm(ctx: CodegenCtx, term: Term): bool =
  ## Bool family index language (#867): the literal constructors, a
  ## direct Bool binder, `not`, a `boolElim` conditional, a
  ## Bool-result defined function (arguments in either index
  ## language), or a dependent Sigma/record marker (or a Bool leaf
  ## projected from one), mirroring the descriptor derivation.
  if term.isNil: return false
  case term.kind
  of tV:
    true
  of tFst, tSnd:
    var root = term.sub
    while not root.isNil and root.kind in {tFst, tSnd}:
      root = root.sub
    not root.isNil and (root.kind == tV or
      (root.kind == tR and root.refId <= -401))
  of tR:
    term.refId <= -401 or
      (term.refId in ctx.refs and
        ctx.refs[term.refId].name in ["true", "false"] and
        ctx.refs[term.refId].famRefId in ctx.reps and
        ctx.reps[ctx.refs[term.refId].famRefId].eponymName == "Bool")
  of tApp:
    var head = term
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tR or head.refId notin ctx.refs:
      return false
    case ctx.refs[head.refId].name
    of "not":
      args.len == 1 and ctx.isRuntimeBoolIndexTerm(args[0])
    of "boolElim":
      args.len == 4 and ctx.isRuntimeBoolIndexTerm(args[3]) and
        ctx.isRuntimeBoolIndexTerm(args[1]) and
        ctx.isRuntimeBoolIndexTerm(args[2])
    of "ifThenElse":
      args.len in {3, 4} and ctx.isRuntimeBoolIndexTerm(args[^3]) and
        ctx.isRuntimeBoolIndexTerm(args[^2]) and
        ctx.isRuntimeBoolIndexTerm(args[^1])
    of "natElim":
      let elim = ctx.natElimIndexParts(term)
      elim.resultName in ["Bool", "elim"] and
        ctx.isRuntimeBoolIndexTerm(elim.zero) and
        ctx.isRuntimeBoolIndexTerm(elim.stepBody) and
        ctx.isRuntimeNatIndexTerm(elim.scrut)
    of "optionElim", "listElim", "vecElim", "eqElim":
      let elim = ctx.elimIndexParts(term)
      if elim.head == "": return false
      if elim.head == "eqElim":
        return ctx.isRuntimeBoolIndexTerm(elim.zero)
      ctx.payloadIndexArgTerm(elim.scrut) and
        not (elim.elemIsGeneric and elimStepMentionsElem(elim)) and
        ctx.isRuntimeBoolIndexTerm(elim.zero) and
        ctx.isRuntimeBoolIndexTerm(elim.stepBody)
    else:
      # Defined-function index (#867): `BFlag[negB(b)]` /
      # `BFlag[isZero(n)]` evaluate through the callee's compiled
      # representation proc at the boundary. Admission is
      # shape-only here; an uncompiled or generic callee fails
      # closed by name where the expected index is lowered.
      ctx.refs[head.refId].kind == cgkDefn and
        args.allIt(ctx.isRuntimeBoolIndexTerm(it) or
          ctx.isRuntimeNatIndexTerm(it) or
          ctx.isIndexTypeArgument(it) or
          ctx.payloadIndexArgTerm(it))
  else:
    false

proc appendRuntimeScalarChecks(ctx: CodegenCtx, eponymType: Term,
                               value: NimNode, checks: NimNode,
                               dischargeBool = false) =
  ## Emit checks for built-in scalar domains nested in Sigma and collection
  ## values. Collection shape checks are emitted separately.
  ## `dischargeBool` is the body-entry variant (#805): Bool leaves the
  ## typed wrapper already converted are not re-validated.
  if eponymType.isNil: return
  case eponymType.kind
  of tR:
    if eponymType.refId in ctx.recordPlans and
        eponymType.refId in ctx.reps:
      # Mapped record (#865): scalar domains of the fields, in order.
      let hostType = ctx.reps[eponymType.refId].nimType
      for i, f in ctx.recordPlans[eponymType.refId]:
        ctx.appendRuntimeScalarChecks(f.ty,
          recordFieldAccess(hostType, f.name, value, i), checks,
          dischargeBool)
      return
    if eponymType.refId in ctx.reps:
      let mapping = ctx.reps[eponymType.refId]
      if mapping.isRuntimeCodec and mapping.runtimeProductFieldTypes.len > 0:
        for i, fieldType in mapping.runtimeProductFieldTypes:
          let fieldValue = newTree(nnkBracketExpr, copyNimTree(value), newLit(i))
          ctx.appendRuntimeScalarChecks(fieldType, fieldValue, checks,
                                        dischargeBool)
        return
    let guard = reprScalarBoundaryGuard(ctx, eponymType, value, dischargeBool)
    if not guard.isNil: checks.add(guard)
  of tSi:
    let first = newTree(nnkBracketExpr, value, newLit(0))
    ctx.appendRuntimeScalarChecks(eponymType.dom, first, checks, dischargeBool)
    let secondType = subst(eponymType.scope.bdy, 0,
      Term(kind: tR, refId: sigmaMarkerRefId))
    let second = newTree(nnkBracketExpr, value, newLit(1))
    ctx.appendRuntimeScalarChecks(secondType, second, checks, dischargeBool)
  of tApp:
    var head = eponymType
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if not head.isNil and head.kind == tR and head.refId in ctx.reps:
      let mapping = ctx.reps[head.refId]
      if (mapping.isRuntimeVector and args.len == 2) or
          (mapping.isRuntimeList and args.len == 1):
        let item = genSym(nskForVar, "cgCollectionSigmaItem")
        let nestedChecks = newStmtList()
        ctx.appendRuntimeScalarChecks(args[0], item, nestedChecks,
          dischargeBool)
        if nestedChecks.len > 0:
          checks.add(newTree(nnkForStmt, item, copyNimTree(value),
            nestedChecks))
      elif mapping.isRuntimeOption and args.len == 1:
        let nestedChecks = newStmtList()
        let item = newDotExpr(copyNimTree(value), ident"get")
        ctx.appendRuntimeScalarChecks(args[0], item, nestedChecks,
          dischargeBool)
        if nestedChecks.len > 0:
          checks.add(newTree(nnkIfStmt,
            newTree(nnkElifBranch,
              newDotExpr(copyNimTree(value), ident"isSome"), nestedChecks)))
  else:
    discard

proc indexedPayloadScalarCheck(ctx: CodegenCtx, surfaceType,
    value: NimNode): NimNode =
  ## Scalar-domain check for one indexed-family payload field, from its
  ## recorded surface type: plain-int Nat/Bool leaves through the
  ## structural containers. Mirrors the typed guard's payload walk;
  ## opaque/custom payloads stay trusted.
  if surfaceType.isNil: return nil
  var head = surfaceType
  var args: seq[NimNode] = @[]
  if head.kind == nnkBracketExpr and head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  elif head.kind in {nnkCall, nnkCommand} and head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  if head.kind notin {nnkIdent, nnkSym}: return nil
  let name = $head
  if name in ["Nat", "Bool"] and args.len == 0:
    for _, m in ctx.reps.pairs:
      if m.eponymName == name and m.isPlainIntMapping:
        return newCall(
          if name == "Nat": bindSym"validateRuntimeNatPayload"
          else: bindSym"validateRuntimeBoolIntPayload", value)
    return nil
  for _, m in ctx.reps.pairs:
    if m.eponymName != name: continue
    if (m.isRuntimeList and args.len == 1) or
        (m.isRuntimeVector and args.len == 2):
      let item = genSym(nskForVar, "cgIndexedPayloadItem")
      let nested = ctx.indexedPayloadScalarCheck(args[0], item)
      if nested.isNil: return nil
      return newTree(nnkForStmt, item, copyNimTree(value),
        newStmtList(nested))
    if m.isRuntimeOption and args.len == 1:
      let nested = ctx.indexedPayloadScalarCheck(args[0],
        newDotExpr(copyNimTree(value), ident"get"))
      if nested.isNil: return nil
      return newTree(nnkIfStmt, newTree(nnkElifBranch,
        newDotExpr(copyNimTree(value), ident"isSome"),
        newStmtList(nested)))
  if name == "Sig" and args.len == 2:
    let firstType = if args[0].kind == nnkExprColonExpr and
        args[0].len == 2: args[0][1] else: args[0]
    let first = ctx.indexedPayloadScalarCheck(firstType,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(0)))
    let second = ctx.indexedPayloadScalarCheck(args[1],
      newTree(nnkBracketExpr, copyNimTree(value), newLit(1)))
    if first.isNil and second.isNil: return nil
    result = newStmtList()
    if not first.isNil: result.add(first)
    if not second.isNil: result.add(second)
    return
  nil

proc indexedParameterSurfaceType(ctx: CodegenCtx, term: Term): NimNode =
  ## Surface spelling of a parameterized family's instantiation
  ## argument, for payload scalar-domain checks against the
  ## instantiation (`PFam[Nat, n]` payloads are Nat leaves). A type
  ## variable instantiation has no surface scalar domain here; the
  ## specializing boundary validates.
  if term.isNil: return nil
  case term.kind
  of tR:
    if term.refId in ctx.refs: return ident(ctx.refs[term.refId].name)
    elif term.refId in ctx.reps:
      return ident(ctx.reps[term.refId].eponymName)
    else: return nil
  of tApp:
    var head = term
    var args: seq[Term] = @[]
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    let headNode = ctx.indexedParameterSurfaceType(head)
    if headNode.isNil: return nil
    result = newTree(nnkBracketExpr, headNode)
    for arg in args:
      let argNode = ctx.indexedParameterSurfaceType(arg)
      if argNode.isNil: return nil
      result.add(argNode)
  of tNatLit:
    return newLit(int(term.natLitVal))
  else:
    return nil

proc wrapperPayloadValidationCode(ctx: ptr CodegenCtx,
    info: WrapperLayerInfo, node: NimNode,
    ctorIndex: int): NimNode

proc externalContainerLeafValidatorCode(ctx: CodegenCtx,
    externalName: string, elem, expected: NimNode): NimNode
  ## Forward: defined below the direct validator it recurses
  ## through; validates one container-of-other-family leaf
  ## (#581) at its descriptor expected index.

proc descriptorStoredIndexCode(ctx: CodegenCtx,
    mapping: HostRuntimeType, node: NimNode,
    expr: RuntimeNatIndexExpr,
    sigmaLeafPosition = -1, sigmaLeafValue: NimNode = nil,
    ctorIndex = -1): NimNode =
  ## The Sigma binder leaf of a nested container payload
  ## (#581) reads the stored other component instead of a
  ## scalar argument. A payload leaf (#581) reads the stored
  ## payload field of constructor `ctorIndex`.
  let nativeBool = ctx.hasNativeBoolMapping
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
    let fieldIndex = mapping
      .runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
      .find(expr.argumentPosition)
    if fieldIndex < 0: return nil
    var payload = newCall(bindSym"runtimeIndexedFamilyPayload", node)
    for _ in 0 ..< ctorIndex:
      payload = newDotExpr(payload, ident"b")
    if ctorIndex < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
      payload = newDotExpr(payload, ident"a")
    newDotExpr(payload, ident("field" & $fieldIndex))
  of rnieSuc, rnieNot:
    if expr.operand.isNil: return nil
    let operand = descriptorStoredIndexCode(ctx, mapping, node, expr.operand[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if operand.isNil: return nil
    if expr.kind == rnieSuc:
      newCall(bindSym"natIndexSucc", operand)
    else:
      newCall(bindSym"boolIndexNot", operand)
  of rnieAdd, rnieMul, rnieMin:
    if expr.left.isNil or expr.right.isNil: return nil
    let left = descriptorStoredIndexCode(ctx, mapping, node, expr.left[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let right = descriptorStoredIndexCode(ctx, mapping, node, expr.right[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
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
    let condition = descriptorStoredIndexCode(ctx, mapping, node, expr.condition[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let thenIndex = descriptorStoredIndexCode(ctx, mapping, node, expr.thenIndex[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let elseIndex = descriptorStoredIndexCode(ctx, mapping, node, expr.elseIndex[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if condition.isNil or thenIndex.isNil or elseIndex.isNil:
      return nil
    newCall(bindSym"natIndexCond", condition, thenIndex, elseIndex)
  of rnieCall:
    # Defined-function index (#867): evaluate through the callee's
    # compiled representation proc, seeded into the block closure
    # from the descriptor. Absent a compiled proc the descriptor
    # cannot be threaded and the caller fails closed.
    if expr.calleeRefId notin ctx.reprProcs: return nil
    if ctx.reprProcs[expr.calleeRefId].bodyOnlyGeneric: return nil
    var call = newCall(ident(ctx.reprProcs[expr.calleeRefId].name))
    for i, arg in expr.callArgs:
      if arg.isNil: return nil
      let argCode = descriptorStoredIndexCode(ctx, mapping, node, arg[], sigmaLeafPosition, sigmaLeafValue, ctorIndex)
      if argCode.isNil: return nil
      call.add(definedIndexCallArgCode(nativeBool,
        i < expr.callArgIsBool.len and expr.callArgIsBool[i], argCode))
    definedIndexCallResultCode(nativeBool,
      expr.callResultIsBool, call, expr.callResultIsPayload)
  of rnieConstructor:
    var argCodes: seq[NimNode] = @[]
    for arg in expr.ctorArgs:
      if arg.isNil: return nil
      let argCode = descriptorStoredIndexCode(ctx, mapping, node, arg[], sigmaLeafPosition,
        sigmaLeafValue, ctorIndex)
      if argCode.isNil: return nil
      argCodes.add(argCode)
    descriptorConstructorCode(expr, argCodes, nativeBool)
  of rniePlaceholder:
    ident(expr.placeholderName)
  of rnieElim:
    if expr.elimZero.isNil: return nil
    let zero = descriptorStoredIndexCode(ctx, mapping, node, expr.elimZero[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if zero.isNil: return nil
    if expr.elimHead == "eqElim": return zero
    if expr.elimStep.isNil or expr.elimScrut.isNil: return nil
    let step = descriptorStoredIndexCode(ctx, mapping, node, expr.elimStep[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    let scrut = descriptorStoredIndexCode(ctx, mapping, node, expr.elimScrut[],
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
    if step.isNil or scrut.isNil: return nil
    descriptorElimCode(expr, zero, step, scrut)

proc indexedFamilyValidatorCall(ctx: CodegenCtx, mapping: HostRuntimeType,
    value, expected: NimNode, nodeType: NimNode = nil,
    parameterSurfaceTypes: seq[NimNode] = @[]): NimNode =
  ## Direct-entry validation of one indexed-family node (#867): the
  ## same descriptor walk the typed guard generates -- shallow
  ## tag/index/family check, descriptor result/child index match,
  ## payload scalar domains, Vec/Mat payload lengths, recursive
  ## children. Before containers of indexed families were admitted,
  ## the direct entry validated no index at all: a wrong-index value
  ## passed `eponymCompiledRepr_<name>` unchecked and only the typed
  ## wrapper's top-level guard (or an eliminator fold) caught it.
  ## Returns nil when the descriptor cannot be threaded (the caller
  ## fails closed).
  proc intArray(values: seq[int]): NimNode =
    ## Descriptor tables as array literals, not seqs: the
    ## shallow validator takes openArray, and a seq literal
    ## would heap-allocate the table on every node of every
    ## validation walk (Gate 4: ~280 ns/node, mostly this).
    result = newNimNode(nnkBracket)
    for item in values: result.add(newLit(item))
  let nativeBool = ctx.hasNativeBoolMapping
  proc storedIndex(node: NimNode, expr: RuntimeNatIndexExpr,
      sigmaLeafPosition = -1, sigmaLeafValue: NimNode = nil,
      ctorIndex = -1): NimNode =
    descriptorStoredIndexCode(ctx, mapping, node, expr,
      sigmaLeafPosition, sigmaLeafValue, ctorIndex)
  let validateName = genSym(nskProc, "validateIndexedFamilyDirect")
  let nodeSym = genSym(nskParam, "indexedFamilyDirectNode")
  let expectedSym = genSym(nskParam, "indexedFamilyDirectIndex")
  let expectedFamilySym = genSym(nskParam, "indexedFamilyDirectFamily")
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
  var body = if mapping.isRuntimeIndexedFamilyGroup:
    newStmtList(newCall(
      bindSym"validateRuntimeIndexedFamilyGroupValueShallow", nodeSym,
      expectedFamilySym, expectedSym, familyTagsAst, fixedIndices,
      childCountsAst, childFamilyTagsAst))
  else:
    newStmtList(newCall(
      bindSym"validateRuntimeIndexedFamilyValueShallow", nodeSym,
      expectedSym, fixedIndices, childCountsAst))
  var validatorMappingRef: ref HostRuntimeType
  var dispatch = newNimNode(nnkCaseStmt)
  dispatch.add(newCall(bindSym"runtimeIndexedFamilyConstructor", nodeSym))
  for ctorIndex in 0 ..< mapping.runtimeIndexedFamilyConstructorNames.len:
    var branch = newStmtList()
    let descriptorResultIndex = storedIndex(nodeSym,
      mapping.runtimeIndexedFamilyResultIndices[ctorIndex],
      ctorIndex = ctorIndex)
    if descriptorResultIndex.isNil: return nil
    branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=",
        newCall(bindSym"runtimeIndexedFamilyIndex", nodeSym),
        descriptorResultIndex),
      newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
        ident"ValueError", newLit(
          "runtime indexed-family result index does not match its descriptor")))))))
    var payload = newCall(bindSym"runtimeIndexedFamilyPayload", nodeSym)
    for _ in 0 ..< ctorIndex:
      payload = newDotExpr(payload, ident"b")
    if ctorIndex < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
      payload = newDotExpr(payload, ident"a")
    for fieldIndex, fieldType in
        mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex]:
      let field = newDotExpr(copyNimTree(payload),
        ident("field" & $fieldIndex))
      # Higher-order payload (#581): the produced value
      # validates per invocation at read sites; a nil stored
      # closure rejects at this boundary.
      if fieldIndex in
          mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
            ctorIndex]:
        branch.add(hoPayloadNilCheckCode(field))
        continue
      # Container payload storage is erased (element seq), not
      # the surface type: no scalar walk here; the container
      # walk below validates elements and the Sigma other
      # component.
      if fieldIndex in
          mapping.runtimeIndexedFamilyContainerPayloadFieldIndices[
            ctorIndex]:
        continue
      let instantiatedFieldType = if parameterSurfaceTypes.len == 0:
          fieldType
        else: substIndexedFamilyParameterNames(fieldType,
          mapping.runtimeIndexedFamilyParameterNames,
          parameterSurfaceTypes)
      let scalarCheck = ctx.indexedPayloadScalarCheck(
        instantiatedFieldType, field)
      if not scalarCheck.isNil: branch.add(scalarCheck)
      # Standalone wrapper boundary (#581 dependent Sigma):
      # a member-container payload field (`Sig(m: Nat,
      # Vec A m)`) is not a container payload and no chain
      # walk runs here, so this validator owns its Vec
      # length / canonical obligation. (Leaf indices at the
      # instantiated parameter type are the typed guard's
      # job: the direct entry has no binder for them.)
      if mapping.runtimeIndexedFamilyParameterCount > 0 and
          nimNodeMentionsName(fieldType, "Vec"):
        if validatorMappingRef.isNil:
          validatorMappingRef = new HostRuntimeType
          validatorMappingRef[] = mapping
        for memberPos in 0 ..<
            mapping.runtimeIndexedFamilyParameterNames.len:
          let shape = wrapperFieldShape(validatorMappingRef,
            ctorIndex, fieldIndex, memberPos)
          if shape.kind == "memberContainer":
            let check = wrapperMemberContainerCheckCode(shape,
              field, validatorMappingRef, ctorIndex, nodeSym,
              nativeBool)
            if check.isNil: return nil
            branch.add(check)
            break
    let payloadPositions =
      mapping.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
    for position in mapping.runtimeIndexedFamilyVectorPayloadArguments[
        ctorIndex]:
      let fieldIndex = payloadPositions.find(position)
      if fieldIndex < 0: return nil
      let field = newDotExpr(copyNimTree(payload),
        ident("field" & $fieldIndex))
      let expectedLen = storedIndex(nodeSym,
        mapping.runtimeIndexedFamilyVectorPayloadIndices[ctorIndex][
          mapping.runtimeIndexedFamilyVectorPayloadArguments[
            ctorIndex].find(position)], ctorIndex = ctorIndex)
      if expectedLen.isNil: return nil
      branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=", newDotExpr(field, ident"len"),
          expectedLen),
        newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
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
      let columns = storedIndex(nodeSym, dims[1], ctorIndex = ctorIndex)
      if rows.isNil or columns.isNil: return nil
      branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkPrefix, ident"not",
          newCall(bindSym"runtimeMatrixDimensionsMatch", field,
            rows, columns)),
        newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError", newLit(
            "runtime indexed-family Mat payload dimensions do not match its indices")))))))
    # External family payloads (#867): a payload field whose type
    # is another declared family -- indexed, unindexed, or
    # parameterized either way, concretely instantiated included
    # -- is a node the boundary must validate, not trust. Recurse
    # through that family's own validator with the descriptor
    # index evaluated from this node's stored scalar arguments.
    # A payload family mapped by codec/opaque carrier keeps its
    # own trust boundary.
    for externalIx, fieldIndex in
        mapping.runtimeIndexedFamilyExternalPayloadFieldIndices[
          ctorIndex]:
      let familyName =
        mapping.runtimeIndexedFamilyExternalPayloadFamilies[
          ctorIndex][externalIx]
      var childMapping: HostRuntimeType
      var childFound = false
      for _, candidate in ctx.reps.pairs:
        if candidate.eponymName == familyName and
            candidate.isRuntimeIndexedFamily:
          childMapping = candidate
          childFound = true
          break
      if not childFound: continue
      if fieldIndex < 0: return nil
      let expectedChild = storedIndex(nodeSym,
        mapping.runtimeIndexedFamilyExternalPayloadIndices[
          ctorIndex][externalIx], ctorIndex = ctorIndex)
      if expectedChild.isNil: return nil
      let fieldType =
        mapping.runtimeIndexedFamilyPayloadEponymTypes[
          ctorIndex][fieldIndex]
      let instantiatedFieldType = if parameterSurfaceTypes.len == 0:
          fieldType
        else:
          substIndexedFamilyParameterNames(fieldType,
            mapping.runtimeIndexedFamilyParameterNames,
            parameterSurfaceTypes)
      var childParameterSurfaceTypes: seq[NimNode] = @[]
      if childMapping.runtimeIndexedFamilyParameterCount > 0:
        if instantiatedFieldType.kind notin {nnkBracketExpr, nnkCall}:
          return nil
        for parameterIndex in 0 ..<
            childMapping.runtimeIndexedFamilyParameterCount:
          if parameterIndex + 1 >= instantiatedFieldType.len:
            return nil
          childParameterSurfaceTypes.add(
            instantiatedFieldType[parameterIndex + 1])
      # The child node's host type is this constructor's payload
      # field type inside the (possibly instantiated) outer
      # layout, so generic and concrete instantiations both
      # thread exactly.
      var childNodeType: NimNode
      if nodeType.isNil:
        childNodeType = mapping.runtimeIndexedFamilyPayloadTypes[
          ctorIndex][fieldIndex]
      else:
        if nodeType.kind != nnkBracketExpr or nodeType.len < 3:
          return nil
        var layout = nodeType[2]
        for _ in 0 ..< ctorIndex:
          if layout.kind != nnkBracketExpr or layout.len < 3:
            return nil
          layout = layout[2]
        if ctorIndex < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
          if layout.kind != nnkBracketExpr or layout.len < 3:
            return nil
          layout = layout[1]
        if layout.kind != nnkTupleTy or fieldIndex >= layout.len:
          return nil
        let fieldDef = layout[fieldIndex]
        if fieldDef.kind != nnkIdentDefs or fieldDef.len < 2:
          return nil
        childNodeType = copyNimTree(fieldDef[1])
      let field = newDotExpr(copyNimTree(payload),
        ident("field" & $fieldIndex))
      let childValidator = ctx.indexedFamilyValidatorCall(
        childMapping, field, expectedChild, childNodeType,
        childParameterSurfaceTypes)
      if childValidator.isNil: return nil
      branch.add(childValidator)
    # Nested container payloads (#581): walk the erased element
    # sequence, validating each element node at the descriptor
    # expected index (the Sigma binder leaf reads the stored
    # other component). A forged count, nil element, wrong
    # family, or wrong index rejects at this boundary.
    for containerIx, fieldIndex in mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]:
      if fieldIndex < 0: return nil
      let containerKind = mapping
        .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
          containerIx]
      let field = newDotExpr(copyNimTree(payload),
        ident("field" & $fieldIndex))
      let chain = containerPayloadChainOf(mapping, ctorIndex,
        containerIx)
      let hoTele = containerPayloadHoTeleOf(mapping, ctorIndex,
        containerIx)
      let externalName = containerPayloadExternalNameOf(
        unsafeAddr mapping, ctorIndex, containerIx)
      if externalName.len > 0 and hoTele.len > 0:
        return nil
      if containerKind in {containerPayloadSigmaSecond,
          containerPayloadSigmaFirst}:
        # Outermost Sigma other component: the chain walk
        # canonicalizes a Sigma-second binder, but a
        # Sigma-first other (and a non-scalar other) needs its
        # own scalar check at this boundary, mirroring the
        # typed guard.
        let memberFirst = containerKind ==
          containerPayloadSigmaFirst
        let otherKind = mapping
          .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
            ctorIndex][containerIx]
        let otherValue = newTree(nnkBracketExpr,
          copyNimTree(field), newLit(if memberFirst: 1 else: 0))
        if otherKind >= 0:
          branch.add(newTree(nnkDiscardStmt,
            containerOtherCanonicalCode(otherKind,
              ctx.hasNativeBoolMapping, otherValue)))
        else:
          let surface = mapping
            .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][
              fieldIndex]
          let instantiatedSurface =
            if parameterSurfaceTypes.len == 0: surface
            else: substIndexedFamilyParameterNames(surface,
              mapping.runtimeIndexedFamilyParameterNames,
              parameterSurfaceTypes)
          if not instantiatedSurface.isNil and
              instantiatedSurface.kind in
                {nnkCall, nnkBracketExpr} and
              instantiatedSurface.len == 3:
            var otherAst =
              instantiatedSurface[if memberFirst: 2 else: 1]
            if otherAst.kind == nnkExprColonExpr and
                otherAst.len == 2:
              otherAst = otherAst[1]
            let otherCheck = ctx.indexedPayloadScalarCheck(
              otherAst, otherValue)
            if not otherCheck.isNil: branch.add(otherCheck)
      if hoTele.len > 0:
        # Container-of-higher-order leaf (#581): only the stored
        # closure's shape validates at this boundary; the
        # produced node validates per invocation at read sites.
        let chainVecLengths = containerPayloadChainVecLengthsOf(
          mapping, ctorIndex, containerIx)
        branch.add(containerPayloadValidateChainCode(
          if chain.len > 0: chain else: @[containerKind],
          if chain.len > 0:
            containerPayloadChainOtherKindsOf(mapping, ctorIndex,
              containerIx)
          else: @[mapping
            .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
              ctorIndex][containerIx]],
          field, ctx.hasNativeBoolMapping,
          proc(layer: int): NimNode =
            if layer < chainVecLengths.len:
              storedIndex(nodeSym, chainVecLengths[layer],
                ctorIndex = ctorIndex)
            elif containerKind == containerPayloadVec:
              storedIndex(nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ctorIndex][containerIx], ctorIndex = ctorIndex)
            else: nil,
          proc(elem: NimNode): NimNode =
            newTree(nnkDiscardStmt, elem),
          hoTele,
          containerPayloadWrapperInfosTable(unsafeAddr mapping, ctorIndex,
            containerIx, unsafeAddr ctx.reps),
          if nodeType.isNil: copyNimTree(mapping.nimType)
          else: copyNimTree(nodeType),
          containerHoTeleCarriersOf(mapping, ctorIndex,
            containerIx).mapIt(
              substIndexedFamilyParameters(it,
                parameterSurfaceTypes)),
          validateWrapperPayload = proc(info: WrapperLayerInfo,
              node: NimNode, ctorIndex: int): NimNode =
            wrapperPayloadValidationCode(unsafeAddr ctx, info, node,
              ctorIndex)))
        continue
      if chain.len > 1 or containerChainHasWrapper(chain):
        # Deep container chain (#581): walk the boxed layers,
        # validating each leaf at the descriptor expected index
        # (Sigma binder leaves are placeholders bound along the
        # path).
        let expectedElement = storedIndex(nodeSym, mapping
          .runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
            containerIx], ctorIndex = ctorIndex)
        if expectedElement.isNil: return nil
        let castNodeType = if nodeType.isNil:
            copyNimTree(mapping.nimType)
          else: copyNimTree(nodeType)
        let chainVecLengths = containerPayloadChainVecLengthsOf(
          mapping, ctorIndex, containerIx)
        let isGroup = mapping.isRuntimeIndexedFamilyGroup
        let familyTag = mapping
          .runtimeIndexedFamilyContainerPayloadFamilies[ctorIndex][
            containerIx]
        if externalName.len > 0 and
            ctx.externalContainerLeafValidatorCode(externalName,
              ident"eponymExternalLeafDummy",
              copyNimTree(expectedElement)).isNil:
          return nil
        branch.add(containerPayloadValidateChainCode(chain,
          containerPayloadChainOtherKindsOf(mapping, ctorIndex,
            containerIx), field, ctx.hasNativeBoolMapping,
          proc(layer: int): NimNode =
            if layer < chainVecLengths.len:
              storedIndex(nodeSym, chainVecLengths[layer],
                ctorIndex = ctorIndex)
            else: nil,
          proc(elem: NimNode): NimNode =
            if externalName.len > 0:
              ctx.externalContainerLeafValidatorCode(
                externalName, elem, copyNimTree(expectedElement))
            elif isGroup:
              newCall(validateName,
                newTree(nnkCast, copyNimTree(castNodeType), elem),
                newLit(familyTag),
                copyNimTree(expectedElement))
            else:
              newCall(validateName,
                newTree(nnkCast, copyNimTree(castNodeType), elem),
                copyNimTree(expectedElement)),
          @[],
          containerPayloadWrapperInfosTable(unsafeAddr mapping, ctorIndex,
            containerIx, unsafeAddr ctx.reps),
          castNodeType,
          validateWrapperPayload = proc(info: WrapperLayerInfo,
              node: NimNode, ctorIndex: int): NimNode =
            wrapperPayloadValidationCode(unsafeAddr ctx, info, node,
              ctorIndex)))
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
            newDotExpr(copyNimTree(elements), ident"len"), newLit(1)),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested container " &
                "payload has the wrong element count")))))))
      elif containerKind in {containerPayloadSigmaSecond,
          containerPayloadSigmaFirst}:
        branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newTree(nnkInfix, ident"!=",
            newDotExpr(copyNimTree(elements), ident"len"), newLit(1)),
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
            ctx.hasNativeBoolMapping:
            newCall(ident"ord", other)
          elif otherKind == 1:
            newCall(bindSym"runtimeBoolIndexValue", other)
          else:
            newCall(bindSym"natIndexAdd", other, newLit(0))
      let expectedElement = storedIndex(nodeSym, mapping
        .runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
          containerIx], fieldPosition, sigmaLeafValue, ctorIndex)
      if expectedElement.isNil: return nil
      let elemSym = genSym(nskForVar, "indexedFamilyContainerElement")
      let castNodeType = if nodeType.isNil: copyNimTree(mapping.nimType)
        else: copyNimTree(nodeType)
      let validateElement = if externalName.len > 0:
          ctx.externalContainerLeafValidatorCode(externalName,
            copyNimTree(elemSym), copyNimTree(expectedElement))
        elif mapping.isRuntimeIndexedFamilyGroup:
          newCall(validateName,
            newTree(nnkCast, castNodeType, copyNimTree(elemSym)),
            newLit(mapping
              .runtimeIndexedFamilyContainerPayloadFamilies[ctorIndex][
                containerIx]),
            copyNimTree(expectedElement))
        else:
          newCall(validateName,
            newTree(nnkCast, castNodeType, copyNimTree(elemSym)),
            copyNimTree(expectedElement))
      if validateElement.isNil: return nil
      branch.add(newTree(nnkForStmt, elemSym, elements, newStmtList(
        newTree(nnkIfStmt, newTree(nnkElifBranch,
          newCall(ident"isNil", copyNimTree(elemSym)),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested container " &
                "payload element is nil")))))),
        validateElement)))
    for childIndex in 0 ..< childCounts[ctorIndex]:
      let descriptorChildIndex = storedIndex(nodeSym,
        mapping.runtimeIndexedFamilyRecursiveArgumentIndices[
          ctorIndex][childIndex], ctorIndex = ctorIndex)
      if descriptorChildIndex.isNil: return nil
      branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=",
          newCall(bindSym"runtimeIndexedFamilyChildExpectedIndex",
            nodeSym, newLit(childIndex)),
          descriptorChildIndex),
        newStmtList(newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError", newLit(
            "runtime indexed-family child index does not match its descriptor")))))))
      # Pass the child accessor result straight to the recursive
      # call: it returns by reference, so no ref copy (and no ORC
      # cycle marking) per node (Gate 4 dispatch cost, #581).
      let childExpr = newCall(bindSym"runtimeIndexedFamilyChild",
        nodeSym, newLit(childIndex))
      if mapping.isRuntimeIndexedFamilyGroup:
        branch.add(newCall(validateName, childExpr,
          newLit(mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[
            ctorIndex][childIndex]),
          descriptorChildIndex))
      else:
        branch.add(newCall(validateName, childExpr, descriptorChildIndex))
    dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex), branch))
  dispatch.add(newTree(nnkElse, newStmtList()))
  body.add(dispatch)
  var formal = newNimNode(nnkFormalParams)
  formal.add(newEmptyNode())
  formal.add(newIdentDefs(nodeSym,
    if nodeType.isNil: copyNimTree(mapping.nimType)
    else: copyNimTree(nodeType), newEmptyNode()))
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
  newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    validator, validatorCall))

proc externalContainerLeafValidatorCode(ctx: CodegenCtx,
    externalName: string, elem, expected: NimNode): NimNode =
  ## Validate one container-of-other-family leaf (#581)
  ## through that family's own direct validator, at the
  ## descriptor expected index. Nil when the target is not a
  ## standalone unparameterized declared family; the caller
  ## fails closed.
  for _, candidate in ctx.reps.pairs:
    if candidate.eponymName != externalName or
        not candidate.isRuntimeIndexedFamily:
      continue
    if candidate.isRuntimeIndexedFamilyGroup or
        candidate.runtimeIndexedFamilyParameterCount > 0:
      return nil
    return ctx.indexedFamilyValidatorCall(candidate,
      newTree(nnkCast, copyNimTree(candidate.nimType), elem),
      expected)
  nil

proc wrapperPayloadValidationCode(ctx: ptr CodegenCtx,
    info: WrapperLayerInfo, node: NimNode,
    ctorIndex: int): NimNode =
  ## Validate one nested-inductive wrapper node's own payload
  ## fields (#581): scalar domains through containers/Sigma,
  ## Vec/Mat payload dimensions, external family payloads
  ## recursed at their descriptor index, and
  ## container-of-other-family payloads walked in their erased
  ## storage with each leaf recursed at its descriptor element
  ## index -- the same walk the wrapper family's own boundary
  ## performs. Member fields are the chain walk's job. An
  ## admitted higher-order payload (member/scalar/external,
  ## #581) nil-checks here and validates its produced value
  ## per invocation at read sites. Returns nil when a
  ## payload shape cannot be threaded (a recursive or
  ## other-parameter higher-order payload inside the
  ## wrapper), failing closed.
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
  var payload = newCall(bindSym"runtimeIndexedFamilyPayload", node)
  for _ in 0 ..< ctorIndex:
    payload = newDotExpr(payload, ident"b")
  if ctorIndex < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
    payload = newDotExpr(payload, ident"a")
  for fieldIndex, fieldType in
      mapping.runtimeIndexedFamilyPayloadEponymTypes[ctorIndex]:
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let containerIx = if hasContainerFields: mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]
        .find(fieldIndex)
      else: -1
    if containerIx >= 0:
      # Container payload storage is erased, not the surface
      # container: no surface scalar walk. The outermost
      # Sigma other component keeps its canonical/scalar
      # check; elements validate in the container walk below
      # (external leaf) or the chain walk (recursive leaf).
      let containerKind = mapping
        .runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
          containerIx]
      if containerKind in {containerPayloadSigmaSecond,
          containerPayloadSigmaFirst}:
        let memberFirst = containerKind ==
          containerPayloadSigmaFirst
        let otherKind = mapping
          .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
            ctorIndex][containerIx]
        let otherValue = newTree(nnkBracketExpr,
          copyNimTree(field), newLit(if memberFirst: 1 else: 0))
        if otherKind >= 0:
          result.add(newTree(nnkDiscardStmt,
            containerOtherCanonicalCode(otherKind,
              ctx[].hasNativeBoolMapping, otherValue)))
        else:
          let surface = substWrapperPayloadParams(info, fieldType)
          if not surface.isNil and
              surface.kind in {nnkCall, nnkBracketExpr} and
              surface.len == 3:
            var otherAst = surface[if memberFirst: 2 else: 1]
            if otherAst.kind == nnkExprColonExpr and
                otherAst.len == 2:
              otherAst = otherAst[1]
            let otherCheck = ctx[].indexedPayloadScalarCheck(
              otherAst, otherValue)
            if not otherCheck.isNil: result.add(otherCheck)
    elif hasHoFields and fieldIndex in
        mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
          ctorIndex]:
      result.add(hoPayloadNilCheckCode(field))
    else:
      let scalarCheck = ctx[].indexedPayloadScalarCheck(
        substWrapperPayloadParams(info, fieldType), field)
      if not scalarCheck.isNil: result.add(scalarCheck)
    # Member-container length/canonical obligation (#581
    # dependent Sigma), mirroring the typed boundary: a
    # field that is a member container for some parameter
    # position (`Sig(m: Nat, Vec A m)`, deep/multi-Sigma
    # included) checks its Vec lengths against its Sigma
    # binders; the chain walk owns the leaves, but a
    # payload-parameter container has no chain walk.
    if nimNodeMentionsName(fieldType, "Vec"):
      for memberPos in 0 ..<
          mapping.runtimeIndexedFamilyParameterNames.len:
        let shape = wrapperFieldShape(info.mapping, ctorIndex,
          fieldIndex, memberPos)
        if shape.kind == "memberContainer":
          let check = wrapperMemberContainerCheckCode(shape,
            field, info.mapping, ctorIndex, node,
            ctx[].hasNativeBoolMapping)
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
    let expectedLen = descriptorStoredIndexCode(ctx[], mapping, node,
      mapping.runtimeIndexedFamilyVectorPayloadIndices[ctorIndex][
        vecIx], ctorIndex = ctorIndex)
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
    let rows = descriptorStoredIndexCode(ctx[], mapping, node, dims[0],
      ctorIndex = ctorIndex)
    let columns = descriptorStoredIndexCode(ctx[], mapping, node,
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
    var childMapping: HostRuntimeType
    var childFound = false
    for _, candidate in ctx[].reps.pairs:
      if candidate.eponymName == familyName and
          candidate.isRuntimeIndexedFamily:
        childMapping = candidate
        childFound = true
        break
    if not childFound: continue
    if fieldIndex < 0: return nil
    let expectedChild = descriptorStoredIndexCode(ctx[], mapping, node,
      mapping.runtimeIndexedFamilyExternalPayloadIndices[
        ctorIndex][externalIx], ctorIndex = ctorIndex)
    if expectedChild.isNil: return nil
    let fieldType =
      mapping.runtimeIndexedFamilyPayloadEponymTypes[
        ctorIndex][fieldIndex]
    var childParameterSurfaceTypes: seq[NimNode] = @[]
    if childMapping.runtimeIndexedFamilyParameterCount > 0:
      if fieldType.kind notin {nnkBracketExpr, nnkCall}:
        return nil
      for parameterIndex in 0 ..<
          childMapping.runtimeIndexedFamilyParameterCount:
        if parameterIndex + 1 >= fieldType.len:
          return nil
        childParameterSurfaceTypes.add(fieldType[parameterIndex + 1])
    let field = newDotExpr(copyNimTree(payload),
      ident("field" & $fieldIndex))
    let childValidator = ctx[].indexedFamilyValidatorCall(
      childMapping, field, expectedChild,
      mapping.runtimeIndexedFamilyPayloadTypes[ctorIndex][fieldIndex],
      childParameterSurfaceTypes)
    if childValidator.isNil: return nil
    result.add(childValidator)
  if hasContainerFields and mapping
      .runtimeIndexedFamilyContainerPayloadWrapperNames
      .len > 0:
    # Container-of-other-family payloads (#581): walk the
    # erased storage, validating each leaf through the other
    # family's direct validator at the descriptor element
    # index (Sigma placeholders bound along a deep path; the
    # one-level Sigma binder reads the stored other component).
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
          effOtherKinds[0], ctx[].hasNativeBoolMapping,
          newTree(nnkBracketExpr, copyNimTree(field), newLit(0)))
      let expectedElement = descriptorStoredIndexCode(ctx[],
        mapping, node, mapping
          .runtimeIndexedFamilyContainerPayloadIndices[ctorIndex][
            containerIx],
        if chain.len <= 1: fieldPosition else: -1,
        sigmaLeafValue, ctorIndex)
      if expectedElement.isNil: return nil
      if ctx[].externalContainerLeafValidatorCode(externalName,
          ident"eponymExternalLeafDummy",
          copyNimTree(expectedElement)).isNil:
        return nil
      let chainVecLengths = containerPayloadChainVecLengthsOf(
        mapping, ctorIndex, containerIx)
      result.add(containerPayloadValidateChainCode(effChain,
        effOtherKinds, field, ctx[].hasNativeBoolMapping,
        proc(layer: int): NimNode =
          if layer < chainVecLengths.len:
            descriptorStoredIndexCode(ctx[], mapping, node,
              chainVecLengths[layer], ctorIndex = ctorIndex)
          elif containerKind == containerPayloadVec:
            descriptorStoredIndexCode(ctx[], mapping, node,
              mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ctorIndex][containerIx], ctorIndex = ctorIndex)
          else: nil,
        proc(elem: NimNode): NimNode =
          ctx[].externalContainerLeafValidatorCode(externalName,
            elem, copyNimTree(expectedElement))))

proc wrapperExternalHoPresentCode(ctx: ptr CodegenCtx,
    info: WrapperLayerInfo, node: NimNode,
    ctorIndex, fieldIndex: int, field: NimNode): NimNode =
  ## Present an external higher-order payload field inside a
  ## wrapper (`g : Nat -> Fam (suc zero)`, #581) as a
  ## validating closure: the produced node validates through
  ## the external family's own direct validator at the
  ## descriptor index (earlier wrapper arguments read the
  ## stored node; telescope arguments bind per invocation).
  ## Nil when the target cannot be threaded; the caller
  ## fails closed.
  if info.mapping.isNil: return nil
  let mapping = info.mapping
  let hoInfo = wrapperHoFieldInfo(mapping, ctorIndex,
    fieldIndex)
  if hoInfo.hoIx < 0 or
      hoInfo.tag != hoPayloadTargetExternal:
    return nil
  var externalNodeType: NimNode = nil
  for _, candidate in ctx[].reps.pairs:
    if candidate.eponymName == hoInfo.targetName and
        candidate.isRuntimeIndexedFamily and
        not candidate.isRuntimeIndexedFamilyGroup and
        candidate.runtimeIndexedFamilyParameterCount == 0:
      externalNodeType = copyNimTree(candidate.nimType)
      break
  if externalNodeType.isNil: return nil
  let fieldPosition = mapping
    .runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex][
      fieldIndex]
  let indexExpr = hoIndexExprTelePlaceholders(
    mapping.runtimeIndexedFamilyHoPayloadIndices[ctorIndex][
      hoInfo.hoIx], fieldPosition, hoInfo.teleIsBool)
  let expectedCode = descriptorStoredIndexCode(ctx[],
    mapping[], node, indexExpr, ctorIndex = ctorIndex)
  if expectedCode.isNil: return nil
  let nativeBool = ctx[].hasNativeBoolMapping
  let teleIsBool = hoInfo.teleIsBool
  # The rebuilt wrapper node keeps the layout's erased
  # `proc(tele): RootRef` field; the wrapper's own fold
  # re-presents it at the checked type.
  hoPayloadPresentClosureCode(field, teleIsBool,
    hoInfo.teleDomains, nativeBool,
    ident"RootRef",
    proc(produced: NimNode,
        teleSyms: seq[NimNode]): NimNode =
      var validation = newStmtList()
      for teleIx, teleSym in teleSyms:
        validation.add(newLetStmt(
          ident("eponymWrapperHoTele" & $teleIx),
          if teleIsBool[teleIx] and nativeBool:
            newCall(ident"ord", copyNimTree(teleSym))
          else:
            copyNimTree(teleSym)))
      let validator = ctx[]
        .externalContainerLeafValidatorCode(
          hoInfo.targetName, produced,
          copyNimTree(expectedCode))
      if validator.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily wrapper external " &
          "higher-order payload target cannot be validated")
      validation.add(validator)
      validation,
    castProduced = externalNodeType,
    castResult = ident"RootRef")

proc nimReprType*(rt: ReprType): NimNode

proc reprTypeLayoutOf(ctx: CodegenCtx, t: Term, allowArray = false,
                typeVars: seq[NimNode] = @[],
                markerDepth = 0): ReprType =
  ## The host representation of a binder domain or result type: an atomic
  ## `tR` in the int fragment, a fully-applied `Vec`/`List`/`Option`
  ## family over int elements, a concrete `runtimeType` mapping used as an
  ## identity representation (applied families drop their indices), or a
  ## dependent `Sig` over representable components (the host tuple).
  ## Raises CgUnsupported otherwise. The check is structural only:
  ## length-index terms are validated when compiled (entry check), never
  ## here.
  ## `allowArray` is true at a representation boundary: top-level Pi
  ## domains/results and Sigma components. A literal-length `Vec` there
  ## crosses as a fixed Nim array. Nested function types keep the default
  ## false, so callbacks remain seq-based.
  if t.isNil:
    raise newException(CgUnsupported, "nil type")
  if t.kind == tC and t.c == cOne:
    # `unitTy` (issue #864): the empty-tuple carrier. Other constants
    # (`Univ`, `emptyTy`) have no runtime values and stay unsupported.
    return ReprType(kind: repUnit)
  if t.kind == tV:
    if t.idx >= 0 and t.idx < typeVars.len and not typeVars[t.idx].isNil:
      return ReprType(kind: repOpaque,
                      hostType: copyNimTree(typeVars[t.idx]))
    raise newException(CgUnsupported,
      "type variable outside the generic representation fragment")
  if t.kind == tR:
    if t.refId in ctx.reps:
      let mapping = ctx.reps[t.refId]
      if mapping.isRuntimeCodec and mapping.runtimeProductFieldTypes.len > 0:
        var fields: seq[ReprType] = @[]
        for fieldType in mapping.runtimeProductFieldTypes:
          fields.add(ctx.reprTypeOf(fieldType, allowArray, typeVars))
        return ReprType(kind: repSigma, sigmaFields: fields)
    let k = ctx.reprKindOf(t.refId)
    if k == repOpaque:
      result = ReprType(kind: repOpaque,
                        hostType: copyNimTree(ctx.reps[t.refId].nimType))
      if t.refId in ctx.recordPlans and
          t.refId notin ctx.recordPlanStack[]:
        # Mapped record (#865): plan the fields structurally so the
        # boundary validates them in declared order — a dependent
        # field's Vec length against the earlier fields it mentions,
        # exactly as a dependent Sigma's second component is checked
        # against its first. Admission mirrors dependent Sigma: every
        # live mention of an earlier field must be a Vec length index
        # computable by Nat arithmetic over that field's host value
        # (bare Nat, or fst/snd projections of a Sigma field).
        # Dependence in a dropped opaque-family index is harmless.
        # A field with no representation keeps the whole record opaque
        # only when nothing depends on an earlier field; a dependent
        # field the plan cannot validate fails closed by name instead
        # of crossing unchecked.
        let plan = ctx.recordPlans[t.refId]
        let recName = ctx.reps[t.refId].eponymName
        var fields: seq[ReprRecordField] = @[]
        var planned = true
        ctx.recordPlanStack[].add(t.refId)
        try:
          for i, f in plan:
            let depends = (0 ..< i).anyIt(
              reprTypeMentionsMarker(f.ty, plan[it].marker))
            var frt: ReprType
            try:
              frt = ctx.reprTypeOf(f.ty, allowArray = false, typeVars,
                                   markerDepth + 1)
            except CgUnsupported as e:
              # Fail closed when any field depends on an earlier one,
              # even if the unrepresentable field is the earlier field
              # itself (e.g. an unmapped Nat length): admitting the
              # record as opaque transport would bypass the dependent
              # validation the Value codec performs. With no dependent
              # field, the record keeps its opaque carrier.
              var anyDependent = false
              for i2 in 0 ..< plan.len:
                for j2 in 0 ..< i2:
                  if reprTypeMentionsMarker(plan[i2].ty, plan[j2].marker):
                    anyDependent = true
              if depends or anyDependent:
                raise newException(CgUnsupported,
                  "record '" & recName & "' field '" & f.name &
                  "' has no runtime representation the boundary can " &
                  "validate the record's dependent fields against: " &
                  e.msg & "; dependent record fields need a " &
                  "codec-checked index dependency or an explicit " &
                  "trust opt-in")
              planned = false
              break
            if depends:
              var indexTerms: seq[Term] = @[]
              collectVecIndexTerms(frt, indexTerms)
              for j in 0 ..< i:
                if not reprTypeMentionsMarker(f.ty, plan[j].marker):
                  continue
                let earlierIsNat = fields[j].rt.kind in {repInt, repBool} and
                  not plan[j].ty.isNil and plan[j].ty.kind == tR and
                  plan[j].ty.refId in ctx.refs and
                  ctx.refs[plan[j].ty.refId].name in ["Nat", "Bool"]
                if not reprLiveMarkerOnlyVecIndices(frt, plan[j].marker) or
                    not indexTerms.allIt(ctx.sigmaIndexMarkerOk(it,
                      plan[j].marker, earlierIsNat,
                      fields[j].rt.kind == repSigma,
                      fields[j].rt.kind in {repSeq, repArray,
                        repOption})):
                  raise newException(CgUnsupported,
                    "record '" & recName & "' field '" & f.name &
                    "' depends on earlier field '" & plan[j].name &
                    "' in a position the boundary cannot validate; " &
                    "dependent record fields need a codec-checked " &
                    "index dependency (Vec length by Nat arithmetic " &
                    "over the earlier field) or an explicit trust opt-in")
            fields.add(ReprRecordField(name: f.name, marker: f.marker,
                                       ty: f.ty, rt: frt))
        finally:
          ctx.recordPlanStack[].setLen(ctx.recordPlanStack[].len - 1)
        if planned:
          result.recordFields = fields
      return result
    if k == repIndexedNat and t.refId in ctx.reps and
        ctx.reps[t.refId].isRuntimeIndexedFamilyGroup and
        not ctx.reps[t.refId].runtimeIndexedFamilyHasIndex and
        ctx.reps[t.refId].runtimeIndexedFamilyParameterCount == 0:
      # Bare unindexed group member (#867): the shared group node
      # at fixed index 0.
      return ReprType(kind: repIndexedNat,
        index: Term(kind: tNatLit, natLitVal: 0),
        hostType: copyNimTree(ctx.reps[t.refId].nimType))
    if k notin {repInt, repBool}:
      raise newException(CgUnsupported,
        "unapplied family outside the representation fragment")
    return ReprType(kind: k)
  if t.kind == tSi:
    # Issue #401: `Sig(x: A, B)` maps to the host tuple of the component
    # representations. The codomain is opened with the bound variable
    # replaced by a marker; the marker may survive in dropped index
    # positions (opaque families), and in `Vec` length indices the
    # boundary plan can evaluate from the first component's host value
    # (#805): Nat arithmetic over a runtime Nat first component, or
    # over Nat leaves projected from a Sigma first component. Other
    # live mentions are honestly rejected.
    let first = ctx.reprTypeOf(t.dom, allowArray, typeVars, markerDepth)
    # Distinct marker per Sigma/Pi nesting depth, so a nested dependent
    # Sigma's bound value is distinguishable from an outer one in the
    # boundary plan (Sig(n, Sig(m, Vec[T, add(n, m)]))).
    let markerId = sigmaMarkerRefId - markerDepth
    let marker = Term(kind: tR, refId: markerId)
    let opened = subst(t.scope.bdy, 0, marker)
    let second = ctx.reprTypeOf(opened, allowArray, typeVars,
                                markerDepth + 1)
    if reprTypeLiveMentionsMarker(second, markerId):
      # Admitted when the dependence is only in Vec length indices
      # or indexed-family indices (#867) the boundary plan can
      # evaluate from the first component's host value: Nat
      # arithmetic over the value itself when the first component is
      # a runtime Nat (the bare marker itself for a Bool index when
      # it is a runtime Bool), or over leaves projected (`fst`/`snd`)
      # from it when it is a Sigma tuple — e.g.
      # `Sig(q: Sig(Nat, Bool), Vec[T, fst q])` crosses as
      # `((int, bool), seq[T])` and the plan checks
      # `len(second) == first[0]`, after validating the first
      # component itself recursively. Anything else (a
      # dependent-motive eliminator application over the bound
      # value, a stored callback computing the index) stays
      # fail-closed. The checker types each index position, so
      # a bare Bool marker can only appear where a Bool index is
      # expected and a bare Nat marker only where a Nat index is.
      let firstIsNat = first.kind in {repInt, repBool} and
        not t.dom.isNil and t.dom.kind == tR and
        t.dom.refId in ctx.refs and
        ctx.refs[t.dom.refId].name in ["Nat", "Bool"]
      var indexTerms: seq[Term] = @[]
      collectVecIndexTerms(second, indexTerms)
      if not reprLiveMarkerOnlyVecIndices(second, markerId) or
          not indexTerms.allIt(ctx.sigmaIndexMarkerOk(it, markerId,
            firstIsNat, first.kind == repSigma,
            first.kind in {repSeq, repArray, repOption})):
        raise newException(CgUnsupported,
          "Sigma codomain mentions the bound value in a live index " &
          "position; dependent Sigma admission covers Vec length " &
          "and indexed-family indices computed by Nat arithmetic " &
          "(suc/add/mul/natMin), not, a boolElim conditional, or " &
          "an eliminator fold (natElim/boolElim/optionElim/" &
          "listElim/vecElim/eqElim) over a denoted " &
          "first component, or leaves projected " &
          "(fst/snd) from a Sigma first component")
    return ReprType(kind: repSigma, sigmaFields: @[first, second],
                    sigmaMarker: markerId)
  if t.kind == tPi:
    # Issue #407 slice 3: a function type denotes a `{.closure.}` proc
    # type. A quantity-0 binder has no host denotation inside a function
    # type (its argument is erased at every call site), so it is honestly
    # rejected rather than silently dropped from the proc type. The
    # codomain's dependence on the bound value is erased exactly as for
    # `Sig`: a live index position mentioning it has no host denotation
    # and is honestly rejected.
    if t.qty == q0:
      raise newException(CgUnsupported,
        "quantity-0 function domain has no host representation")
    # Dependent callable signature (#868): the codomain may mention
    # the bound value in Vec length / indexed-family indices the
    # invocation adapter can evaluate from the argument's host value
    # at each call -- the same index language dependent Sigma
    # admission allows (Nat arithmetic, not, boolElim conditional
    # over a runtime Nat/Bool binder, or fst/snd leaves of a Sigma
    # binder). This generalizes the exact dependent Vec telescope
    # `Pi(k, Pi(xs: Vec[A,k], Vec[B,k]))` to any result shape
    # (`Pi(n, Pi(xs: Vec[A,n], Nat))`, `Pi(n, Vec[A,n])`, Sigma or
    # container results): the host closure type is index-independent
    # (seq carries no length) and `adaptVecCallbackValue` validates
    # every dependent index per invocation against the actual
    # argument. Other live mentions (a dependent-motive eliminator
    # over the bound value, a stored callback computing the index)
    # fail closed.
    let domRt = ctx.reprTypeOf(t.dom, typeVars = typeVars,
                               markerDepth = markerDepth)
    let markerId = sigmaMarkerRefId - markerDepth
    let marker = Term(kind: tR, refId: markerId)
    let opened = subst(t.scope.bdy, 0, marker)
    let codRt = ctx.reprTypeOf(opened, typeVars = typeVars,
                               markerDepth = markerDepth + 1)
    if reprTypeLiveMentionsMarker(codRt, markerId):
      let domIsScalar = domRt.kind in {repInt, repBool} and
        not t.dom.isNil and t.dom.kind == tR and
        t.dom.refId in ctx.refs and
        ctx.refs[t.dom.refId].name in ["Nat", "Bool"]
      var indexTerms: seq[Term] = @[]
      collectVecIndexTerms(codRt, indexTerms)
      if not reprLiveMarkerOnlyVecIndices(codRt, markerId) or
          not indexTerms.allIt(ctx.sigmaIndexMarkerOk(it, markerId,
            domIsScalar, domRt.kind == repSigma,
            domRt.kind in {repSeq, repArray, repOption})):
        raise newException(CgUnsupported,
          "function codomain mentions the bound value in a live index " &
          "position; dependent callable admission covers Vec length " &
          "and indexed-family indices computed by Nat arithmetic " &
          "(suc/add/mul/natMin), not, a boolElim conditional, or " &
          "an eliminator fold (natElim/boolElim/optionElim/" &
          "listElim/vecElim/eqElim) over a denoted " &
          "binder, or leaves projected " &
          "(fst/snd) from a Sigma binder")
    return ReprType(kind: repFunc, funcDom: boxRepr(domRt),
                      funcCod: boxRepr(codRt), sigmaMarker: markerId)
  if t.kind == tApp:
    var argTerms: seq[Term] = @[]
    var head = t
    while head.kind == tApp:
      argTerms.add(head.arg)
      head = head.fn
    var appArgs: seq[Term] = @[]
    for i in countdown(argTerms.high, 0):
      appArgs.add(argTerms[i])
    if head.kind != tR or head.refId notin ctx.reps:
      raise newException(CgUnsupported, "non-family type application")
    let m = ctx.reps[head.refId]
    if m.isRuntimeVector:
      # `Vec A n`: the family parameter then the length index. The
      # validators (validateHostVectorCodec) enforce this shape on
      # declared families, so an arity mismatch is a hard fallback.
      if appArgs.len != 2:
        raise newException(CgUnsupported,
          "Vec application has " & $appArgs.len & " args, needs 2")
      let elem = ctx.collectionElemRepr(appArgs[0], "Vec", typeVars,
                                        markerDepth)
      if allowArray and appArgs[1].kind == tNatLit:
        return ReprType(kind: repArray, arrayLen: appArgs[1].natLitVal,
                        elem: boxRepr(elem))
      if allowArray and appArgs[1].kind == tV:
        return ReprType(kind: repArray, arrayLen: -1,
                        arrayLenTerm: appArgs[1], elem: boxRepr(elem))
      return ReprType(kind: repSeq, isVector: true, index: appArgs[1],
                      elem: boxRepr(elem))
    if m.isRuntimeList:
      if appArgs.len != 1:
        raise newException(CgUnsupported,
          "List application has " & $appArgs.len & " args, needs 1")
      let elem = ctx.collectionElemRepr(appArgs[0], "List", typeVars,
                                        markerDepth)
      return ReprType(kind: repSeq, isVector: false, elem: boxRepr(elem))
    if m.isRuntimeOption:
      if appArgs.len != 1:
        raise newException(CgUnsupported,
          "Option application has " & $appArgs.len & " args, needs 1")
      let elem = ctx.collectionElemRepr(appArgs[0], "Option", typeVars,
                                        markerDepth)
      return ReprType(kind: repOption, elem: boxRepr(elem))
    if m.isRuntimeIndexedFamily:
      let parameterCount = m.runtimeIndexedFamilyParameterCount
      let indexCount = if m.runtimeIndexedFamilyHasIndex: 1 else: 0
      if appArgs.len != indexCount + parameterCount or
          (indexCount == 1 and
            not (if m.runtimeIndexedFamilyIndexIsBool:
              ctx.isRuntimeBoolIndexTerm(appArgs[parameterCount])
            else:
              ctx.isRuntimeNatIndexTerm(appArgs[parameterCount]))):
        raise newException(CgUnsupported,
          if m.runtimeIndexedFamilyIndexIsBool:
            "runtimeIndexedFamily Bool index is outside the true/false/direct/not/conditional/defined-function fragment"
          else:
            "runtimeIndexedFamily index is outside the direct/literal/suc/add/mul/natMin/conditional/defined-function fragment")
      var hostType = copyNimTree(m.nimType)
      if parameterCount > 0:
        # Parameterized family (#867): substitute each parameter
        # placeholder in the layout template with its
        # instantiation's direct carrier.
        var parameterCarriers: seq[NimNode] = @[]
        for parameterIndex in 0 ..< parameterCount:
          let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
            typeVars = typeVars, markerDepth = markerDepth)
          parameterCarriers.add(nimReprType(parameterRt))
        hostType = substIndexedFamilyParameters(hostType,
          parameterCarriers)
      # A parameterized unindexed family stores the fixed index 0;
      # the boundary check reads the mapping's hasIndex flag and
      # expects that literal.
      let indexTerm = if indexCount == 1: appArgs[parameterCount]
        else: Term(kind: tNatLit, natLitVal: 0)
      return ReprType(kind: repIndexedNat, index: indexTerm,
        hostType: hostType)
    if m.isRuntimeIndexedNat:
      let isZeroNat = appArgs.len == 1 and appArgs[0].kind == tR and
        appArgs[0].refId in ctx.refs and
        ctx.refs[appArgs[0].refId].kind == cgkCtor and
        ctx.refs[appArgs[0].refId].name == "zero" and
        ctx.refs[appArgs[0].refId].famRefId in ctx.reps and
        ctx.reps[ctx.refs[appArgs[0].refId].famRefId].eponymName == "Nat"
      if appArgs.len != 1 or
          (appArgs[0].kind notin {tV, tNatLit} and not isZeroNat):
        raise newException(CgUnsupported,
          "runtimeIndexedNat requires one variable or literal Nat index")
      return ReprType(kind: repIndexedNat, index: appArgs[0],
                      hostType: copyNimTree(m.nimType))
    if m.isRuntimeCExpr:
      return ReprType(kind: repOpaque, hostType: copyNimTree(m.nimType))
    if m.isRuntimeVariant:
      raise newException(CgUnsupported,
        "RuntimeVariant mapping for '" & m.eponymName & "' supports the " &
        "checked Value boundary, but direct representation codegen does " &
        "not lower data-family constructors or eliminators")
    if m.isOpaqueIdentityMapping or m.isRuntimeCodec:
      # Issue #401: an applied family with a concrete `runtimeType`
      # mapping denotes the declared host type for every index tuple —
      # `Chan s` is `PaxosChannel` for all `s`. The indices are dropped
      # from the host signature; the mapping itself is the trust anchor
      # (docs/trust-model.md). Arity is guaranteed by the checked term.
      # A codec-mapped family (#805) is the same shape with the
      # encoder/decoder as the trust anchor: the carrier transports,
      # checked code does not inspect it, and index validity is the
      # codec's business at the Value boundary, recorded on the plan
      # as `rtcCodec` / `rconvAdapting`.
      return ReprType(kind: repOpaque,
                      hostType: copyNimTree(m.nimType))
    raise newException(CgUnsupported,
      "family outside the representation fragment")
  raise newException(CgUnsupported, "type outside the representation fragment")

proc classifyReprPlan(ctx: CodegenCtx, rt: var ReprType) =
  ## Record trust class, admitted capabilities, and boundary conversion
  ## on the descriptor (#805), aggregating children: trust and
  ## conversion take the strongest contained value, capabilities union.
  ## Classification only — admission was already decided by the layout.
  var trust = rtcChecked
  var conversion = rconvIdentity
  var caps: set[ReprCapability] = {rcapTransport}
  proc absorb(child: ReprType) =
    if child.trustClass > trust: trust = child.trustClass
    if child.conversion > conversion: conversion = child.conversion
    caps = caps + child.capabilities
  case rt.kind
  of repSeq, repArray, repOption:
    caps.incl(rcapInspect)
    if not rt.elem.isNil:
      classifyReprPlan(ctx, rt.elem[])
      absorb(rt.elem[])
    if rt.kind == repSeq and rt.isVector:
      # The length index is checked against the seq on entry.
      conversion = max(conversion, rconvValidating)
      caps.incl(rcapValidate)
      caps.incl(rcapValidateShape)
  of repSigma:
    caps.incl(rcapInspect)
    for f in rt.sigmaFields.mitems:
      classifyReprPlan(ctx, f)
      absorb(f)
    if rt.sigmaFields.len == 2 and
        reprTypeLiveMentionsMarker(rt.sigmaFields[1], rt.sigmaMarker):
      # Dependent Sigma: second component's length is validated
      # against the first component at the boundary.
      conversion = max(conversion, rconvValidating)
      caps.incl(rcapValidate)
  of repFunc:
    caps.incl(rcapInvoke)
    if not rt.funcDom.isNil:
      classifyReprPlan(ctx, rt.funcDom[])
      absorb(rt.funcDom[])
    if not rt.funcCod.isNil:
      classifyReprPlan(ctx, rt.funcCod[])
      absorb(rt.funcCod[])
    if conversion != rconvIdentity or rt.checkedDependentVecCallback:
      # A validating domain/codomain crosses through a generated
      # invocation adapter that wraps the callable itself. The
      # validate capability itself is absorbed from the children
      # above: an adapting-but-not-validating child (a codec) must
      # not acquire it here, or `rcapValidate` would stop meaning
      # "a domain/length check runs" (#805 adapter unification).
      conversion = rconvAdapting
    if rt.checkedDependentVecCallback:
      # This recognized callback carries its own dependent-Vec invocation
      # adapter. It must not make an enclosing data boundary treat the
      # callback's Vecs as direct-entry shape checks.
      caps.excl(rcapValidateShape)
  of repUnit:
    # Exactly one host value exists, so transport is identity with no
    # validation obligation; checked code constructs and consumes it.
    caps.incl(rcapInspect)
  of repInt, repBool, repOpaque, repIndexedNat:
    let mapping = if rt.identityRef in ctx.reps:
        ctx.reps[rt.identityRef]
      else:
        HostRuntimeType()
    if rt.recordFields.len > 0:
      # Structurally mapped record (#865): fields are inspectable and
      # validated in declared order; the host layout correspondence
      # itself remains the declared mapping's trust (or the explicit
      # record trust opt-in for relationships the plan cannot check).
      caps.incl(rcapInspect)
      for f in rt.recordFields.mitems:
        classifyReprPlan(ctx, f.rt)
        absorb(f.rt)
      trust = if mapping.hasRecordCodec: rtcCodec else: rtcOpaqueHost
      if mapping.hasRecordCodec:
        conversion = max(conversion, rconvAdapting)
    elif mapping.isRuntimeCodec or mapping.hasRecordCodec:
      trust = rtcCodec
      conversion = rconvAdapting
    elif rt.kind == repInt and rt.identityName in ["Nat", "Bool"]:
      # Plain-int Nat/Bool carriers are domain-checked on entry.
      caps.incl(rcapInspect)
      caps.incl(rcapValidate)
      conversion = rconvValidating
    elif rt.kind in {repInt, repBool} and
        rt.identityName in ["Nat", "Int", "Bool"]:
      caps.incl(rcapInspect)
    elif rt.kind == repIndexedNat:
      # Transparent indexed family: tag/index inspectable, but the
      # declared host layout correspondence is trusted. The position
      # carries a validation obligation (#867): the stored index
      # must match the position's index (canonical for a Bool index),
      # checked at both boundaries -- the typed guard and the direct
      # entry's boundary walk, per element inside containers -- and
      # by the eliminator fold.
      caps.incl(rcapInspect)
      caps.incl(rcapValidate)
      conversion = max(conversion, rconvValidating)
      trust = rtcOpaqueHost
    else:
      # Opaque identity mapping, a user type asserted as `int`, or a
      # type variable: values transport only; checked code cannot
      # inspect the structure. A postulate-declared type additionally
      # means only host code produces its values.
      trust = if rt.identityRef in ctx.postulateRefs:
          rtcPostulateBound
        else:
          rtcOpaqueHost
  rt.trustClass = trust
  rt.capabilities = caps
  rt.conversion = conversion
  rt.planClassified = true

proc reprTypeOf(ctx: CodegenCtx, t: Term, allowArray = false,
                typeVars: seq[NimNode] = @[],
                markerDepth = 0): ReprType =
  ## Pair the selected host layout with the checked Eponym type that
  ## justified it. Recursive calls made while building the layout use this
  ## wrapper too, so each child plan retains its own checked type identity.
  result = ctx.reprTypeLayoutOf(t, allowArray, typeVars, markerDepth)
  result.checkedType = t
  result.identityRef = -1
  case t.kind
  of tR:
    result.identityRef = t.refId
    if t.refId in ctx.refs: result.identityName = ctx.refs[t.refId].name
    elif t.refId in ctx.reps: result.identityName = ctx.reps[t.refId].eponymName
  of tApp:
    var head = t
    while head.kind == tApp: head = head.fn
    if head.kind == tR:
      result.identityRef = head.refId
      if head.refId in ctx.refs: result.identityName = ctx.refs[head.refId].name
      elif head.refId in ctx.reps:
        result.identityName = ctx.reps[head.refId].eponymName
  of tSi:
    result.identityName = "Sig"
    if result.kind == repSigma: result.sigmaBinderName = t.scope.adv
  of tPi:
    result.identityName = "Pi"
    # Record the binder name as written for the surface spelling;
    # an arrow binder's hint is "_", spelled anonymously there.
    if result.kind == repFunc: result.funcBinderName = t.scope.adv
  of tC:
    if t.c == cOne: result.identityName = "unitTy"
  else: discard
  ctx.classifyReprPlan(result)

proc checkMethodBinderDoms(ctx: CodegenCtx, methodTerm: Term,
    arity: int, errorMsg: string) =
  ## Admission-check each eliminator method binder domain. A later
  ## binder's domain may mention earlier binders in index positions
  ## (deep container IH: `lam(s: Sig(m: Nat, List (Tree m))) =>
  ## lam(ih: List (Sig(q: Tree (fst s), Nat))) => ...`), where the
  ## earlier binder is a de Bruijn variable and `fst s` is outside
  ## the index fragment `reprTypeOf` admits. Open the telescope
  ## exactly as `reprTypeOf` opens a Pi/Sigma codomain: substitute
  ## a distinct marker for each earlier binder, so projections of
  ## an earlier Sigma binder read as marker leaves. Internal
  ## Pi/Sigma markers start below the telescope markers
  ## (`markerDepth = arity`) so the two cannot collide. The
  ## opening is one `subst` per earlier binder, innermost first:
  ## `substSpine` drops every index past its spine, which
  ## double-shifts outer definition binders mentioned under a
  ## Pi/Sigma binder in the domain (a generic group fold's
  ## higher-order field `Nat -> GB[A, m]` lost its `A` alignment
  ## against `reprTypeVars`, #581).
  var rest = methodTerm
  for binderIx in 0 ..< arity:
    if rest.isNil or rest.kind != tLam or rest.dom.isNil:
      raise newException(CgUnsupported, errorMsg)
    if rest.qty == q0:
      # Erased field binder (#581): dropped from the carrier,
      # bound to a dummy in the fold environment, never read
      # relevantly; its domain needs no host representation.
      rest = rest.scope.bdy
      continue
    var opened = rest.dom
    for j in 0 ..< binderIx:
      # De Bruijn index 0 names binder `binderIx - 1 - j` once the
      # inner binders before it have been substituted away.
      opened = subst(opened, 0, Term(kind: tR,
        refId: sigmaMarkerRefId - (binderIx - 1 - j)))
    discard ctx.reprTypeOf(opened, typeVars = ctx.reprTypeVars,
                           markerDepth = arity)
    rest = rest.scope.bdy

proc nimReprType*(rt: ReprType): NimNode =
  ## The Nim type AST for one representation-typed signature position.
  case rt.kind
  of repUnit: newNimNode(nnkTupleTy)  # `tuple[]`
  of repInt: ident"int"
  of repBool: ident"bool"
  of repSeq: newTree(nnkBracketExpr, ident"seq", nimReprType(rt.elem[]))
  of repArray: newTree(nnkBracketExpr, ident"array",
                       if rt.arrayLen >= 0: newLit(rt.arrayLen)
                       else: ident(rt.arrayLenName),
                       nimReprType(rt.elem[]))
  of repOption: newTree(nnkBracketExpr, ident"Option", nimReprType(rt.elem[]))
  of repIndexedNat: copyNimTree(rt.hostType)
  of repOpaque: copyNimTree(rt.hostType)
  of repSigma:
    # The host tuple of the component representations. `nnkTupleConstr`
    # matches what the wrapper layer's `runtimeNimType` produces for `Sig`,
    # so the identity-boundary check compares like with like.
    var tup = newNimNode(nnkTupleConstr)
    for f in rt.sigmaFields: tup.add(nimReprType(f))
    tup
  of repFunc:
    # Issue #407 slice 3: flatten curried binders into one multi-parameter
    # `{.closure.}` proc type. This matches both the closures
    # `cgReprElimClosure` emits (one parameter per missing argument) and
    # the uncurried compiled defs (Nim converts a `nimcall` proc to a
    # `{.closure.}` proc type of the same shape implicitly).
    var doms: seq[ReprType] = @[]
    var cur = rt
    while cur.kind == repFunc:
      doms.add(cur.funcDom[])
      cur = cur.funcCod[]
    var formal = newNimNode(nnkFormalParams)
    formal.add(nimReprType(cur))
    for i, d in doms:
      formal.add(newIdentDefs(genSym(nskParam, "repFnArg" & $i),
                             nimReprType(d), newEmptyNode()))
    var pragmas = newNimNode(nnkPragma)
    pragmas.add(ident"closure")
    newTree(nnkProcTy, formal, pragmas)

proc nimSurfaceType*(rt: ReprType, allowArray = true,
                     staticArrayNames: seq[string] = @[]): NimNode =
  ## The typed-wrapper surface spelling of one plan position, derived
  ## from the descriptor alone (#805 roadmap (4): type-mapping
  ## unification). The surface carrier differs from the direct carrier
  ## exactly where the boundary adapts: a Bool leaf under the
  ## Bool-as-int mapping surfaces as `bool` while the direct entry
  ## takes the canonical `int`, and a literal-length `Vec` surfaces as
  ## `array[n, T]` at a first-order boundary (`allowArray`) but as
  ## `seq[T]` in the Value-facing spelling and inside containers,
  ## matching the plan's own `allowArray` discipline (Sigma components
  ## keep it; collection elements reset it). Before this, the typed
  ## wrapper re-decided every one of these layout choices by walking
  ## the surface AST (`runtimeNimType`), a second type mapping that
  ## could drift from the plan admission already decided.
  ##
  ## A callback position spells as a `{.closure.}` proc type over the
  ## surface spellings of its flattened telescope, with the Pi binder
  ## names the plan records (`funcBinderName`); an anonymous (arrow)
  ## binder is `runtimeCallbackArg<i>` at its flattened position, as
  ## the surface walk spelled it. The one name change: `Pi(_: A, B)`
  ## is indistinguishable from `A -> B` in the checked term (both
  ## binders are anonymous), so it too spells `runtimeCallbackArg0`
  ## where the walk kept `_`. Callback domains/results always take
  ## the seq discipline (`allowArray` does not propagate through Pi),
  ## matching the walk. A position written as a Nim proc type
  ## (`proc (x: A): B {.cdecl.}`) keeps the surface walk at the
  ## caller: its pragmas and parameter grouping are surface facts
  ## the plan does not record, and spelling it from the plan would
  ## silently change the calling convention.
  ##
  ## Symbolic-length arrays record both the generated direct parameter
  ## (`arrayLenName`) and its source binder spelling
  ## (`arrayLenSurfaceName`) on the plan. A wrapper may use that name
  ## only when it actually declares the corresponding static generic;
  ## `staticArrayNames` carries that declaration fact. A plain runtime
  ## binder with the same source spelling must retain the surface-walk
  ## fallback (usually `seq`), since Nim cannot use it in an array type.
  case rt.kind
  of repUnit: newNimNode(nnkTupleTy)  # `tuple[]`
  of repInt:
    # The one scalar whose surface and direct carriers differ: Bool
    # under the plain-int mapping. Every other repInt identity (Nat,
    # Int, a user type asserted as `int`) surfaces as `int`.
    if rt.identityName == "Bool": ident"bool" else: ident"int"
  of repBool: ident"bool"
  of repSeq:
    if rt.elem.isNil: return nil
    let elem = nimSurfaceType(rt.elem[], allowArray = false,
      staticArrayNames = staticArrayNames)
    if elem.isNil: return nil
    newTree(nnkBracketExpr, ident"seq", elem)
  of repArray:
    if rt.elem.isNil: return nil
    let elem = nimSurfaceType(rt.elem[], allowArray = false,
      staticArrayNames = staticArrayNames)
    if elem.isNil: return nil
    if not allowArray:
      return newTree(nnkBracketExpr, ident"seq", elem)
    if rt.arrayLen >= 0:
      return newTree(nnkBracketExpr, ident"array", newLit(rt.arrayLen), elem)
    if rt.arrayLenSurfaceName.len == 0 or
        rt.arrayLenSurfaceName notin staticArrayNames: return nil
    return newTree(nnkBracketExpr, ident"array",
      ident(rt.arrayLenSurfaceName), elem)
  of repOption:
    if rt.elem.isNil: return nil
    let elem = nimSurfaceType(rt.elem[], allowArray = false,
      staticArrayNames = staticArrayNames)
    if elem.isNil: return nil
    newTree(nnkBracketExpr, ident"Option", elem)
  of repIndexedNat, repOpaque:
    # A declared non-int carrier for a scalar identity
    # (`runtimeType(Int, float)`) enters the plan as opaque over that
    # carrier, but the typed surface has always spelled Int/Nat as
    # `int` and Bool as `bool` regardless of the declared mapping, so
    # the two mappings disagree and the adapter plan rejects the
    # boundary. Preserve that rejection: the surface scalar spelling
    # wins here, and the mismatch with the direct carrier is what
    # fails closed (pinned by
    # embedded_err_require_compiled_wrapper_boundary).
    if rt.identityName in ["Int", "Nat"]: return ident"int"
    if rt.identityName == "Bool": return ident"bool"
    if rt.hostType.isNil: return nil
    copyNimTree(rt.hostType)
  of repSigma:
    var tup = newNimNode(nnkTupleConstr)
    for f in rt.sigmaFields:
      let field = nimSurfaceType(f, allowArray = allowArray,
        staticArrayNames = staticArrayNames)
      if field.isNil: return nil
      tup.add(field)
    tup
  of repFunc:
    # Flatten the curried telescope into one multi-parameter
    # `{.closure.}` proc type, as `nimReprType` does for the direct
    # carrier and the surface walk did for the wrapper.
    var doms: seq[ReprType] = @[]
    var names: seq[string] = @[]
    var cur = rt
    while cur.kind == repFunc:
      if cur.funcDom.isNil or cur.funcCod.isNil: return nil
      doms.add(cur.funcDom[])
      names.add(cur.funcBinderName)
      cur = cur.funcCod[]
    let resultType = nimSurfaceType(cur, allowArray = false,
      staticArrayNames = staticArrayNames)
    if resultType.isNil: return nil
    var formal = newNimNode(nnkFormalParams)
    formal.add(resultType)
    for i, d in doms:
      let domType = nimSurfaceType(d, allowArray = false,
        staticArrayNames = staticArrayNames)
      if domType.isNil: return nil
      let name = if names[i] in ["", "_"]:
          "runtimeCallbackArg" & $i
        else:
          names[i]
      formal.add(newIdentDefs(ident(name), domType, newEmptyNode()))
    var pragmas = newNimNode(nnkPragma)
    pragmas.add(ident"closure")
    newTree(nnkProcTy, formal, pragmas)

proc nimSurfaceTypeFailurePath*(rt: ReprType, allowArray = true,
    staticArrayNames: seq[string] = @[]): string =
  ## Diagnostic companion to `nimSurfaceType`: return the deepest plan
  ## position that prevents a wrapper type from being spelled. This does
  ## not make an admission decision; callers invoke it only after the type
  ## spelling returned nil.
  if not nimSurfaceType(rt, allowArray, staticArrayNames).isNil:
    return ""
  let here = if rt.sourcePath.len > 0: rt.sourcePath else: "wrapper"
  case rt.kind
  of repSeq, repOption:
    if rt.elem.isNil: return here
    let childPath = nimSurfaceTypeFailurePath(rt.elem[], allowArray = false,
      staticArrayNames = staticArrayNames)
    if childPath.len > 0: return childPath
  of repArray:
    if rt.elem.isNil: return here
    let childPath = nimSurfaceTypeFailurePath(rt.elem[], allowArray = false,
      staticArrayNames = staticArrayNames)
    if childPath.len > 0: return childPath
    if allowArray and rt.arrayLen < 0 and
        (rt.arrayLenSurfaceName.len == 0 or
         rt.arrayLenSurfaceName notin staticArrayNames):
      return here
  of repSigma:
    for field in rt.sigmaFields:
      let childPath = nimSurfaceTypeFailurePath(field,
        allowArray = allowArray, staticArrayNames = staticArrayNames)
      if childPath.len > 0: return childPath
  of repFunc:
    var domains: seq[ReprType] = @[]
    var cur = rt
    while cur.kind == repFunc:
      if cur.funcDom.isNil or cur.funcCod.isNil: return here
      domains.add(cur.funcDom[])
      cur = cur.funcCod[]
    let resultPath = nimSurfaceTypeFailurePath(cur, allowArray = false,
      staticArrayNames = staticArrayNames)
    if resultPath.len > 0: return resultPath
    for domain in domains:
      let domainPath = nimSurfaceTypeFailurePath(domain, allowArray = false,
        staticArrayNames = staticArrayNames)
      if domainPath.len > 0: return domainPath
  else:
    discard
  here

proc recordFieldHostTypes*(ctx: CodegenCtx, ty: Term):
    seq[tuple[name: string, hostType: NimNode]] =
  ## The host carrier of each field of a structurally mapped record,
  ## derived from the field's plan node (#805 Gate 1 row 3): a Bool
  ## field under the Bool-as-int mapping carries `int` (the declared
  ## host object/tuple field), a dependent `Vec[Bool, length]` field
  ## carries `seq[int]`, and an indexed-family field carries the
  ## family node layout the `<Family>RuntimeNode` alias names --
  ## where the surface walk spelled the typed-wrapper surface
  ## (`bool`, `seq[bool]`) instead, a second type mapping that
  ## generated ill-typed Value-codec conversions for such records.
  ## Empty when the type has no structural record plan (unmapped,
  ## opaque, or a field outside the representation fragment); the
  ## caller keeps its bounded surface-walk fallback there.
  var rt: ReprType
  try:
    rt = ctx.reprTypeOf(ty, allowArray = false)
  except CgUnsupported:
    return @[]
  if rt.recordFields.len == 0: return @[]
  for f in rt.recordFields:
    result.add((name: f.name, hostType: nimReprType(f.rt)))

proc nimTypeName*(n: NimNode): string =
  ## Best-effort rendering of a type AST for the tier report. `$` on a raw
  ## macro node fails for composite kinds (e.g. `nnkBracketExpr` like
  ## `TransportResult[int]`), so render the common shapes structurally.
  if n.isNil: return "?"
  case n.kind
  of nnkIdent, nnkSym: $n
  of nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit,
      nnkUIntLit, nnkUInt8Lit, nnkUInt16Lit, nnkUInt32Lit, nnkUInt64Lit:
    $n.intVal
  of nnkStrLit: "\"" & n.strVal & "\""
  of nnkBracketExpr:
    if n.len == 0: return "?"
    nimTypeName(n[0]) & "[" &
      n[1 .. ^1].mapIt(nimTypeName(it)).join(", ") & "]"
  of nnkTupleConstr:
    "(" & toSeq(n.children).mapIt(nimTypeName(it)).join(", ") & ")"
  of nnkTupleTy:
    "(" & toSeq(n.children).mapIt(
      if it.kind == nnkIdentDefs and it.len >= 2:
        toSeq(it[0 ..< it.len - 2]).mapIt(nimTypeName(it)).join("/") &
          ": " & nimTypeName(it[^2])
      else:
        nimTypeName(it)).join(", ") & ")"
  of nnkProcTy:
    # Higher-order payload layout closure (#581).
    if n.len >= 1 and n[0].kind == nnkFormalParams and n[0].len >= 1:
      "(" & toSeq(n[0].children)[1 .. ^1].mapIt(
        if it.kind == nnkIdentDefs and it.len >= 2:
          nimTypeName(it[^2])
        else: nimTypeName(it)).join(", ") & ") -> " &
        nimTypeName(n[0][0]) & " {.closure.}"
    else: "proc {.closure.}"
  else:
    try: $n
    except: "?"

proc reprTypeName*(rt: ReprType): string =
  ## The Nim type name for the tier report (issue #386): `int`, `seq[int]`,
  ## `Option[int]`, the declared host type, or the parenthesized host
  ## tuple.
  case rt.kind
  of repUnit: "tuple[]"
  of repInt: "int"
  of repBool: "bool"
  of repSeq: "seq[" & reprTypeName(rt.elem[]) & "]"
  of repArray:
    "array[" & (if rt.arrayLen >= 0: $rt.arrayLen else: rt.arrayLenName) &
      ", " & reprTypeName(rt.elem[]) & "]"
  of repOption: "Option[" & reprTypeName(rt.elem[]) & "]"
  of repIndexedNat: nimTypeName(rt.hostType)
  of repOpaque: nimTypeName(rt.hostType)
  of repSigma: "(" & rt.sigmaFields.mapIt(reprTypeName(it)).join(", ") & ")"
  of repFunc:
    var doms: seq[string] = @[]
    var cur = rt
    while cur.kind == repFunc:
      doms.add(reprTypeName(cur.funcDom[]))
      cur = cur.funcCod[]
    "(" & doms.join(", ") & ") -> " & reprTypeName(cur) & " {.closure.}"

proc reprSigSummary*(sig: seq[ReprType]): string =
  ## One-line signature summary for the codegen tier report (issue #401):
  ## names the representation kind at every signature position, e.g.
  ## `(int, PaxosChannel (opaque)) -> (PaxosPromise, PaxosChannel) (dependent Sigma)`.
  proc posName(rt: ReprType): string =
    let base = reprTypeName(rt)
    case rt.kind
    of repOpaque: base & " (opaque)"
    of repSigma: base & " (dependent Sigma)"
    of repFunc: base & " (function)"
    else: base
  if sig.len == 0: return "()"
  "(" & sig[0 ..< ^1].mapIt(posName(it)).join(", ") & ") -> " &
    posName(sig[^1])

proc reprPlanSummary*(rt: ReprType): string =
  ## One-line queryable plan facts for a signature position (#805):
  ## nominal identity, trust class, boundary conversion, and admitted
  ## capabilities, as recorded on the descriptor.
  let trust = case rt.trustClass
    of rtcChecked: "checked"
    of rtcOpaqueHost: "opaque-host"
    of rtcPostulateBound: "postulate-bound"
    of rtcCodec: "codec"
  let conversion = case rt.conversion
    of rconvIdentity: "identity"
    of rconvValidating: "validating"
    of rconvAdapting: "adapting"
  var caps: seq[string] = @[]
  if rcapTransport in rt.capabilities: caps.add("transport")
  if rcapInspect in rt.capabilities: caps.add("inspect")
  if rcapValidate in rt.capabilities: caps.add("validate")
  if rcapValidateShape in rt.capabilities: caps.add("validate-shape")
  if rcapInvoke in rt.capabilities: caps.add("invoke")
  let identity = if rt.identityName.len > 0: rt.identityName
                 else: reprTypeName(rt)
  let path = if rt.sourcePath.len > 0: rt.sourcePath & " " else: ""
  path & identity & ": trust=" & trust & " conversion=" & conversion &
    " capabilities=" & caps.join(",")

proc sameNimTypeName(a, b: NimNode): bool =
  ## Structural equality of two Nim type ASTs for the wrapper
  ## identity-boundary check: kinds must agree (`nnkIdent`/`nnkSym` are
  ## interchangeable when they spell the same name), children recurse.
  if a.isNil or b.isNil: return a.isNil and b.isNil
  if a.kind in {nnkIdent, nnkSym} and b.kind in {nnkIdent, nnkSym}:
    return $a == $b
  if a.kind != b.kind or a.len != b.len: return false
  if a.kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit, nnkInt32Lit,
      nnkInt64Lit, nnkUIntLit..nnkUInt64Lit}:
    return a.intVal == b.intVal
  if a.kind == nnkStrLit: return a.strVal == b.strVal
  for i in 0 ..< a.len:
    if not sameNimTypeName(a[i], b[i]): return false
  true

proc sameCheckedTerm(a, b: Term): bool =
  ## Structural equality for checked type identities. A host signature can
  ## share one Nim layout while denoting different Eponym types (Int/Nat or
  ## Bool-as-int), so cross-block reuse must compare the retained checked
  ## term as well as the representation kind.
  if a.isNil or b.isNil: return a.isNil and b.isNil
  if a.kind != b.kind: return false
  case a.kind
  of tR: a.refId == b.refId
  of tV: a.idx == b.idx
  of tPi, tSi, tLam:
    a.impl == b.impl and a.erased == b.erased and a.qty == b.qty and
      sameCheckedTerm(a.dom, b.dom) and
      sameCheckedTerm(a.scope.bdy, b.scope.bdy)
  of tPair:
    sameCheckedTerm(a.pFst, b.pFst) and sameCheckedTerm(a.pSnd, b.pSnd) and
      sameCheckedTerm(a.pScope.bdy, b.pScope.bdy)
  of tApp: sameCheckedTerm(a.fn, b.fn) and sameCheckedTerm(a.arg, b.arg)
  of tFst, tSnd, tAbsurd: sameCheckedTerm(a.sub, b.sub)
  of tC: a.c == b.c
  of tLet:
    sameCheckedTerm(a.letVal, b.letVal) and sameCheckedTerm(a.letTy, b.letTy) and
      sameCheckedTerm(a.letScope.bdy, b.letScope.bdy)
  of tMeta:
    if a.metaId != b.metaId or a.metaSpine.len != b.metaSpine.len:
      return false
    for i in 0 ..< a.metaSpine.len:
      if not sameCheckedTerm(a.metaSpine[i], b.metaSpine[i]): return false
    true
  of tInt: a.intVal == b.intVal
  of tPrim: a.primOp == b.primOp and sameCheckedTerm(a.primTy, b.primTy)
  of tNatLit: a.natLitVal == b.natLitVal
  of tNatSing: a.natSingVal == b.natSingVal
  of tType: a.lvl == b.lvl

proc sameCheckedReprType(a, b: ReprType): bool =
  if a.kind != b.kind or not sameCheckedTerm(a.checkedType, b.checkedType) or
      a.isVector != b.isVector or a.index.isNil != b.index.isNil or
      (not a.index.isNil and not sameCheckedTerm(a.index, b.index)) or
      a.arrayLen != b.arrayLen or a.arrayLenName != b.arrayLenName or
      a.arrayLenTerm.isNil != b.arrayLenTerm.isNil or
      (not a.arrayLenTerm.isNil and
       not sameCheckedTerm(a.arrayLenTerm, b.arrayLenTerm)) or
      a.checkedDependentVecCallback != b.checkedDependentVecCallback:
    return false
  case a.kind
  of repSeq, repArray, repOption:
    a.elem.isNil == b.elem.isNil and
      (a.elem.isNil or sameCheckedReprType(a.elem[], b.elem[]))
  of repOpaque, repIndexedNat:
    sameNimTypeName(a.hostType, b.hostType)
  of repSigma:
    if a.sigmaFields.len != b.sigmaFields.len: return false
    for i in 0 ..< a.sigmaFields.len:
      if not sameCheckedReprType(a.sigmaFields[i], b.sigmaFields[i]):
        return false
    true
  of repFunc:
    a.funcDom.isNil == b.funcDom.isNil and
      a.funcCod.isNil == b.funcCod.isNil and
      (a.funcDom.isNil or
       sameCheckedReprType(a.funcDom[], b.funcDom[])) and
      (a.funcCod.isNil or
       sameCheckedReprType(a.funcCod[], b.funcCod[]))
  else:
    true

proc sameReprSignature*(a, b: seq[ReprType]): bool =
  if a.len != b.len: return false
  for i in 0 ..< a.len:
    if not sameCheckedReprType(a[i], b[i]): return false
  true

proc nimTypeMatchesRepr*(n: NimNode, rt: ReprType): bool

proc sigmaFieldsMatch(n: NimNode, fields: seq[ReprType]): bool =
  for i in 0 ..< n.len:
    let field = if n.kind == nnkTupleTy and n[i].kind == nnkIdentDefs:
      n[i][^2] else: n[i]
    if not nimTypeMatchesRepr(field, fields[i]): return false
  true

proc nimTypeMatchesRepr*(n: NimNode, rt: ReprType): bool =
  ## Does the surface Nim type AST denote the repr-tier representation?
  ## Structural match (issue #330 v3, extended by #401): the wrapper
  ## identity-boundary check compares the declared formals/result against
  ## the repr signature threaded through `compileBlockProcs`, so a wrapper
  ## whose surface types disagree with the compiled repr proc keeps the
  ## Value path instead of mis-calling it.
  case rt.kind
  of repUnit:
    # The wrapper layer renders `unitTy` as the empty tuple type; an
    # empty tuple constructor spelling denotes the same carrier.
    (n.kind == nnkTupleTy or n.kind == nnkTupleConstr) and n.len == 0
  of repInt:
    n.kind in {nnkIdent, nnkSym} and $n == "int"
  of repBool:
    n.kind in {nnkIdent, nnkSym} and $n == "bool"
  of repSeq:
    n.kind == nnkBracketExpr and n.len == 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "seq" and
      nimTypeMatchesRepr(n[1], rt.elem[])
  of repArray:
    n.kind == nnkBracketExpr and n.len == 3 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "array" and
      ((rt.arrayLen >= 0 and n[1].kind in {nnkIntLit, nnkInt8Lit, nnkInt16Lit,
        nnkInt32Lit, nnkInt64Lit, nnkUIntLit..nnkUInt64Lit} and
        n[1].intVal == rt.arrayLen) or
       (rt.arrayLen < 0 and n[1].kind in {nnkIdent, nnkSym})) and
      nimTypeMatchesRepr(n[2], rt.elem[])
  of repOption:
    n.kind == nnkBracketExpr and n.len == 2 and
      n[0].kind in {nnkIdent, nnkSym} and $n[0] == "Option" and
      nimTypeMatchesRepr(n[1], rt.elem[])
  of repOpaque:
    sameNimTypeName(n, rt.hostType)
  of repIndexedNat:
    sameNimTypeName(n, rt.hostType)
  of repSigma:
    # The wrapper layer renders `Sig` as an `nnkTupleConstr`; named-field
    # `nnkTupleTy` spellings of the same tuple also match structurally.
    (n.kind == nnkTupleConstr or n.kind == nnkTupleTy) and
      n.len == rt.sigmaFields.len and sigmaFieldsMatch(n, rt.sigmaFields)
  of repFunc:
    # Issue #407 slice 3: a surface `proc (d1: T1, ..., dn: Tn): TR
    # {.closure.}` denotes the flattened function representation. The
    # closure pragma is required so a plain `nimcall` surface type does
    # not silently match.
    if n.kind != nnkProcTy or n.len != 2: return false
    var doms: seq[ReprType] = @[]
    var cur = rt
    while cur.kind == repFunc:
      doms.add(cur.funcDom[])
      cur = cur.funcCod[]
    let formal = n[0]
    if formal.kind != nnkFormalParams or formal.len != doms.len + 1:
      return false
    if not nimTypeMatchesRepr(formal[0], cur): return false
    for i, d in doms:
      let idef = formal[i + 1]
      if idef.kind != nnkIdentDefs or idef.len != 3: return false
      if not nimTypeMatchesRepr(idef[1], d): return false
    let pragmas = n[1]
    if pragmas.kind != nnkPragma: return false
    for p in pragmas:
      if p.kind in {nnkIdent, nnkSym} and $p == "closure": return true
    false

proc annotateArrayNames(rt: var ReprType, binderPos: int,
                        binderNames: seq[string])

proc annotateIndexPlans(ctx: CodegenCtx, rt: var ReprType,
                        binderPos: int, binderNames: seq[string],
                        binderTypes: seq[Term] = @[])

proc annotateSourcePaths*(rt: var ReprType, path: string) =
  ## Root a descriptor in its signature plan: record the position path
  ## on this node and every child, so diagnostics and plan consumers can
  ## name where a representation sits without re-walking the signature.
  ## Refinement copies descriptors, so the path survives cons/some/Sigma/
  ## callback descent unchanged.
  rt.sourcePath = path
  case rt.kind
  of repSeq, repArray, repOption:
    if not rt.elem.isNil: annotateSourcePaths(rt.elem[], path & ".elem")
  of repSigma:
    for i, f in rt.sigmaFields.mpairs:
      annotateSourcePaths(f, path & ".sigma" & $i)
  of repOpaque:
    for f in rt.recordFields.mitems:
      annotateSourcePaths(f.rt, path & ".field." & f.name)
  of repFunc:
    if not rt.funcDom.isNil:
      annotateSourcePaths(rt.funcDom[], path & ".dom")
    if not rt.funcCod.isNil:
      annotateSourcePaths(rt.funcCod[], path & ".cod")
  else: discard

proc reprSigOfType*(ctx: CodegenCtx, ty: Term): seq[ReprType] =
  ## Representation types of a Pi telescope's binder domains (outermost
  ## first), followed by the result type. Quantity-0 binders are erased
  ## from the host signature. Raises CgUnsupported when anything else is
  ## outside the fragment.
  var t = ty
  var pos = 0
  var binderNames: seq[string] = @[]
  var binderTypes: seq[Term] = @[]
  while t != nil and t.kind == tPi:
    if t.qty != q0:
      # Issue #386: a binder domain outside the representation fragment
      # keeps the established "non-atomic binder domain" diagnostic.
      # Issue #401: chain the underlying reason instead of discarding it,
      # so the report names the real cause.
      try:
        var rt = ctx.reprTypeOf(t.dom, allowArray = true)
        annotateArrayNames(rt, pos, binderNames)
        annotateIndexPlans(ctx, rt, pos, binderNames, binderTypes)
        annotateSourcePaths(rt, "arg" & $result.len)
        result.add(rt)
      except CgUnsupported as e:
        raise cgUnsupported(
          "non-atomic binder domain (arg" & $result.len & ": " &
          e.msg & ")",
          if e.path.len > 0: e.path else: "arg" & $result.len,
          e.selfExplaining)
    binderNames.add(t.scope.adv)
    binderTypes.add(t.dom)
    inc pos
    t = t.scope.bdy
  var res: ReprType
  try:
    res = ctx.reprTypeOf(t, allowArray = true)
  except CgUnsupported as e:
    raise cgUnsupported("result (" & e.msg & ")",
      if e.path.len > 0: e.path else: "result", e.selfExplaining)
  annotateArrayNames(res, pos, binderNames)
  annotateIndexPlans(ctx, res, pos, binderNames, binderTypes)
  annotateSourcePaths(res, "result")
  result.add(res)

proc termUsesBinder(t: Term, target: int, depth = 0): bool =
  ## Conservative free-variable occurrence test for a binder in a checked
  ## body. `target` is the binder's index from the body's outermost frame.
  if t.isNil: return false
  case t.kind
  of tV: t.idx == target + depth
  of tPi, tSi:
    termUsesBinder(t.dom, target, depth) or
      termUsesBinder(t.scope.bdy, target, depth + 1)
  of tLam:
    # Lambda-domain types are the checked signature, not computational uses
    # of the parameter; the signature is analyzed separately below.
    termUsesBinder(t.scope.bdy, target, depth + 1)
  of tPair:
    termUsesBinder(t.pFst, target, depth) or
      termUsesBinder(t.pSnd, target, depth) or
      termUsesBinder(t.pScope.bdy, target, depth + 1)
  of tApp:
    termUsesBinder(t.fn, target, depth) or termUsesBinder(t.arg, target, depth)
  of tFst, tSnd, tAbsurd: termUsesBinder(t.sub, target, depth)
  of tLet:
    termUsesBinder(t.letVal, target, depth) or
      termUsesBinder(t.letTy, target, depth) or
      termUsesBinder(t.letScope.bdy, target, depth + 1)
  of tMeta: t.metaSpine.anyIt(termUsesBinder(it, target, depth))
  of tPrim: termUsesBinder(t.primTy, target, depth)
  else: false


proc tailOnlyElimScrutinee(ctx: CodegenCtx, t: Term, target: int,
                           depth = 0): bool =
  ## True when every computational occurrence of binder `target` in `t`
  ## is the scrutinee of a saturated `vecElim`/`listElim` (#581 Gate 4
  ## tail view). Such a tail can bind to a zero-copy suffix window
  ## (`EponymSeqView`) instead of a sliced copy: the nested fold reads
  ## length/elements through the view helpers and its own tail is a
  ## narrower window. Any other use (returning the tail, passing it to
  ## a defined function or callback, consing onto it) needs the `seq`
  ## carrier and keeps materializing. A lambda capturing the tail
  ## disqualifies: the borrowed window must not escape the fold step.
  ## Occurrences in type positions (lambda/Pi domains, eliminator type
  ## and motive arguments) are not compiled and do not disqualify.
  if t.isNil: return true
  case t.kind
  of tV: t.idx != target + depth
  of tPi, tSi:
    tailOnlyElimScrutinee(ctx, t.scope.bdy, target, depth + 1)
  of tLam:
    # A lambda capturing the tail could escape the step; eliminator
    # branch lambdas are stripped at the application site below and
    # never reach this case with the tail in scope.
    not termUsesBinder(t.scope.bdy, target, depth + 1)
  of tPair:
    tailOnlyElimScrutinee(ctx, t.pFst, target, depth) and
      tailOnlyElimScrutinee(ctx, t.pSnd, target, depth) and
      tailOnlyElimScrutinee(ctx, t.pScope.bdy, target, depth + 1)
  of tApp:
    var argTerms: seq[Term] = @[]
    var head = t
    while head.kind == tApp:
      argTerms.add(head.arg)
      head = head.fn
    var appArgs: seq[Term] = @[]
    for i in countdown(argTerms.high, 0):
      appArgs.add(argTerms[i])
    if head.kind == tR and head.refId in ctx.refs and
        ctx.refs[head.refId].kind == cgkElim:
      let rh = ctx.refs[head.refId]
      let scrutineeIdx =
        if rh.name == "vecElim": 5
        elif rh.name == "listElim": 4
        else: -1
      for i, arg in appArgs:
        if i == 0 or i == 1:
          continue  # element type and motive: type positions
        if i == scrutineeIdx and arg.kind == tV and
            arg.idx == target + depth:
          continue  # the one admitted computational use
        if (i == 2 or i == 3) and scrutineeIdx >= 0:
          # Eliminator branch: strip its lambdas (executed inside the
          # nested fold, so the window cannot escape through them) and
          # walk the body at the deeper binder depth.
          var branch = arg
          var branchDepth = depth
          while branch.kind == tLam:
            branch = branch.scope.bdy
            inc branchDepth
          if not tailOnlyElimScrutinee(ctx, branch, target, branchDepth):
            return false
          continue
        if not tailOnlyElimScrutinee(ctx, arg, target, depth):
          return false
      return true
    tailOnlyElimScrutinee(ctx, t.fn, target, depth) and
      tailOnlyElimScrutinee(ctx, t.arg, target, depth)
  of tFst, tSnd, tAbsurd: tailOnlyElimScrutinee(ctx, t.sub, target, depth)
  of tLet:
    tailOnlyElimScrutinee(ctx, t.letVal, target, depth) and
      tailOnlyElimScrutinee(ctx, t.letScope.bdy, target, depth + 1)
  of tMeta: t.metaSpine.allIt(tailOnlyElimScrutinee(ctx, it, target, depth))
  else: true

proc elimBodyPure(ctx: CodegenCtx, t: Term): bool =
  ## Conservative purity for the head-only eliminator shortcut: no
  ## defined/postulate/eliminator references and no variable-headed
  ## application (callback invocation), so skipping the inner fold
  ## steps is unobservable. Constructors, primitive ops, variables,
  ## pairs, and projections are pure.
  if t.isNil: return true
  case t.kind
  of tR:
    t.refId in ctx.refs and ctx.refs[t.refId].kind == cgkCtor
  of tApp:
    var head = t
    while head.kind == tApp:
      if not elimBodyPure(ctx, head.arg): return false
      head = head.fn
    head.kind == tPrim or
      (head.kind == tR and head.refId in ctx.refs and
        ctx.refs[head.refId].kind == cgkCtor)
  of tPi, tSi, tLam: elimBodyPure(ctx, t.scope.bdy)
  of tPair:
    elimBodyPure(ctx, t.pFst) and elimBodyPure(ctx, t.pSnd) and
      elimBodyPure(ctx, t.pScope.bdy)
  of tFst, tSnd, tAbsurd: elimBodyPure(ctx, t.sub)
  of tLet:
    elimBodyPure(ctx, t.letVal) and elimBodyPure(ctx, t.letScope.bdy)
  of tMeta: false
  else: true

proc termHasVecLengthBinder(ctx: CodegenCtx, t: Term,
                            target: int, depth = 0): bool =
  if t.isNil: return false
  if t.kind == tApp:
    var args: seq[Term] = @[]
    var h = t
    while h.kind == tApp:
      args.add(h.arg)
      h = h.fn
    if h.kind == tR and h.refId in ctx.reps and
        ctx.reps[h.refId].isRuntimeVector and args.len == 2 and
        args[0].kind == tV and args[0].idx == target + depth:
      return true
    if termHasVecLengthBinder(ctx, t.fn, target, depth) or
        termHasVecLengthBinder(ctx, t.arg, target, depth): return true
    return false
  case t.kind
  of tPi, tSi, tLam:
    termHasVecLengthBinder(ctx, t.dom, target, depth) or
      termHasVecLengthBinder(ctx, t.scope.bdy, target, depth + 1)
  of tPair:
    termHasVecLengthBinder(ctx, t.pFst, target, depth) or
      termHasVecLengthBinder(ctx, t.pSnd, target, depth) or
      termHasVecLengthBinder(ctx, t.pScope.bdy, target, depth + 1)
  of tFst, tSnd, tAbsurd: termHasVecLengthBinder(ctx, t.sub, target, depth)
  of tLet:
    termHasVecLengthBinder(ctx, t.letVal, target, depth) or
      termHasVecLengthBinder(ctx, t.letTy, target, depth) or
      termHasVecLengthBinder(ctx, t.letScope.bdy, target, depth + 1)
  of tMeta: t.metaSpine.anyIt(termHasVecLengthBinder(ctx, it, target, depth))
  of tPrim: termHasVecLengthBinder(ctx, t.primTy, target, depth)
  else: false

proc pureLengthBinders(ctx: CodegenCtx, ty, body: Term): seq[bool] =
  ## A Nat Pi binder is pure-length when it is used as a `Vec` length in
  ## the type and never as a runtime value in the body. `body` must already
  ## be q0-erased: index arguments such as the `[n]` in
  ## `genericVecId[n](xs)` are erased before codegen, so they are not
  ## computational uses of the binder — a generic def can call another
  ## generic def with the same length. Both helpers count enclosing
  ## binders in `depth`, so a binder `i` (outermost-first) is seen at
  ## `target = -i - 1` from outside its telescope.
  ##
  ## A binder at or after the point where the body stops spelling
  ## lambdas is never pure-length: the body is a function value the
  ## definition returns bare (eta form, e.g. `= f` where
  ## `Pi(n: Nat, Vec[Nat, n])` is expected), and codegen eta-expands
  ## it by applying it to the remaining Pi arguments at runtime.
  ## Those arguments must cross as runtime values so the invocation
  ## adapter can validate the dependent indices per call, exactly as
  ## the lambda form (`lam(n: Nat) => f n`, whose body uses `n`)
  ## already forces. Binders before that point keep the static
  ## classification: they are consumed by spelled lambdas.
  var etaStart = high(int)
  var etaTy = ty
  var etaBody = body
  var etaPos = 0
  while etaTy != nil and etaTy.kind == tPi:
    if etaBody.isNil or etaBody.kind != tLam:
      etaStart = etaPos
      break
    etaTy = etaTy.scope.bdy
    etaBody = etaBody.scope.bdy
    inc etaPos
  var binders: seq[Term] = @[]
  var cur = ty
  while cur != nil and cur.kind == tPi:
    binders.add(cur.dom)
    cur = cur.scope.bdy
  result = newSeq[bool](binders.len)
  for i, dom in binders:
    if i >= etaStart: continue
    if dom.isNil or dom.kind != tR or dom.refId notin ctx.refs or
        ctx.refs[dom.refId].name != "Nat": continue
    if not termHasVecLengthBinder(ctx, ty, -i - 1): continue
    if termUsesBinder(body, -i - 1): continue
    result[i] = true

proc annotateArrayNames(rt: var ReprType, binderPos: int,
                        binderNames: seq[string]) =
  case rt.kind
  of repArray:
    if rt.arrayLen < 0 and not rt.arrayLenTerm.isNil and
        rt.arrayLenTerm.kind == tV:
      let binder = binderPos - 1 - rt.arrayLenTerm.idx
      rt.arrayLenName = "eponymN" & $binder
      if binder >= 0 and binder < binderNames.len and
          binderNames[binder].strip() notin ["", "_"]:
        rt.arrayLenSurfaceName = binderNames[binder]
  of repSigma:
    for f in rt.sigmaFields.mitems:
      annotateArrayNames(f, binderPos, binderNames)
  of repFunc:
    annotateArrayNames(rt.funcDom[], binderPos, binderNames)
    annotateArrayNames(rt.funcCod[], binderPos, binderNames)
  of repSeq, repOption:
    annotateArrayNames(rt.elem[], binderPos, binderNames)
  else: discard

proc demoteNonStaticArrays(ctx: CodegenCtx, rt: var ReprType, binderPos: int,
                           staticPositions: seq[bool]) =
  case rt.kind
  of repArray:
    if rt.arrayLen < 0 and not rt.arrayLenTerm.isNil and
        rt.arrayLenTerm.kind == tV:
      let binder = binderPos - 1 - rt.arrayLenTerm.idx
      # An array over a non-static binder has no declared static
      # parameter to name its length: demote it to `seq` with the
      # runtime length check, whatever the other binders do.
      if binder < 0 or binder >= staticPositions.len or
          not staticPositions[binder]:
        let checkedType = rt.checkedType
        let identityName = rt.identityName
        let identityRef = rt.identityRef
        let sourcePath = rt.sourcePath
        rt = ReprType(kind: repSeq, isVector: true,
                      index: rt.arrayLenTerm, indexPlan: rt.indexPlan,
                      elem: rt.elem,
                      checkedType: checkedType,
                      identityName: identityName, identityRef: identityRef,
                      sourcePath: sourcePath,
                      trustClass: rt.trustClass,
                      capabilities: rt.capabilities +
                        {rcapValidate, rcapValidateShape},
                      # Demotion trades the type-level length for the
                      # runtime length check.
                      conversion: max(rt.conversion, rconvValidating),
                      planClassified: rt.planClassified)
  of repSigma:
    for f in rt.sigmaFields.mitems:
      demoteNonStaticArrays(ctx, f, binderPos, staticPositions)
  of repFunc:
    demoteNonStaticArrays(ctx, rt.funcDom[], binderPos, staticPositions)
    demoteNonStaticArrays(ctx, rt.funcCod[], binderPos, staticPositions)
  of repSeq, repOption:
    demoteNonStaticArrays(ctx, rt.elem[], binderPos, staticPositions)
  else: discard
  # Demotion adds a validation obligation below this node; re-aggregate
  # trust/capabilities/conversion so ancestors (a callback over the
  # demoted Vec) record it instead of the pre-demotion classification.
  ctx.classifyReprPlan(rt)

proc isUniverseDomain(ctx: CodegenCtx, t: Term): bool =
  not t.isNil and (t.kind == tType or
    (t.kind == tR and t.refId in ctx.refs and
     ctx.refs[t.refId].name == "Univ"))

proc genericTypeName(binder: Term, binderPos: int): NimNode =
  ## Keep source binder names: the typed Nim wrapper uses those names too,
  ## and matching AST types lets it validate and call the repr proc directly.
  let name = if binder.scope.adv.strip() notin ["", "_"]:
    binder.scope.adv
  else:
    "eponymT" & $binderPos
  ident(name)

proc reprSigWithArrayNames(ctx: CodegenCtx, ty: Term): seq[ReprType] =
  var typeVars: seq[NimNode] = @[]
  var binderNames: seq[string] = @[]
  var binderTypes: seq[Term] = @[]
  var cur = ty
  var pos = 0
  while cur != nil and cur.kind == tPi:
    # A universe binder is emitted as a Nim generic type parameter. It is
    # available to representation classification, but is never a runtime
    # argument even when the source explicitly applies it to an eliminator.
    if cur.qty != q0 and not ctx.isUniverseDomain(cur.dom):
      # Issue #386: keep the established "non-atomic binder domain"
      # diagnostic (see reprSigOfType).
      try:
        var rt = ctx.reprTypeOf(cur.dom, allowArray = true,
                                typeVars = typeVars)
        annotateArrayNames(rt, pos, binderNames)
        annotateIndexPlans(ctx, rt, pos, binderNames, binderTypes)
        annotateSourcePaths(rt, "arg" & $result.len)
        result.add(rt)
      except CgUnsupported as e:
        raise cgUnsupported(
          "non-atomic binder domain (arg" & $result.len & ": " &
          e.msg & ")",
          if e.path.len > 0: e.path else: "arg" & $result.len,
          e.selfExplaining)
    typeVars = @[if ctx.isUniverseDomain(cur.dom):
      genericTypeName(cur, pos) else: NimNode(nil)] & typeVars
    binderNames.add(cur.scope.adv)
    binderTypes.add(cur.dom)
    inc pos
    cur = cur.scope.bdy
  var rt: ReprType
  try:
    rt = ctx.reprTypeOf(cur, allowArray = true, typeVars = typeVars)
  except CgUnsupported as e:
    raise cgUnsupported("result (" & e.msg & ")",
      if e.path.len > 0: e.path else: "result", e.selfExplaining)
  annotateArrayNames(rt, pos, binderNames)
  annotateIndexPlans(ctx, rt, pos, binderNames, binderTypes)
  annotateSourcePaths(rt, "result")
  result.add(rt)

proc compiledReprInfo(ctx: CodegenCtx, d: ElabDef): tuple[
    sig: seq[ReprType], staticPositions: seq[bool],
    genericTypePositions: seq[bool], genericTypeNames: seq[string],
    q0Types: seq[Q0SlotPlan],
    erasedBody: Term] =
  ## Erases q0/index arguments first and returns the erased body:
  ## `pureLengthBinders` must see the body codegen sees, and
  ## `compileDefProcRepr` reuses this erasure instead of erasing again.
  ## Open definitions are valid during hole-tolerant elaboration (for LSP
  ## previews), but the representation tier only classifies closed checked
  ## bodies. In particular, a hole may still consume a linear binder, so a
  ## strict erasure usage check would incorrectly reject the partial term.
  if not d.tmTm.isNil and hasUnresolvedMetas(d.tmTm):
    raise newException(CgUnsupported,
      "definition body has unresolved holes")
  try:
    var preserveQ0Apps = initHashSet[int]()
    for refId in ctx.inlineGenericDefs.keys:
      preserveQ0Apps.incl(refId)
    result.erasedBody = ctx.eraseQ0ForCodegen(d.tmTm, preserveQ0Apps)
  except ValueError as e:
    raise newException(CgUnsupported, "quantity erasure failed: " & e.msg)
  result.staticPositions = pureLengthBinders(ctx, d.tyTm, result.erasedBody)
  var genericTy = d.tyTm
  while genericTy != nil and genericTy.kind == tPi:
    result.genericTypePositions.add(ctx.isUniverseDomain(genericTy.dom))
    result.genericTypeNames.add(if ctx.isUniverseDomain(genericTy.dom):
      $genericTypeName(genericTy, result.genericTypePositions.high) else: "")
    genericTy = genericTy.scope.bdy
  var full = ctx.reprSigWithArrayNames(d.tyTm)
  var cur = d.tyTm
  var fullIdx = 0
  var binderPos = 0
  while cur != nil and cur.kind == tPi:
    if cur.qty != q0 and not result.genericTypePositions[binderPos]:
      demoteNonStaticArrays(ctx, full[fullIdx], binderPos,
        result.staticPositions)
      ctx.classifyReprPlan(full[fullIdx])
      if binderPos >= result.staticPositions.len or
          not result.staticPositions[binderPos]:
        result.sig.add(full[fullIdx])
      inc fullIdx
    inc binderPos
    cur = cur.scope.bdy
  demoteNonStaticArrays(ctx, full[^1], binderPos, result.staticPositions)
  ctx.classifyReprPlan(full[^1])
  result.sig.add(full[^1])
  # A pure binder whose only `Vec` occurrences sit in q0-erased
  # parameters leaves no array in the signature: keeping its static
  # parameter would emit a generic no caller can instantiate (nothing
  # in the signature names it). Drop such binders from the static set;
  # their erased length arguments are still consumed positionally by
  # callers, and no signature element can reference a dropped binder
  # (every array in the signature names a kept one).
  var referenced: HashSet[string] = initHashSet[string]()
  proc collectArrayNames(rt: ReprType) =
    case rt.kind
    of repArray:
      if rt.arrayLen < 0 and rt.arrayLenName.len > 0:
        referenced.incl(rt.arrayLenName)
    of repSigma:
      for f in rt.sigmaFields: collectArrayNames(f)
    of repFunc:
      collectArrayNames(rt.funcDom[])
      collectArrayNames(rt.funcCod[])
    of repSeq, repOption:
      collectArrayNames(rt.elem[])
    else: discard
  for rt in result.sig:
    collectArrayNames(rt)
  for i, isStatic in result.staticPositions:
    if isStatic and ("eponymN" & $i) notin referenced:
      result.staticPositions[i] = false
  # Record the q0 slot classification (#805 Gate 1 row 3) from the
  # checked telescope, in the same walk discipline as
  # `reprSigWithArrayNames` (type variables for universe binders,
  # array/index annotation against the binder environment). A q0
  # domain inside the representation fragment records its plan, so
  # the wrapper witness formal spells from the plan; a domain
  # outside it (a proof) records absence, and the binder crosses
  # erased with no formal. No demotion here: a symbolic array keeps
  # its recorded binder name, and the wrapper spells `array[n, T]`
  # exactly when it declares that static generic, `seq[T]` otherwise
  # -- the surface walk's two spellings, decided from the record.
  var q0TypeVars: seq[NimNode] = @[]
  var q0BinderNames: seq[string] = @[]
  var q0Cur = d.tyTm
  var q0Pos = 0
  while q0Cur != nil and q0Cur.kind == tPi:
    var slot = Q0SlotPlan(present: false)
    if q0Cur.qty == q0 and not ctx.isUniverseDomain(q0Cur.dom):
      try:
        var rt = ctx.reprTypeOf(q0Cur.dom, allowArray = true,
                                typeVars = q0TypeVars)
        annotateArrayNames(rt, q0Pos, q0BinderNames)
        annotateIndexPlans(ctx, rt, q0Pos, q0BinderNames)
        annotateSourcePaths(rt, "arg" & $q0Pos)
        ctx.classifyReprPlan(rt)
        slot = Q0SlotPlan(present: true, rt: rt)
      except CgUnsupported:
        slot = Q0SlotPlan(present: false)
    result.q0Types.add(slot)
    q0TypeVars = @[if ctx.isUniverseDomain(q0Cur.dom):
      genericTypeName(q0Cur, q0Pos) else: NimNode(nil)] & q0TypeVars
    q0BinderNames.add(q0Cur.scope.adv)
    inc q0Pos
    q0Cur = q0Cur.scope.bdy

proc boundaryTerm(t: Term, ctx: Ctx, refNames: Table[int, string],
                  records: Table[string, seq[string]],
                  fallbackNames: seq[string] = @[], depth: int = 0): string =
  ## Stable, user-facing spelling for the preview.  This deliberately has a
  ## small surface vocabulary instead of exposing the kernel printer.
  if t.isNil: return "<nil>"
  proc usableBinderName(s: string): bool =
    s.len > 0 and s.strip() != "_" and s.allIt(it.isAlphaNumeric or it == '_')
  case t.kind
  of tC:
    if t.c == cOne: "unitTy" else: $t.c
  of tR:
    refNames.getOrDefault(t.refId, "<opaque>")
  of tV:
    if t.idx < ctx.len and ctx[t.idx].name != "_": ctx[t.idx].name
    else: "_"
  of tType:
    if t.lvl == 0: "Univ" else: "Type " & $t.lvl
  of tInt: $t.intVal
  of tNatLit: $t.natLitVal
  of tNatSing: $t.natSingVal
  of tPi:
    let n = if not usableBinderName(t.scope.adv):
      if depth < fallbackNames.len: fallbackNames[depth] else: "arg" & $ctx.len
    else: t.scope.adv
    # The recursive results are bound before the string chain is built: a
    # string `&`-chain in tail position with a nested seq-`&` inside an
    # operand call miscompiles on Nim 2.4.0 (the binder name is silently
    # dropped from the result). Hoisting into `let`s avoids the hazard.
    let domStr = boundaryTerm(t.dom, ctx, refNames, records)
    let bdyStr = boundaryTerm(t.scope.bdy,
      @[CtxEntry(name: n, ty: t.dom, qty: t.qty)] & ctx,
      refNames, records, fallbackNames, depth + 1)
    "(" & n & " : " & domStr & ") -> " & bdyStr
  of tLam:
    let n = if not usableBinderName(t.scope.adv):
      if depth < fallbackNames.len: fallbackNames[depth] else: "arg" & $ctx.len
    else: t.scope.adv
    # Same tail-position `&`-chain hazard as the tPi branch above.
    let domStr = boundaryTerm(t.dom, ctx, refNames, records)
    let bdyStr = boundaryTerm(t.scope.bdy,
      @[CtxEntry(name: n, ty: t.dom, qty: t.qty)] & ctx,
      refNames, records, fallbackNames, depth + 1)
    "lam(" & n & ": " & domStr & ") => " & bdyStr
  of tApp:
    var args: seq[Term] = @[]
    var h = t
    while h.kind == tApp:
      args.add(h.arg)
      h = h.fn
    args.reverse()
    let head = boundaryTerm(h, ctx, refNames, records)
    if args.len == 2 and h.kind == tR and head notin ["Vec", "Sig"]:
      head & "(" & args.mapIt(boundaryTerm(it, ctx, refNames, records)).join(", ") & ")"
    else:
      var parts = @[head]
      for a in args: parts.add(boundaryTerm(a, ctx, refNames, records))
      parts.join(" ")
  of tSi:
    # Same tail-position `&`-chain hazard as the tPi branch: bind the
    # recursive results before concatenating.
    let domStr = boundaryTerm(t.dom, ctx, refNames, records)
    let bdyStr = boundaryTerm(t.scope.bdy,
      @[CtxEntry(name: t.scope.adv, ty: t.dom, qty: t.qty)] & ctx,
      refNames, records)
    "Sig(" & domStr & ", " & bdyStr & ")"
  of tPair: "(" & boundaryTerm(t.pFst, ctx, refNames, records) & ", " &
    boundaryTerm(t.pSnd, ctx, refNames, records) & ")"
  else: prettyTerm(t, ctx, refNames, records)

proc boundaryPreviewReport*(d: ElabDef, globals: Globals, baseDir, src: string,
                            runtimeTypes: seq[HostRuntimeType], tier: CodegenTier,
                            reason: string, allDefs: seq[ElabDef] = @[],
                            trustLines: seq[string] = @[]): string =
  ## Compute the diagnostic from the same representation classifier used by
  ## emission.  In particular, checks are only listed for top-level Vec
  ## parameters, matching compileDefProcRepr's vecChecks prologue.
  var names = initTable[int, string]()
  for n, g in globals:
    if not g.tm.isNil and g.tm.kind == tR: names[g.tm.refId] = n
  let ctx = buildCodegenCtx(globals, baseDir, src, runtimeTypes, allDefs)
  var fallbackNames: seq[string] = @[]
  var lam = d.tmTm
  while not lam.isNil and lam.kind == tLam:
    if lam.scope.adv.strip() notin ["", "_"]: fallbackNames.add(lam.scope.adv)
    else: fallbackNames.add("arg" & $fallbackNames.len)
    lam = lam.scope.bdy
  var reportText = "Definition " & d.name & "\n"
  reportText.add("Eponym:\n  " & boundaryTerm(d.tyTm, @[], names,
    initTable[string, seq[string]](), fallbackNames) & "\n")
  let tierName = case tier
    of cgtRepr: "representation"
    of cgtValue: "Value"
    of cgtInterpreter: "interpreter"
  reportText.add("Nim boundary:\n")
  var sig: seq[ReprType] = @[]
  var staticPositions: seq[bool] = @[]
  var genericTypePositions: seq[bool] = @[]
  var genericTypeNames: seq[string] = @[]
  var representable = true
  # The preview must show the signature emission actually uses: pure
  # length binders are static generic parameters (not runtime formals)
  # and symbolic array lengths carry their static names. The plain
  # telescope signature would render an empty `array[, T]` and list a
  # static binder as an `int` formal.
  try:
    let info = ctx.compiledReprInfo(d)
    sig = info.sig
    staticPositions = info.staticPositions
    genericTypePositions = info.genericTypePositions
    genericTypeNames = info.genericTypeNames
  except CgUnsupported: representable = false
  if tier == cgtRepr and representable:
    var formal: seq[string] = @[]
    var ty = d.tyTm
    var si = 0
    var binderPos = 0
    while ty.kind == tPi:
      if ty.qty != q0 and
          (binderPos >= genericTypePositions.len or
           not genericTypePositions[binderPos]):
        if binderPos >= staticPositions.len or
            not staticPositions[binderPos]:
          formal.add((if ty.scope.adv == "_": "arg" & $formal.len else: ty.scope.adv) &
            ": " & reprTypeName(sig[si]))
          inc si
      ty = ty.scope.bdy
      inc binderPos
    var genericPart = ""
    for i in 0 ..< max(staticPositions.len, genericTypePositions.len):
      if i < genericTypePositions.len and genericTypePositions[i]:
        genericPart.add(if genericPart.len == 0: "[" else: ", ")
        genericPart.add(genericTypeNames[i])
      elif i < staticPositions.len and staticPositions[i]:
        genericPart.add(if genericPart.len == 0: "[" else: ", ")
        genericPart.add("eponymN" & $i & ": static[int]")
    if genericPart.len > 0: genericPart.add("]")
    reportText.add("  proc " & d.name & genericPart & "(" &
      formal.join(", ") & "): " & reprTypeName(sig[^1]) & "\n")
  else:
    reportText.add("  unavailable (" & tierName & " tier; " & reason & ")\n")
  reportText.add("runtime checks:\n")
  var checks: seq[string] = @[]
  if tier == cgtRepr and representable:
    var ty = d.tyTm
    var si = 0
    var binderPos = 0
    var prior: Ctx = @[]
    while ty.kind == tPi:
      if ty.qty != q0 and
          (binderPos >= genericTypePositions.len or
           not genericTypePositions[binderPos]):
        if binderPos >= staticPositions.len or
            not staticPositions[binderPos]:
          let rt = sig[si]
          if rt.kind == repSeq and rt.isVector:
            let pn = if ty.scope.adv == "_": "arg" & $si else: ty.scope.adv
            checks.add("  " & pn & ".len == " & boundaryTerm(rt.index, prior,
              names, initTable[string, seq[string]]()))
          inc si
        prior = @[CtxEntry(name: ty.scope.adv, ty: ty.dom, qty: ty.qty)] & prior
      ty = ty.scope.bdy
      inc binderPos
  if checks.len == 0: reportText.add("  none (no additional generated entry checks)\n")
  else: reportText.add(checks.join("\n") & "\n")
  if tier == cgtRepr and representable:
    reportText.add("plan:\n")
    for rt in sig:
      reportText.add("  " & reprPlanSummary(rt) & "\n")
  reportText.add("Trust:\n")
  if trustLines.len == 0: reportText.add("  none\n")
  else: reportText.add(trustLines.mapIt("  " & it).join("\n") & "\n")
  reportText.add("notes:\n")
  reportText.add("  q0 binders are erased and have no Nim formal.\n")
  reportText.add("  Nat uses int; variable Vec A n uses seq[A] and an O(1) entry length check; literal Vec A 3 uses array[3, A] in params, results, and Sigma fields when built coherently.\n")
  reportText.add("  Sig maps to a host tuple; opaque families use their declared host type.\n")
  reportText.add("  compilation tier: " & tierName & " (" & reason & ").\n")
  reportText

proc canCompileGenericDefRepr(ctx: CodegenCtx, d: ElabDef,
                              reason: var string,
                              reasonPath: var string,
                              reasonSelfExplaining: var bool): bool

proc classifyRuntimeClosure*(ctx: CodegenCtx, localDefs, allDefs: seq[ElabDef],
                             globals: Globals,
                             explicitCompileTimeOnly: HashSet[string]):
    tuple[runtimeDefs: seq[ElabDef],
          compileTimeOnly: Table[string, string],
          genericProbeSuccess: HashSet[string]] =
  ## Issue #401: split the `requireCompiled` definition closure into the
  ## runtime closure (definitions whose code may execute, or which
  ## `requireCompiled` must honestly reject) and compile-time-only
  ## definitions (type-level computation never evaluated at runtime, e.g.
  ## the `Session`-valued protocol constructors).
  ##
  ## A local definition is compile-time-only when its type is
  ## outside the representation fragment AND it is actually referenced
  ## AND every reference is type-level: from a type position (a binder
  ## domain, result type, or `let` annotation of some definition) or from
  ## the body of a type-level definition (a definition whose own type is
  ## unrepresentable, e.g. a `Session`-building body). In particular an
  ## unrepresentable definition referenced from nowhere — or from a
  ## runtime term position — is NOT automatically compile-time-only: it
  ## stays in the runtime closure so strict codegen rejects it with the real
  ## `CgUnsupported` reason instead of silently excluding it. An explicit
  ## `compileTimeOnly` marker is a checked opt-out, but runtime callers are
  ## rejected.
  ##
  ## The runtime closure seeds from local definitions with representable
  ## types — only those can a runtime caller (compiled code or a Nim
  ## wrapper) invoke — plus the honestly-rejected unrepresentable ones,
  ## and follows runtime references through erased bodies, skipping type
  ## positions. Erasure failures fall back to the unerased body
  ## (conservative: every reference counts as a runtime reference).
  # With no block-local definitions there is no runtime root and no local
  # definition to mark compile-time-only. The closure is empty regardless of
  # the imported definitions, so avoid erasing every imported body just to
  # discover that fact (large proof-heavy libraries make this especially
  # expensive).
  if localDefs.len == 0 and explicitCompileTimeOnly.len == 0:
    return (runtimeDefs: @[], compileTimeOnly: initTable[string, string](),
            genericProbeSuccess: initHashSet[string]())
  var defsByRefId = initTable[int, ElabDef]()
  for d in allDefs:
    if d.name in globals and not globals[d.name].tm.isNil and
        globals[d.name].tm.kind == tR and globals[d.name].tm.refIsDefn:
      defsByRefId[globals[d.name].tm.refId] = d
  # Representability of each definition's type.
  var typeUnrep = initTable[string, string]()  # def name -> reason
  for d in allDefs:
    if d.name in globals and not globals[d.name].tm.isNil and
        globals[d.name].tm.kind == tR and globals[d.name].tm.refIsDefn:
      try:
        if ctx.isInlineGenericDef(d):
          discard ctx.reprSigWithArrayNames(d.tyTm)
        else:
          discard ctx.reprSigOfType(d.tyTm)
      except CgUnsupported as e:
        typeUnrep[d.name] = e.msg
  # Reference census: for every referenced refId, the (referencer name,
  # fromType) pairs, where fromType=true means the reference occurs in the
  # referencer's declared type (a type position).
  var referencers = initTable[int, seq[tuple[name: string, fromType: bool]]]()
  for d in allDefs:
    if d.name notin globals or globals[d.name].tm.isNil or
        globals[d.name].tm.kind != tR or not globals[d.name].tm.refIsDefn:
      continue
    if not d.tyTm.isNil:
      for refId in collectReferencedRefIds(d.tyTm):
        referencers.mgetOrPut(refId, @[]).add((d.name, true))
    if d.tmTm.isNil: continue
    var body: Term
    try: body = ctx.eraseQ0ForCodegen(d.tmTm)
    except ValueError: body = d.tmTm
    var acc = initTable[int, bool]()
    collectRuntimeRefIds(body, acc, ctx.refs)
    for refId in acc.keys:
      referencers.mgetOrPut(refId, @[]).add((d.name, false))
  var compileTimeOnly = initTable[string, string]()
  var genericProbeSuccess = initHashSet[string]()
  var genericProbeFailed = initHashSet[string]()
  for d in localDefs:
    if d.name in explicitCompileTimeOnly:
      compileTimeOnly[d.name] = "explicitly marked compileTimeOnly"
  for name in explicitCompileTimeOnly:
    if name notin globals or globals[name].tm.isNil or
        globals[name].tm.kind != tR:
      raise newException(CgUnsupported,
        "compileTimeOnly names no checked definition: " & name)
  for d in allDefs:
    if d.name in explicitCompileTimeOnly: continue
    if ctx.isInlineGenericDef(d):
      # An abstract generic helper can disappear only when a representable
      # caller gives the compiler a concrete call site to specialize. An
      # unused/unreferenced generic definition remains a strict-mode error.
      let refId = globals[d.name].tm.refId
      let refs = referencers.getOrDefault(refId, @[])
      var genericReason = ""
      var genericPath = ""
      var genericSelfExplaining = false
      var hasRuntimeCaller = false
      for (rName, fromType) in refs:
        if not fromType and rName != d.name and
            not typeUnrep.hasKey(rName):
          hasRuntimeCaller = true
          break
      if hasRuntimeCaller:
        # An imported equality-elimination helper whose erased body
        # calls a generic helper that already failed its standalone
        # probe keeps call-site specialization without probing:
        # probing it recompiles that callee's body abstractly only
        # to fail the same way, and in a large block (lib/vec.ep's
        # `vzipWith` through `vzipWithAny` in logistic_lbfgs) that
        # doomed probe alone pushes the macro past the Nim VM
        # iteration limit (#581). Transport-shaped imported helpers
        # (base value or a lowerable callee) still probe and emit
        # standalone exactly as block-local ones do.
        let importOrigin = d.loc.source.len > 0 and
          not d.loc.source.startsWith("<eponymBlock>")
        var callsFailedGeneric = false
        if importOrigin and genericProbeFailed.len > 0 and
            collectReferencedRefIds(d.tmTm).anyIt(
              it in ctx.refs and ctx.refs[it].name == "eqElim"):
          var erased: Term
          try: erased = ctx.eraseQ0ForCodegen(d.tmTm)
          except ValueError: erased = d.tmTm
          var runtimeRefs = initTable[int, bool]()
          collectRuntimeRefIds(erased, runtimeRefs, ctx.refs)
          for depId in runtimeRefs.keys:
            if depId in defsByRefId and
                defsByRefId[depId].name in genericProbeFailed:
              callsFailedGeneric = true
              break
        if callsFailedGeneric:
          genericProbeFailed.incl(d.name)
          compileTimeOnly[d.name] =
            "generic helper is specialized at compiled call sites"
          continue
        if ctx.canCompileGenericDefRepr(d, genericReason,
            genericPath, genericSelfExplaining):
          # Record the verdict: emission (`compileBlockProcs`) would
          # otherwise probe the same body a second time before
          # compiling it for real. In a large block (logistic_lbfgs)
          # the duplicated probe of an imported generic helper is
          # enough to push the macro past the Nim VM iteration
          # limit (#581).
          genericProbeSuccess.incl(d.name)
        else:
          genericProbeFailed.incl(d.name)
          compileTimeOnly[d.name] =
            "generic helper is specialized at compiled call sites"
          continue
    let reason = typeUnrep.getOrDefault(d.name, "")
    if reason == "": continue  # representable: a runtime seed candidate
    if globals[d.name].tm.refId in ctx.recordPlans:
      # A mapped record's type definition (#865) is type-level by
      # construction: its body is the iterated Sigma type, its host
      # carrier is the declared mapping, and the constructor and
      # projections are separate runtime definitions. References to
      # it from runtime bodies are eliminator type arguments, not
      # runtime values, so it never enters the runtime closure.
      compileTimeOnly[d.name] = reason
      continue
    let refId = globals[d.name].tm.refId
    let refs = referencers.getOrDefault(refId, @[])
    if refs.len == 0: continue  # referenced from nowhere: honestly reject
    var allTypeLevel = true
    for (rName, fromType) in refs:
      if fromType: continue
      if typeUnrep.hasKey(rName): continue  # body of a type-level def
      allTypeLevel = false
      break
    if allTypeLevel:
      compileTimeOnly[d.name] = reason
  # An explicit opt-out may be referenced by another type-only definition,
  # but never by a definition whose body belongs to the runtime closure.
  for name in explicitCompileTimeOnly:
    let refId = globals[name].tm.refId
    for (referencer, fromType) in referencers.getOrDefault(refId, @[]):
      if fromType or referencer in compileTimeOnly:
        continue
      raise newException(CgUnsupported,
        "compileTimeOnly definition '" & name &
        "' is referenced by runtime definition '" & referencer & "'")
  var included = initTable[int, bool]()
  var pending: seq[int] = @[]
  for d in localDefs:
    if d.name in globals and not globals[d.name].tm.isNil and
        globals[d.name].tm.kind == tR and globals[d.name].tm.refIsDefn:
      let refId = globals[d.name].tm.refId
      # Representable definitions are runtime seeds; unrepresentable
      # non-compile-time-only definitions are included so `requireCompiled`
      # rejects them with the real reason instead of dropping them.
      if d.name notin compileTimeOnly:
        if not included.getOrDefault(refId, false):
          included[refId] = true
          pending.add(refId)
  var cursor = 0
  while cursor < pending.len:
    let refId = pending[cursor]
    inc cursor
    if refId notin defsByRefId: continue
    let d = defsByRefId[refId]
    var acc = initTable[int, bool]()
    if not d.tmTm.isNil:
      var body: Term
      try: body = ctx.eraseQ0ForCodegen(d.tmTm)
      except ValueError: body = d.tmTm
      collectRuntimeRefIds(body, acc, ctx.refs)
    # Issue #805: registration follows the signature closure too. A
    # representable helper mentioned only in a definition's type — a
    # defined function computing a Vec length index, say — is needed
    # by boundary validation even when the body never calls it, so it
    # must be compiled and registered like a body callee. Type-level
    # definitions stay out: compile-time-only names are excluded
    # above, and an unrepresentable signature reference has no runtime
    # denotation to register.
    if not d.tyTm.isNil:
      for dependencyId in collectReferencedRefIds(d.tyTm):
        # Index-language heads (#867) mentioned only in a signature
        # are evaluated by the boundary's checked host helpers
        # (`natIndexMin`, `boolIndexNot`, conditional lowering),
        # never called as compiled definitions -- `natMin`'s own
        # body is outside the representation fragment, and pulling
        # it into the runtime closure would reject definitions
        # whose only mention is a computed index. A body reference
        # still registers (and honestly rejects) through the body
        # census above.
        if dependencyId in defsByRefId and
            defsByRefId[dependencyId].name notin typeUnrep and
            defsByRefId[dependencyId].name notin
              ["add", "mul", "natMin", "not", "ifThenElse"]:
          acc[dependencyId] = true
    for dependencyId in acc.keys:
      if dependencyId in defsByRefId and
          defsByRefId[dependencyId].name notin compileTimeOnly and
          not included.getOrDefault(dependencyId, false):
        included[dependencyId] = true
        pending.add(dependencyId)
  var runtimeDefs: seq[ElabDef] = @[]
  for d in allDefs:
    if d.name in globals and not globals[d.name].tm.isNil and
        globals[d.name].tm.kind == tR and
        included.getOrDefault(globals[d.name].tm.refId, false):
      runtimeDefs.add(d)
  (runtimeDefs, compileTimeOnly, genericProbeSuccess)


proc cgRepr(ctx: var CodegenCtx, t: Term, env: seq[NimNode]): NimNode  # forward
proc cgReprElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                env: seq[NimNode]): NimNode  # forward
proc cgReprIndexedNatElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode  # forward
proc cgReprIndexedNatRecursiveElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode  # forward
proc sameReprHostShape(a, b: ReprType): bool  # forward
proc appendBoundaryChecks(ctx: var CodegenCtx, rt: ReprType,
    eponymType: Term, value: NimNode, env: seq[NimNode],
    preQtys: seq[Quantity], shapeObligations: bool,
    shapeChecks, scalarChecks: NimNode,
    failureReason: var string,
    markers: SigmaMarkerEnv = initTable[int, int](),
    dischargeBool = false, indexedChecksOnly = false)  # forward
proc reprPlanNeedsInvocationAdapter*(rt: ReprType): bool  # forward
proc adaptVecCallbackValue(ctx: var CodegenCtx, rt: ReprType,
    eponymType: Term, value: NimNode,
    env: seq[NimNode], preQtys: seq[Quantity],
    typeVars: seq[NimNode],
    failureReason: var string,
    markers: SigmaMarkerEnv =
      initTable[int, int]()): NimNode  # forward
proc cgReprFuncValue(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
                     expected: ReprType,
                     forceClosure = false): NimNode  # forward
proc containerIhTermOk(ctx: CodegenCtx, ihTerm: Term, kind: int,
    fieldVar: int, elimName: string,
    chain: seq[int] = @[], hoTeleLen = 0,
    wrapperNames: seq[string] = @[]): bool =
  ## Validate a nested container induction hypothesis in a
  ## reduction contractum (#581): Option/List/Vec map the target
  ## eliminator over the field through the container eliminator;
  ## Sigma folds the member component directly. Generation is
  ## descriptor-driven, so this checks the contractum's shape
  ## (container eliminator head, field scrutinee, target
  ## eliminator present) rather than re-deriving the index.
  if ihTerm.isNil: return false
  proc containsElim(t: Term): bool =
    if t.isNil: return false
    case t.kind
    of tR:
      t.refId in ctx.refs and ctx.refs[t.refId].kind == cgkElim and
        ctx.refs[t.refId].name == elimName
    of tApp:
      containsElim(t.fn) or containsElim(t.arg)
    of tPi, tSi, tLam:
      containsElim(t.dom) or containsElim(t.scope.bdy)
    of tPair:
      containsElim(t.pFst) or containsElim(t.pSnd) or
        containsElim(t.pScope.bdy)
    of tFst, tSnd, tAbsurd:
      containsElim(t.sub)
    of tLet:
      containsElim(t.letVal) or containsElim(t.letTy) or
        containsElim(t.letScope.bdy)
    else:
      false
  # A deep chain (#581) nests the same shapes: Option/List/Vec
  # layers map through their eliminator over the field (or an
  # element binder of an enclosing layer), Sigma layers project
  # the member component. Generation is descriptor-driven, so
  # the check is the outermost head, its scrutinee shape, and
  # the target eliminator's presence.
  let layers = if chain.len > 0: chain else: @[kind]
  var ihBody = ihTerm
  var fieldVar = fieldVar
  if hoTeleLen > 0 and layers.allIt(it in
      {containerPayloadSigmaSecond, containerPayloadSigmaFirst}):
    # Higher-order leaf under Sigma layers (#581): the IH
    # contractum is `lam tele. elim ... (member tele...)`; the
    # telescope binders shift the field variable's index.
    for _ in 0 ..< hoTeleLen:
      if ihBody.isNil or ihBody.kind != tLam: return false
      ihBody = ihBody.scope.bdy
    fieldVar += hoTeleLen
  var head = ihBody
  var args: seq[Term] = @[]
  while not head.isNil and head.kind == tApp:
    args.add(head.arg)
    head = head.fn
  args.reverse()
  if head.isNil or head.kind != tR or head.refId notin ctx.refs or
      args.len == 0:
    return false
  let headName = ctx.refs[head.refId].name
  proc scrutineeOk(t: Term, layer: int): bool =
    ## The scrutinee at `layer` is the field variable projected
    ## through enclosing Sigma layers, or an element binder
    ## (any variable) under an enclosing container layer.
    if layer == 0:
      return not t.isNil and t.kind == tV and
        int(t.idx) == fieldVar
    if layers[layer - 1] in {containerPayloadSigmaSecond,
        containerPayloadSigmaFirst}:
      return not t.isNil and t.kind ==
        (if layers[layer - 1] == containerPayloadSigmaSecond:
            tSnd else: tFst) and scrutineeOk(t.sub, layer - 1)
    not t.isNil and t.kind == tV
  proc expectedHeadOf(layer: int): string =
    case layers[layer]
    of containerPayloadOption: "optionElim"
    of containerPayloadList: "listElim"
    of containerPayloadVec: "vecElim"
    of containerPayloadWrapper:
      if layer < wrapperNames.len and
          wrapperNames[layer].len > 0:
        var name = wrapperNames[layer]
        name[0] = name[0].toLowerAscii()
        name & "Elim"
      else: ""
    else: ""
  case layers[0]
  of containerPayloadOption, containerPayloadList,
      containerPayloadVec, containerPayloadWrapper:
    headName == expectedHeadOf(0) and scrutineeOk(args[^1], 0) and
      containsElim(ihTerm)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    var scrut = args[^1]
    if hoTeleLen > 0:
      while not scrut.isNil and scrut.kind == tApp:
        scrut = scrut.fn
    if layers.len == 1:
      headName == elimName and scrutineeOk(scrut, 1)
    elif layers[1] in {containerPayloadOption,
        containerPayloadList, containerPayloadVec,
        containerPayloadWrapper}:
      headName == expectedHeadOf(1) and scrutineeOk(args[^1], 1) and
        containsElim(ihTerm)
    else:
      # Sigma over Sigma: the contractum projects through both;
      # the head is the next non-Sigma layer's eliminator or
      # the target eliminator at the leaf.
      var layer = 1
      while layer < layers.len and layers[layer] in
          {containerPayloadSigmaSecond,
           containerPayloadSigmaFirst}:
        inc layer
      if layer >= layers.len:
        headName == elimName and scrutineeOk(scrut, layers.len)
      else:
        headName == expectedHeadOf(layer) and
          scrutineeOk(args[^1], layer) and containsElim(ihTerm)
  else:
    false

proc teleDomainReprType(desc: TeleDomainDesc,
    carrier: NimNode): ReprType =
  ## Representation of a telescope domain (#581) for binder
  ## registration in fold method bodies, so a lambda argument
  ## at a function domain compiles against its expected closure
  ## type. Mapped record/parameter leaves are opaque at their
  ## resolved carrier.
  var pos = 0
  var vecIx = 0
  proc parse(): ReprType =
    var name = ""
    while pos < desc.tree.len and
        desc.tree[pos] notin {'(', ',', ')'}:
      name.add(desc.tree[pos])
      inc pos
    var children: seq[ReprType] = @[]
    if pos < desc.tree.len and desc.tree[pos] == '(':
      inc pos
      if name in ["app", "param"]:
        var depth = 1
        while pos < desc.tree.len and depth > 0:
          if desc.tree[pos] == '(': inc depth
          elif desc.tree[pos] == ')': dec depth
          inc pos
        return ReprType(kind: repOpaque, hostType: carrier)
      while true:
        children.add(parse())
        if pos < desc.tree.len and desc.tree[pos] == ',':
          inc pos
        else: break
      if pos < desc.tree.len and desc.tree[pos] == ')':
        inc pos
    case name
    of "nat": ReprType(kind: repInt)
    of "bool": ReprType(kind: repBool)
    of "unit": ReprType(kind: repUnit)
    of "list":
      ReprType(kind: repSeq, elem: boxRepr(children[0]))
    of "vec":
      inc vecIx
      ReprType(kind: repSeq, isVector: true,
        elem: boxRepr(children[0]))
    of "option":
      ReprType(kind: repOption, elem: boxRepr(children[0]))
    of "sigma":
      ReprType(kind: repSigma, sigmaFields: children)
    of "func":
      ReprType(kind: repFunc, funcDom: boxRepr(children[0]),
        funcCod: boxRepr(children[1]))
    else:
      ReprType(kind: repOpaque, hostType: carrier)
  parse()

proc hoBinderReprType(teleDomains: seq[TeleDomainDesc],
    teleCarriers: seq[NimNode], teleIsBool: seq[bool],
    nativeBool: bool, cod: ReprType): ReprType =
  result = cod
  for teleIx in countdown(teleDomains.high, 0):
    let carrier = hoTeleCarrierAt(teleCarriers, teleIsBool,
      teleIx, nativeBool)
    result = ReprType(kind: repFunc,
      funcDom: boxRepr(teleDomainReprType(teleDomains[teleIx],
        carrier)),
      funcCod: boxRepr(result))

proc cgReprIndexedFamilyGroupElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode =
  ## Directly fold a bounded mutual group. All family motives must
  ## share one Nim result carrier; a single dispatcher can then
  ## evaluate each family's method while recursive edges choose the
  ## target family from the checked descriptor. A motive result may
  ## mention its member's index (#867): each node's result is then
  ## validated against that node's expected index through the shared
  ## boundary walk, as for a single family. A motive depending on
  ## the scrutinee value itself fails closed.
  let members = mapping.runtimeIndexedFamilyMemberNames
  let constructorCount = mapping.runtimeIndexedFamilyConstructorNames.len
  let motiveCount = members.len
  # A parameterized group (#867) binds its shared Univ parameter
  # telescope before the motives, mirroring the single-family
  # eliminator; the fold node type substitutes the instantiation.
  let parameterCount = mapping.runtimeIndexedFamilyParameterCount
  # Members may mix indexed and unindexed shapes (#867): an
  # unindexed member's eliminator and motive bind no index, and
  # its node's expected index is the fixed 0.
  var memberHasIndex: seq[bool] = @[]
  for familyTag in 0 ..< motiveCount:
    memberHasIndex.add(
      familyTag >= mapping.runtimeIndexedFamilyMemberHasIndex.len or
        mapping.runtimeIndexedFamilyMemberHasIndex[familyTag])
  let enteredHasIndex = mapping.runtimeIndexedFamilyHasIndex
  if motiveCount < 2 or constructorCount == 0 or
      r.nParams != parameterCount or
      appArgs.len != parameterCount + motiveCount + constructorCount +
        (if enteredHasIndex: 2 else: 1) or
      r.nargs != appArgs.len:
    raise newException(CgUnsupported,
      "runtimeIndexedFamilyGroup eliminator requires every group motive, " &
      "constructor method, index, and scrutinee")

  # The motive result's de Bruijn context is [value, index]: the
  # value binder is at depth, the index binder one deeper (#867).
  proc dependsOnMotiveBinder(t: Term, offset: int, depth = 0): bool =
    if t.isNil: return false
    case t.kind
    of tV:
      int(t.idx) == depth + offset
    of tApp:
      dependsOnMotiveBinder(t.fn, offset, depth) or
        dependsOnMotiveBinder(t.arg, offset, depth)
    of tPi, tSi, tLam:
      dependsOnMotiveBinder(t.dom, offset, depth) or
        dependsOnMotiveBinder(t.scope.bdy, offset, depth + 1)
    of tLet:
      dependsOnMotiveBinder(t.letTy, offset, depth) or
        dependsOnMotiveBinder(t.letVal, offset, depth) or
        dependsOnMotiveBinder(t.letScope.bdy, offset, depth + 1)
    of tPair:
      dependsOnMotiveBinder(t.pFst, offset, depth) or
        dependsOnMotiveBinder(t.pSnd, offset, depth) or
        dependsOnMotiveBinder(t.pScope.bdy, offset, depth + 1)
    of tFst, tSnd, tAbsurd:
      dependsOnMotiveBinder(t.sub, offset, depth)
    of tMeta:
      for arg in t.metaSpine:
        if dependsOnMotiveBinder(arg, offset, depth): return true
      false
    of tPrim:
      dependsOnMotiveBinder(t.primTy, offset, depth)
    else:
      false

  var resultRt: ReprType
  var motiveResults: seq[Term] = @[]
  var motiveRts: seq[ReprType] = @[]
  var motiveDependent: seq[bool] = @[]
  var motiveIndexIsBool: seq[bool] = @[]
  for motiveIx, motive in appArgs[parameterCount ..< parameterCount + motiveCount]:
    var resultTy = motive
    var indexIsBool = false
    let motiveBinders = if memberHasIndex[motiveIx]: 2 else: 1
    for binder in 0 ..< motiveBinders:
      if resultTy.isNil or resultTy.kind != tLam or resultTy.qty == q0 or
          resultTy.dom.isNil or resultTy.scope.bdy.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup motive " & members[motiveIx] &
          " must bind its index and family value")
      if binder == 0 and memberHasIndex[motiveIx] and
          resultTy.dom.kind == tR and
          resultTy.dom.refId in ctx.refs and
          ctx.refs[resultTy.dom.refId].name == "Bool":
        indexIsBool = true
      resultTy = resultTy.scope.bdy
    if dependsOnMotiveBinder(resultTy, 0):
      raise newException(CgUnsupported,
        "runtimeIndexedFamilyGroup motive " & members[motiveIx] &
        " dependent on the scrutinee value is not supported; " &
        "the motive may depend on the index")
    motiveResults.add(resultTy)
    motiveDependent.add(memberHasIndex[motiveIx] and
      dependsOnMotiveBinder(resultTy, 1))
    motiveIndexIsBool.add(indexIsBool)
    # The motive result still indexes through its binders, so pad
    # their slots before the definition's type variables: a generic
    # group fold's motive may mention the parameter (`A -> A` rest
    # argument, `Vec[A, i]`), which sits past [value, index] (#581).
    let motiveRt = ctx.reprTypeOf(resultTy,
      typeVars = newSeq[NimNode](motiveBinders) &
        ctx.reprTypeVarsAtEnv(env))
    motiveRts.add(motiveRt)
    if motiveIx == 0:
      resultRt = motiveRt
    elif not sameReprHostShape(resultRt, motiveRt):
      raise newException(CgUnsupported,
        "runtimeIndexedFamilyGroup motives must share one Nim result representation")

  proc indexTermMatches(context: CodegenCtx, term: Term,
      expr: RuntimeNatIndexExpr, constructorArity: int,
      placeholders: seq[string] = @[]): bool =
    if term.isNil: return false
    case expr.kind
    of rniePlaceholder:
      term.kind == tV and
        int(term.idx) == placeholders.find(expr.placeholderName)
    of rnieArgument, rniePayloadArgument:
      let expectedVar = placeholders.len + constructorArity - 1 -
        expr.argumentPosition
      term.kind == tV and int(term.idx) == expectedVar
    of rnieLiteral:
      if term.kind == tNatLit:
        int(term.natLitVal) == expr.literal
      elif expr.literal == 0 and term.kind == tR and
          term.refId in context.refs:
        context.refs[term.refId].name in ["zero", "false"]
      elif expr.literal == 1 and term.kind == tR and
          term.refId in context.refs:
        context.refs[term.refId].name == "true"
      else:
        false
    of rnieSuc, rnieAdd, rnieMul, rnieMin, rnieNot, rnieIf, rnieCall,
        rnieElim, rnieConstructor:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg)
        head = head.fn
      args.reverse()
      if head.kind != tR or head.refId notin context.refs: return false
      case expr.kind
      of rnieSuc, rnieNot:
        not expr.operand.isNil and
          context.refs[head.refId].name ==
            (if expr.kind == rnieSuc: "suc" else: "not") and
          args.len == 1 and
          indexTermMatches(context, args[0], expr.operand[], constructorArity, placeholders)
      of rnieAdd, rnieMul, rnieMin:
        not expr.left.isNil and not expr.right.isNil and
          context.refs[head.refId].name ==
            (if expr.kind == rnieAdd: "add"
             elif expr.kind == rnieMul: "mul" else: "natMin") and
          args.len == 2 and
          indexTermMatches(context, args[0], expr.left[], constructorArity, placeholders) and
          indexTermMatches(context, args[1], expr.right[], constructorArity, placeholders)
      of rnieIf:
        not expr.condition.isNil and not expr.thenIndex.isNil and
          not expr.elseIndex.isNil and
          ((context.refs[head.refId].name == "boolElim" and
            args.len == 4 and
            indexTermMatches(context, args[3], expr.condition[],
              constructorArity, placeholders) and
            indexTermMatches(context, args[1], expr.thenIndex[],
              constructorArity, placeholders) and
            indexTermMatches(context, args[2], expr.elseIndex[],
              constructorArity, placeholders)) or
           (context.refs[head.refId].name == "ifThenElse" and
            args.len in {3, 4} and
            indexTermMatches(context, args[^3], expr.condition[],
              constructorArity, placeholders) and
            indexTermMatches(context, args[^2], expr.thenIndex[],
              constructorArity, placeholders) and
            indexTermMatches(context, args[^1], expr.elseIndex[],
              constructorArity, placeholders)))
      of rnieCall:
        # Generic callee (#581): the checked spine carries Univ
        # instantiations and erased arguments the descriptor's
        # value-argument list omits; match the kept positions.
        context.refs[head.refId].name == expr.calleeName and
          (block:
            var valueArgs: seq[Term] = @[]
            let calleeRef = context.refs[head.refId]
            for i, arg in args:
              let dropped = calleeRef.kind == cgkDefn and
                ((i < calleeRef.piIsTypeBinder.len and
                  calleeRef.piIsTypeBinder[i]) or
                 (i < calleeRef.piQuantities.len and
                  calleeRef.piQuantities[i] == q0))
              if not dropped: valueArgs.add(arg)
            var allMatch = valueArgs.len == expr.callArgs.len
            if allMatch:
              for i, argExpr in expr.callArgs:
                if argExpr.isNil or not indexTermMatches(context, valueArgs[i],
                    argExpr[], constructorArity, placeholders):
                  allMatch = false
                  break
            allMatch)
      of rnieElim:
        # Descriptor eliminator index (#581): match the fold
        # shape; motive/type/proof arguments are not evaluated,
        # step binders match as placeholders in de Bruijn order.
        if context.refs[head.refId].name != expr.elimHead or
            expr.elimZero.isNil:
          return false
        let names = expr.elimPlaceholderNames
        case expr.elimHead
        of "natElim":
          if args.len != 4 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 2: return false
          var step = args[2]
          for _ in 0 ..< 2:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          indexTermMatches(context, args[1], expr.elimZero[],
              constructorArity, placeholders) and
            indexTermMatches(context, step, expr.elimStep[],
              constructorArity, @[names[1], names[0]] & placeholders) and
            indexTermMatches(context, args[3], expr.elimScrut[],
              constructorArity, placeholders)
        of "optionElim":
          if args.len != 5 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 1: return false
          var step = args[3]
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
          indexTermMatches(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            indexTermMatches(context, step, expr.elimStep[],
              constructorArity, @[names[0]] & placeholders) and
            indexTermMatches(context, args[4], expr.elimScrut[],
              constructorArity, placeholders)
        of "listElim":
          if args.len != 5 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 2: return false
          var step = args[3]
          for _ in 0 ..< 3:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          indexTermMatches(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            indexTermMatches(context, step, expr.elimStep[], constructorArity,
              @[names[1], (if names.len > 2: names[2] else: ""), names[0]] & placeholders) and
            indexTermMatches(context, args[4], expr.elimScrut[],
              constructorArity, placeholders)
        of "vecElim":
          if args.len != 6 or expr.elimStep.isNil or
              expr.elimScrut.isNil or expr.elimLength.isNil or
              names.len < 3: return false
          var step = args[3]
          for _ in 0 ..< 4:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          indexTermMatches(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            indexTermMatches(context, step, expr.elimStep[], constructorArity,
              @[names[1], (if names.len > 3: names[3] else: ""), names[0], names[2]] & placeholders) and
            indexTermMatches(context, args[4], expr.elimLength[],
              constructorArity, placeholders) and
            indexTermMatches(context, args[5], expr.elimScrut[],
              constructorArity, placeholders)
        of "eqElim":
          args.len == 6 and
            indexTermMatches(context, args[3], expr.elimZero[],
              constructorArity, placeholders)
        else: false
      of rnieConstructor:
        # Built-in container constructor payload (#581 Gate 3):
        # match the constructor name and value arguments; the
        # type spine argument is not evaluated, the Vec length
        # matches its recorded expression.
        if context.refs[head.refId].name != expr.ctorName:
          return false
        let valueOffset = if expr.ctorFamilyName == "Vec" and
            expr.ctorName == "cons": 2 else: 1
        if args.len != valueOffset + expr.ctorArgs.len:
          return false
        if not expr.ctorLength.isNil and
            not indexTermMatches(context, args[1],
              expr.ctorLength[], constructorArity, placeholders):
          return false
        var allMatch = true
        for i, argExpr in expr.ctorArgs:
          if argExpr.isNil or not indexTermMatches(context,
              args[valueOffset + i], argExpr[], constructorArity,
              placeholders):
            allMatch = false
            break
        allMatch
      else: false

  proc hoIndexTermMatches(context: CodegenCtx, term: Term,
      expr: RuntimeNatIndexExpr, constructorArity, fieldPosition,
      teleLen: int, placeholders: seq[string] = @[]): bool =
    ## Child index term inside a higher-order IH lambda (#581):
    ## descriptor leaves before the field position are constructor
    ## arguments (shifted by the telescope), leaves at/after it are
    ## telescope binders.
    if term.isNil: return false
    case expr.kind
    of rniePlaceholder:
      term.kind == tV and
        int(term.idx) == placeholders.find(expr.placeholderName)
    of rnieArgument, rniePayloadArgument:
      let expectedVar = placeholders.len + (
        if expr.argumentPosition < fieldPosition:
          teleLen + constructorArity - 1 - expr.argumentPosition
        else:
          teleLen - 1 - (expr.argumentPosition - fieldPosition))
      term.kind == tV and int(term.idx) == expectedVar
    of rnieLiteral:
      indexTermMatches(context, term, expr, constructorArity)
    of rnieSuc, rnieNot:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.operand.isNil and not head.isNil and head.kind == tR and
        head.refId in context.refs and
        context.refs[head.refId].name ==
          (if expr.kind == rnieSuc: "suc" else: "not") and
        args.len == 1 and hoIndexTermMatches(context, args[0],
          expr.operand[], constructorArity, fieldPosition, teleLen,
          placeholders)
    of rnieAdd, rnieMul, rnieMin:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.left.isNil and not expr.right.isNil and
        not head.isNil and head.kind == tR and
        head.refId in context.refs and
        context.refs[head.refId].name ==
          (if expr.kind == rnieAdd: "add"
           elif expr.kind == rnieMul: "mul" else: "natMin") and
        args.len == 2 and
        hoIndexTermMatches(context, args[0], expr.left[],
          constructorArity, fieldPosition, teleLen, placeholders) and
        hoIndexTermMatches(context, args[1], expr.right[],
          constructorArity, fieldPosition, teleLen, placeholders)
    of rnieElim:
      # Descriptor eliminator child index (#581) inside an IH
      # lambda: match the fold shape with step placeholders, as
      # in the direct matcher.
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.elimHead or
          expr.elimZero.isNil:
        return false
      let names = expr.elimPlaceholderNames
      case expr.elimHead
      of "natElim":
        if args.len != 4 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 2: return false
        var step = args[2]
        for _ in 0 ..< 2:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoIndexTermMatches(context, args[1], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoIndexTermMatches(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], names[0]] & placeholders) and
          hoIndexTermMatches(context, args[3], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "optionElim":
        if args.len != 5 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 1: return false
        var step = args[3]
        if step.isNil or step.kind != tLam: return false
        step = step.scope.bdy
        hoIndexTermMatches(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoIndexTermMatches(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen, @[names[0]] & placeholders) and
          hoIndexTermMatches(context, args[4], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "listElim":
        if args.len != 5 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 2: return false
        var step = args[3]
        for _ in 0 ..< 3:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoIndexTermMatches(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoIndexTermMatches(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], (if names.len > 2: names[2] else: ""), names[0]] & placeholders) and
          hoIndexTermMatches(context, args[4], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "vecElim":
        if args.len != 6 or expr.elimStep.isNil or
            expr.elimScrut.isNil or expr.elimLength.isNil or
            names.len < 3: return false
        var step = args[3]
        for _ in 0 ..< 4:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoIndexTermMatches(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoIndexTermMatches(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], (if names.len > 3: names[3] else: ""), names[0], names[2]] & placeholders) and
          hoIndexTermMatches(context, args[4], expr.elimLength[],
            constructorArity, fieldPosition, teleLen, placeholders) and
          hoIndexTermMatches(context, args[5], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "eqElim":
        args.len == 6 and
          hoIndexTermMatches(context, args[3], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders)
      else: false
    of rnieIf:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.condition.isNil and not expr.thenIndex.isNil and
        not expr.elseIndex.isNil and not head.isNil and
        head.kind == tR and head.refId in context.refs and
        ((context.refs[head.refId].name == "boolElim" and
          args.len == 4 and
          hoIndexTermMatches(context, args[3], expr.condition[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoIndexTermMatches(context, args[1], expr.thenIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoIndexTermMatches(context, args[2], expr.elseIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders)) or
         (context.refs[head.refId].name == "ifThenElse" and
          args.len in {3, 4} and
          hoIndexTermMatches(context, args[^3], expr.condition[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoIndexTermMatches(context, args[^2], expr.thenIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoIndexTermMatches(context, args[^1], expr.elseIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders)))
    of rnieCall:
      # Defined-function child index (#581) inside an IH lambda:
      # match the callee and its kept value arguments, as in the
      # direct matcher; a compound telescope binder is a payload
      # leaf (`length xs`).
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.calleeName:
        return false
      var valueArgs: seq[Term] = @[]
      let calleeRef = context.refs[head.refId]
      for i, arg in args:
        let dropped = calleeRef.kind == cgkDefn and
          ((i < calleeRef.piIsTypeBinder.len and
            calleeRef.piIsTypeBinder[i]) or
           (i < calleeRef.piQuantities.len and
            calleeRef.piQuantities[i] == q0))
        if not dropped: valueArgs.add(arg)
      if valueArgs.len != expr.callArgs.len: return false
      for i, argExpr in expr.callArgs:
        if argExpr.isNil or not hoIndexTermMatches(context,
            valueArgs[i], argExpr[], constructorArity,
            fieldPosition, teleLen, placeholders):
          return false
      true
    of rnieConstructor:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.ctorName:
        return false
      let valueOffset = if expr.ctorFamilyName == "Vec" and
          expr.ctorName == "cons": 2 else: 1
      if args.len != valueOffset + expr.ctorArgs.len:
        return false
      if not expr.ctorLength.isNil and
          not hoIndexTermMatches(context, args[1], expr.ctorLength[],
            constructorArity, fieldPosition, teleLen, placeholders):
        return false
      for i, argExpr in expr.ctorArgs:
        if argExpr.isNil or not hoIndexTermMatches(context,
            args[valueOffset + i], argExpr[], constructorArity,
            fieldPosition, teleLen, placeholders):
          return false
      true

  proc hoArgumentPositions(ordinal: int): seq[int] =
    for fieldIx in mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
        ordinal]:
      if fieldIx >= 0 and fieldIx <
          mapping.runtimeIndexedFamilyPayloadArgumentPositions[
            ordinal].len:
        result.add(mapping.runtimeIndexedFamilyPayloadArgumentPositions[
          ordinal][fieldIx])

  proc containerArgumentPositions(ordinal: int): seq[int] =
    for fieldIx in mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ordinal]:
      if fieldIx >= 0 and fieldIx <
          mapping.runtimeIndexedFamilyPayloadArgumentPositions[
            ordinal].len:
        result.add(mapping.runtimeIndexedFamilyPayloadArgumentPositions[
          ordinal][fieldIx])

  var familyElims = newSeq[CgRef](motiveCount)
  for familyTag, familyName in members:
    var elimName = familyName
    if elimName.len > 0: elimName[0] = elimName[0].toLowerAscii()
    elimName.add("Elim")
    var found = false
    for candidate in ctx.refs.values:
      if candidate.kind == cgkElim and candidate.name == elimName:
        familyElims[familyTag] = candidate
        found = true
        break
    if not found or familyElims[familyTag].nParams != parameterCount or
        familyElims[familyTag].nargs != parameterCount + motiveCount +
          constructorCount + (if memberHasIndex[familyTag]: 2 else: 1):
      raise newException(CgUnsupported,
        "runtimeIndexedFamilyGroup is missing a matching family eliminator")

  var methodArities = newSeq[int](constructorCount)
  var seen = newSeq[bool](constructorCount)
  for familyTag, familyElim in familyElims:
    for ctorId, branch in familyElim.cases.pairs:
      if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup eliminator has an unknown constructor")
      let ordinal = mapping.runtimeIndexedFamilyConstructorRefIds.find(ctorId)
      if ordinal < 0 or ordinal >= constructorCount or seen[ordinal] or
          mapping.runtimeIndexedFamilyConstructorFamilyTags[ordinal] != familyTag or
          branch.ctorArity !=
            mapping.runtimeIndexedFamilyArgumentCounts[ordinal]:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup constructor shape disagrees with its descriptor")
      seen[ordinal] = true
      let recursivePositions =
        mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ordinal]
      let expectedMethodSlot = branch.ctorArity +
        (if memberHasIndex[familyTag]: 1 else: 0) +
        (constructorCount - 1 - ordinal)
      var head = branch.contractum
      var branchArgs: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        branchArgs.add(head.arg)
        head = head.fn
      branchArgs.reverse()
      if head.isNil or head.kind != tV or int(head.idx) != expectedMethodSlot:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup reduction must apply its constructor method")
      let hoPositions = hoArgumentPositions(ordinal)
      let containerPositions = containerArgumentPositions(ordinal)
      let expectedMethodArity = branch.ctorArity +
        recursivePositions.len + hoPositions.len +
        containerPositions.len
      if branchArgs.len != expectedMethodArity:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup method must receive fields and interleaved induction hypotheses")
      var methodArg = 0
      for fieldPosition in 0 ..< branch.ctorArity:
        let expectedFieldVar = branch.ctorArity - 1 - fieldPosition
        if branchArgs[methodArg].isNil or
            branchArgs[methodArg].kind != tV or
            int(branchArgs[methodArg].idx) != expectedFieldVar:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup method fields are not in constructor order")
        inc methodArg
        let hoOrdinal = hoPositions.find(fieldPosition)
        if hoOrdinal >= 0:
          # Higher-order IH (#581): lam tele. targetElim motives
          # methods index (field tele...).
          let teleLen = mapping.runtimeIndexedFamilyHoPayloadTeleIsBool[
            ordinal][hoOrdinal].len
          var ihTerm = branchArgs[methodArg]
          for _ in 0 ..< teleLen:
            if ihTerm.isNil or ihTerm.kind != tLam:
              raise newException(CgUnsupported,
                "runtimeIndexedFamilyGroup higher-order induction " &
                "hypothesis must be a lambda over its telescope")
            ihTerm = ihTerm.scope.bdy
          var recHead = ihTerm
          var recArgs: seq[Term] = @[]
          while not recHead.isNil and recHead.kind == tApp:
            recArgs.add(recHead.arg)
            recHead = recHead.fn
          recArgs.reverse()
          let childFamily = mapping
            .runtimeIndexedFamilyHoPayloadFamilies[ordinal][hoOrdinal]
          if childFamily < 0 or childFamily >= members.len:
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup has an invalid higher-order " &
              "family tag")
          var childElimName = members[childFamily]
          if childElimName.len > 0:
            childElimName[0] = childElimName[0].toLowerAscii()
          childElimName.add("Elim")
          let childHasIndex = memberHasIndex[childFamily]
          var scrutinee = recArgs[^1]
          var scrutineeArgs: seq[Term] = @[]
          while not scrutinee.isNil and scrutinee.kind == tApp:
            scrutineeArgs.add(scrutinee.arg)
            scrutinee = scrutinee.fn
          scrutineeArgs.reverse()
          var scrutineeOk = not scrutinee.isNil and
            scrutinee.kind == tV and
            int(scrutinee.idx) == teleLen + expectedFieldVar and
            scrutineeArgs.len == teleLen
          if scrutineeOk:
            for teleIx, teleArg in scrutineeArgs:
              if teleArg.isNil or teleArg.kind != tV or
                  int(teleArg.idx) != teleLen - 1 - teleIx:
                scrutineeOk = false
                break
          if recHead.isNil or recHead.kind != tR or
              recHead.refId notin ctx.refs or
              ctx.refs[recHead.refId].kind != cgkElim or
              ctx.refs[recHead.refId].name != childElimName or
              recArgs.len != parameterCount + motiveCount +
                constructorCount + (if childHasIndex: 2 else: 1) or
              not scrutineeOk:
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup higher-order induction " &
              "hypothesis must fold the applied field with the " &
              "target-family eliminator")
          if childHasIndex and not hoIndexTermMatches(ctx,
              recArgs[^2], mapping.runtimeIndexedFamilyHoPayloadIndices[
                ordinal][hoOrdinal], branch.ctorArity, fieldPosition,
              teleLen):
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup higher-order induction " &
              "hypothesis uses an unsupported child index")
          inc methodArg
          continue
        let containerOrdinal = containerPositions.find(fieldPosition)
        if containerOrdinal >= 0:
          let childFamily = mapping
            .runtimeIndexedFamilyContainerPayloadFamilies[ordinal][
              containerOrdinal]
          if childFamily < 0 or childFamily >= members.len:
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup has an invalid nested " &
              "container family tag")
          var childElimName = members[childFamily]
          if childElimName.len > 0:
            childElimName[0] = childElimName[0].toLowerAscii()
          childElimName.add("Elim")
          if not containerIhTermOk(ctx, branchArgs[methodArg], mapping
              .runtimeIndexedFamilyContainerPayloadKinds[ordinal][
                containerOrdinal], expectedFieldVar, childElimName,
              containerPayloadChainOf(mapping, ordinal,
                containerOrdinal),
              containerPayloadHoTeleOf(mapping, ordinal,
                containerOrdinal).len,
              containerPayloadWrapperNamesOf(unsafeAddr mapping, ordinal,
                containerOrdinal)):
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup nested container induction " &
              "hypothesis must map the target-family eliminator " &
              "over the field")
          inc methodArg
          continue
        let childOrdinal = recursivePositions.find(fieldPosition)
        if childOrdinal < 0: continue
        var recHead = branchArgs[methodArg]
        var recArgs: seq[Term] = @[]
        while not recHead.isNil and recHead.kind == tApp:
          recArgs.add(recHead.arg)
          recHead = recHead.fn
        recArgs.reverse()
        let childFamily = mapping
          .runtimeIndexedFamilyRecursiveArgumentFamilies[ordinal][childOrdinal]
        if childFamily < 0 or childFamily >= members.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup has an invalid recursive family tag")
        var childElimName = members[childFamily]
        if childElimName.len > 0:
          childElimName[0] = childElimName[0].toLowerAscii()
        childElimName.add("Elim")
        let childHasIndex = memberHasIndex[childFamily]
        if recHead.isNil or recHead.kind != tR or
            recHead.refId notin ctx.refs or
            ctx.refs[recHead.refId].kind != cgkElim or
            ctx.refs[recHead.refId].name != childElimName or
            recArgs.len != parameterCount + motiveCount + constructorCount +
              (if childHasIndex: 2 else: 1) or recArgs[^1].isNil or
            recArgs[^1].kind != tV or
            int(recArgs[^1].idx) != expectedFieldVar:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup induction hypothesis must fold its child with the target-family eliminator")
        let recursiveIndex = mapping
          .runtimeIndexedFamilyRecursiveArgumentIndices[ordinal][childOrdinal]
        let recursiveIndexArgPosition =
          if childHasIndex: recArgs.len - 2 else: -1
        for argPos in 0 ..< recArgs.len - 1:
          if argPos == recursiveIndexArgPosition:
            if not indexTermMatches(ctx, recArgs[argPos], recursiveIndex,
                  branch.ctorArity):
              raise newException(CgUnsupported,
                "runtimeIndexedFamilyGroup induction hypothesis uses an unsupported child index")
            continue
          let expectedVar = branch.ctorArity +
            (if memberHasIndex[familyTag]: 1 else: 0) +
            recArgs.len - 2 - (if childHasIndex: 1 else: 0) - argPos
          if recArgs[argPos].isNil or recArgs[argPos].kind != tV or
              int(recArgs[argPos].idx) != expectedVar:
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup induction hypothesis must reuse its motives and methods")
        inc methodArg
      methodArities[ordinal] = expectedMethodArity
  if seen.anyIt(not it):
    raise newException(CgUnsupported,
      "runtimeIndexedFamilyGroup is missing a constructor reduction")

  for ordinal in 0 ..< constructorCount:
    checkMethodBinderDoms(ctx,
      appArgs[parameterCount + motiveCount + ordinal],
      methodArities[ordinal],
      "runtimeIndexedFamilyGroup methods must bind each field and induction hypothesis")

  let valueSym = genSym(nskLet, "indexedFamilyGroupElimValue")
  let foldSym = genSym(nskProc, "indexedFamilyGroupElimFold")
  let nodeSym = genSym(nskParam, "indexedFamilyGroupElimNode")
  let familySym = genSym(nskParam, "indexedFamilyGroupElimFamily")
  let expectedSym = genSym(nskParam, "indexedFamilyGroupElimExpectedIndex")
  let fixedIndices = newTree(nnkBracket, mapping.runtimeIndexedFamilyFixedIndices.mapIt(
      newLit(it)))
  let constructorFamilyTags = newTree(nnkBracket, mapping.runtimeIndexedFamilyConstructorFamilyTags.mapIt(
      newLit(it)))
  var childCountsValues: seq[int] = @[]
  var childFamilyValues: seq[int] = @[]
  for positions in mapping.runtimeIndexedFamilyRecursiveArgumentPositions:
    childCountsValues.add(positions.len)
  for families in mapping.runtimeIndexedFamilyRecursiveArgumentFamilies:
    for childIndex in 0 ..< mapping.runtimeIndexedFamilyMaxChildren:
      childFamilyValues.add(if childIndex < families.len:
        families[childIndex] else: -1)
  let childCounts = newTree(nnkBracket, childCountsValues.mapIt(newLit(it)))
  let childFamilies = newTree(nnkBracket, childFamilyValues.mapIt(newLit(it)))
  var hoNodeType = copyNimTree(mapping.nimType)
  var hoParameterCarriers: seq[NimNode] = @[]
  if parameterCount > 0:
    var parameterCarriers: seq[NimNode] = @[]
    for parameterIndex in 0 ..< parameterCount:
      let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
        typeVars = ctx.reprTypeVarsAtEnv(env))
      parameterCarriers.add(nimReprType(parameterRt))
    hoParameterCarriers = parameterCarriers
    hoNodeType = substIndexedFamilyParameters(hoNodeType,
      parameterCarriers)
  let hoNativeBool = ctx.hasNativeBoolMapping
  let hoReprProcs = ctx.reprProcs
  proc hoTeleCarrier(nativeBool: bool, teleIsBool: bool): NimNode =
    if teleIsBool and nativeBool: ident"bool"
    else: ident"int"
  proc hoIndexCode(nativeBool: bool,
      reprProcs: typeof(ctx.reprProcs), node: NimNode,
      expr: RuntimeNatIndexExpr, fieldPosition: int,
      teleSyms: seq[NimNode], teleIsBool: seq[bool],
      ordinal = -1): NimNode =
    ## Expected child index of a higher-order payload invocation
    ## (#581): constructor-argument leaves read the node's stored
    ## scalar arguments, telescope leaves read the invocation
    ## arguments (Bool converted to the canonical carrier).
    case expr.kind
    of rnieLiteral:
      newLit(expr.literal)
    of rnieArgument:
      if expr.argumentPosition < fieldPosition:
        newCall(bindSym"runtimeIndexedFamilyNatArgument", node,
          newLit(expr.argumentPosition))
      else:
        let teleIx = expr.argumentPosition - fieldPosition
        if teleIx < 0 or teleIx >= teleSyms.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup higher-order index descriptor " &
            "is inconsistent")
        if teleIsBool[teleIx]:
          (if nativeBool: newCall(ident"ord", copyNimTree(teleSyms[teleIx]))
          else: newCall(bindSym"runtimeBoolIndexValue",
            copyNimTree(teleSyms[teleIx])))
        else:
          newCall(bindSym"natIndexAdd", copyNimTree(teleSyms[teleIx]),
            newLit(0))
    of rniePayloadArgument:
      # Payload leaf (#581): a compound telescope binder reads
      # its invocation argument carrier (`length xs`); otherwise
      # read the stored payload field of constructor `ordinal`,
      # which must precede the field whose index is evaluated.
      if expr.argumentPosition >= fieldPosition:
        let teleIx = expr.argumentPosition - fieldPosition
        if teleIx < 0 or teleIx >= teleSyms.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup higher-order payload-typed index argument " &
            "is not a telescope argument")
        return copyNimTree(teleSyms[teleIx])
      if ordinal < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order payload-typed index argument is not an " &
          "earlier constructor payload field")
      let fieldIndex = mapping
        .runtimeIndexedFamilyPayloadArgumentPositions[ordinal]
        .find(expr.argumentPosition)
      if fieldIndex < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order payload-typed index argument is not a " &
          "stored payload field")
      var payload = newCall(bindSym"runtimeIndexedFamilyPayload", node)
      for _ in 0 ..< ordinal:
        payload = newDotExpr(payload, ident"b")
      if ordinal < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
        payload = newDotExpr(payload, ident"a")
      newDotExpr(payload, ident("field" & $fieldIndex))
    of rnieSuc, rnieNot:
      if expr.operand.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order index descriptor " &
          "is incomplete")
      let operand = hoIndexCode(nativeBool, reprProcs, node, expr.operand[],
        fieldPosition, teleSyms, teleIsBool, ordinal)
      if expr.kind == rnieSuc:
        newCall(bindSym"natIndexSucc", operand)
      else:
        newCall(bindSym"boolIndexNot", operand)
    of rnieAdd, rnieMul, rnieMin:
      if expr.left.isNil or expr.right.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order index descriptor " &
          "is incomplete")
      let left = hoIndexCode(nativeBool, reprProcs, node, expr.left[], fieldPosition,
        teleSyms, teleIsBool, ordinal)
      let right = hoIndexCode(nativeBool, reprProcs, node, expr.right[],
        fieldPosition, teleSyms, teleIsBool, ordinal)
      if expr.kind == rnieAdd:
        newCall(bindSym"natIndexAdd", left, right)
      elif expr.kind == rnieMul:
        newCall(bindSym"natIndexMul", left, right)
      else:
        newCall(bindSym"natIndexMin", left, right)
    of rnieIf:
      if expr.condition.isNil or expr.thenIndex.isNil or
          expr.elseIndex.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order index descriptor " &
          "is incomplete")
      newCall(bindSym"natIndexCond",
        hoIndexCode(nativeBool, reprProcs, node, expr.condition[], fieldPosition,
          teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.thenIndex[], fieldPosition,
          teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.elseIndex[], fieldPosition,
          teleSyms, teleIsBool, ordinal))
    of rnieCall:
      if expr.calleeRefId notin reprProcs:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order defined-function " &
          "index has no compiled representation proc")
      if reprProcs[expr.calleeRefId].bodyOnlyGeneric:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order defined-function " &
          "index callee has a type parameter mentioned only in its " &
          "body, which an index descriptor cannot instantiate")
      var call = newCall(ident(reprProcs[expr.calleeRefId].name))
      for i, arg in expr.callArgs:
        if arg.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup higher-order index descriptor " &
            "is incomplete")
        call.add(definedIndexCallArgCode(nativeBool,
          i < expr.callArgIsBool.len and expr.callArgIsBool[i],
          hoIndexCode(nativeBool, reprProcs, node, arg[], fieldPosition, teleSyms,
            teleIsBool)))
      definedIndexCallResultCode(nativeBool,
        expr.callResultIsBool, call, expr.callResultIsPayload)
    of rnieConstructor:
      var argCodes: seq[NimNode] = @[]
      for arg in expr.ctorArgs:
        if arg.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup higher-order index descriptor " &
            "is incomplete")
        argCodes.add(hoIndexCode(nativeBool, reprProcs, node, arg[],
          fieldPosition, teleSyms, teleIsBool, ordinal))
      let built = descriptorConstructorCode(expr, argCodes,
        nativeBool)
      if built.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order constructor " &
          "payload index is unsupported")
      built
    of rniePlaceholder:
      ident(expr.placeholderName)
    of rnieElim:
      if expr.elimZero.isNil or
          (expr.elimHead != "eqElim" and
            (expr.elimStep.isNil or expr.elimScrut.isNil)):
        raise newException(CgUnsupported,
          "runtimeIndexedFamilyGroup higher-order index descriptor " &
          "is incomplete")
      let zero = hoIndexCode(nativeBool, reprProcs, node,
        expr.elimZero[], fieldPosition, teleSyms, teleIsBool,
        ordinal)
      if expr.elimHead == "eqElim": return zero
      descriptorElimCode(expr, zero,
        hoIndexCode(nativeBool, reprProcs, node, expr.elimStep[],
          fieldPosition, teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.elimScrut[],
          fieldPosition, teleSyms, teleIsBool, ordinal))
  var foldBody = newStmtList(newCall(
    bindSym"validateRuntimeIndexedFamilyGroupValueShallow", nodeSym,
    familySym, expectedSym, constructorFamilyTags, fixedIndices, childCounts,
    childFamilies))
  var dispatch = newNimNode(nnkCaseStmt)
  dispatch.add(newCall(bindSym"runtimeIndexedFamilyConstructor", nodeSym))
  for ordinal in 0 ..< constructorCount:
    let payloadPositions =
      mapping.runtimeIndexedFamilyPayloadArgumentPositions[ordinal]
    let recursivePositions =
      mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ordinal]
    var branch = newStmtList()
    # Payload accessor returns by reference; reading fields
    # through it avoids copying the whole Layout (seq fields
    # included) into a let per fold node (Gate 4, #581).
    let payload = newCall(bindSym"runtimeIndexedFamilyPayload", nodeSym)
    var methodArgs: seq[NimNode] = @[]
    for position in 0 ..< mapping.runtimeIndexedFamilyArgumentCounts[ordinal]:
      let fieldSym = genSym(nskLet, "indexedFamilyGroupElimField")
      if ordinal < mapping
            .runtimeIndexedFamilyErasedArgumentPositions.len and
          position in mapping
            .runtimeIndexedFamilyErasedArgumentPositions[ordinal]:
        # Erased field (#581): no carrier storage; the method
        # binder is quantity-0, so a dummy keeps de Bruijn
        # alignment and is never read relevantly.
        branch.add(newLetStmt(fieldSym, newLit(0)))
      elif position == mapping.runtimeIndexedFamilyIndexArgumentPositions[ordinal]:
        let storedIndex = newCall(bindSym"runtimeIndexedFamilyIndex", nodeSym)
        branch.add(newLetStmt(fieldSym,
          if position in
              mapping.runtimeIndexedFamilyBoolArgumentPositions[ordinal]:
            ctx.indexToBoolCode(storedIndex)
          else:
            storedIndex))
      elif position in mapping.runtimeIndexedFamilyNatArgumentPositions[ordinal]:
        let storedArgument = newCall(
          bindSym"runtimeIndexedFamilyNatArgument", nodeSym,
          newLit(position))
        branch.add(newLetStmt(fieldSym,
          if position in
              mapping.runtimeIndexedFamilyBoolArgumentPositions[ordinal]:
            ctx.indexToBoolCode(storedArgument)
          else:
            storedArgument))
      else:
        let childOrdinal = recursivePositions.find(position)
        if childOrdinal >= 0:
          let childResult = genSym(nskLet, "indexedFamilyGroupElimChildResult")
          # One owned copy for the method field; the fold recursion
          # borrows it. A second let would pay another ORC cycle
          # marking per node (Gate 4 dispatch cost, #581).
          branch.add(newLetStmt(fieldSym,
            newCall(bindSym"runtimeIndexedFamilyChild", nodeSym,
              newLit(childOrdinal))))
          let expectedChildIndex = newCall(
            bindSym"runtimeIndexedFamilyChildExpectedIndex", nodeSym,
            newLit(childOrdinal))
          branch.add(newLetStmt(childResult, newCall(foldSym, fieldSym,
            newLit(mapping.runtimeIndexedFamilyRecursiveArgumentFamilies[
              ordinal][childOrdinal]), expectedChildIndex)))
          methodArgs.add(fieldSym)
          methodArgs.add(childResult)
          continue
        let payloadOrdinal = payloadPositions.find(position)
        if payloadOrdinal < 0:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup constructor has an unmapped payload field")
        var fieldValue = copyNimTree(payload)
        for _ in 0 ..< ordinal:
          fieldValue = newDotExpr(fieldValue, ident"b")
        if ordinal < constructorCount - 1:
          fieldValue = newDotExpr(fieldValue, ident"a")
        fieldValue = newDotExpr(fieldValue, ident("field" & $payloadOrdinal))
        let hoOrdinal = hoArgumentPositions(ordinal).find(position)
        if hoOrdinal >= 0:
          # Higher-order field (#581): the stored type-erased
          # closure is wrapped twice -- the method field validates
          # the produced node's family/index per invocation, and
          # the IH folds it at the expected index. A
          # parameter/scalar/external target does not admit in
          # a mutual group (rejected at declaration); fail
          # closed here too.
          if mapping.runtimeIndexedFamilyHoPayloadFamilies[
              ordinal][hoOrdinal] < 0:
            raise newException(CgUnsupported,
              "runtimeIndexedFamilyGroup parameter, scalar, or " &
              "external higher-order payload does not admit")
          let storedSym = genSym(nskLet, "indexedFamilyGroupHoStored")
          branch.add(newLetStmt(storedSym, fieldValue))
          let teleIsBool = mapping
            .runtimeIndexedFamilyHoPayloadTeleIsBool[ordinal][hoOrdinal]
          let teleDomains = hoTeleDomainsOf(mapping, ordinal,
            hoOrdinal)
          let teleCarriers = hoTeleCarriersOf(mapping, ordinal,
            hoOrdinal).mapIt(
              if hoParameterCarriers.len > 0:
                substIndexedFamilyParameters(it,
                  hoParameterCarriers)
              else: it)
          proc hoTeleChecks(teleSyms: seq[NimNode]): NimNode =
            result = newStmtList()
            for teleIx, desc in teleDomains:
              if teleDomainIsScalar(desc): continue
              var lengthCodes: seq[NimNode] = @[]
              for lenExpr in desc.vecLengths:
                lengthCodes.add(
                  if lenExpr.kind == rnieLiteral and
                      lenExpr.literal < 0: nil
                  else: hoIndexCode(hoNativeBool, hoReprProcs,
                    nodeSym, lenExpr, position, teleSyms,
                    teleIsBool, ordinal))
              result.add(teleDomainCheckCode(desc,
                teleSyms[teleIx], hoNativeBool, lengthCodes))
          let targetFamily = mapping
            .runtimeIndexedFamilyHoPayloadFamilies[ordinal][hoOrdinal]
          proc hoClosure(resultType: NimNode,
              body: proc(teleSyms: seq[NimNode]): NimNode): NimNode =
            var teleSyms: seq[NimNode] = @[]
            var formal = newNimNode(nnkFormalParams)
            formal.add(resultType)
            for teleIx, isBool in teleIsBool:
              let teleSym = genSym(nskParam, "indexedFamilyGroupHoArg" & $teleIx)
              teleSyms.add(teleSym)
              formal.add(newIdentDefs(teleSym,
                hoTeleCarrierAt(teleCarriers, teleIsBool, teleIx,
                  hoNativeBool), newEmptyNode()))
            newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
              newEmptyNode(), formal, newTree(nnkPragma, ident"closure"),
              newEmptyNode(), body(teleSyms))
          proc producedNode(teleSyms: seq[NimNode]): NimNode =
            var call = newCall(copyNimTree(storedSym))
            for teleSym in teleSyms: call.add(copyNimTree(teleSym))
            newTree(nnkCast, copyNimTree(hoNodeType), call)
          let fieldClosure = hoClosure(copyNimTree(hoNodeType),
            proc(teleSyms: seq[NimNode]): NimNode =
              let producedSym = genSym(nskLet,
                "indexedFamilyGroupHoProduced")
              let expectedCode = hoIndexCode(hoNativeBool, hoReprProcs, nodeSym, mapping
                .runtimeIndexedFamilyHoPayloadIndices[ordinal][hoOrdinal],
                position, teleSyms, teleIsBool, ordinal)
              newStmtList(hoTeleChecks(teleSyms),
                newLetStmt(producedSym, producedNode(teleSyms)),
                newTree(nnkIfStmt, newTree(nnkElifBranch,
                  newTree(nnkInfix, ident"or",
                    newCall(ident"isNil", producedSym),
                    newTree(nnkInfix, ident"or",
                      newTree(nnkInfix, ident"!=",
                        newCall(bindSym"runtimeIndexedFamilyFamilyTag",
                          producedSym),
                        newLit(targetFamily)),
                      newTree(nnkInfix, ident"!=",
                        newCall(bindSym"runtimeIndexedFamilyIndex",
                          producedSym),
                        expectedCode))),
                  newStmtList(newTree(nnkRaiseStmt,
                    newCall(bindSym"newException", ident"ValueError",
                      newLit("runtime indexed-family higher-order " &
                        "payload produced a node of the wrong family " &
                        "or index")))))),
                producedSym))
          branch.add(newLetStmt(fieldSym, fieldClosure))
          ctx.registerBinderReprType(fieldSym,
            hoBinderReprType(teleDomains, teleCarriers, teleIsBool,
              hoNativeBool, ReprType(kind: repIndexedNat,
                hostType: copyNimTree(hoNodeType))))
          # The IH binder's host type flattens the telescope and a
          # function-valued motive result into one closure ABI
          # (`Pi(Nat, Pi(A, A))` is `proc(int, A): A`), so the IH
          # closure takes the motive's domains after the telescope
          # and applies the fold result to them; a curried
          # `proc(int): proc(A): A` mismatches the method body's
          # flattened application (#581).
          var ihDoms: seq[ReprType] = @[]
          var ihCod = resultRt
          while ihCod.kind == repFunc:
            ihDoms.add(ihCod.funcDom[])
            ihCod = ihCod.funcCod[]
          var ihRestSyms: seq[NimNode] = @[]
          var ihFormal = newNimNode(nnkFormalParams)
          ihFormal.add(nimReprType(ihCod))
          var ihTeleSyms: seq[NimNode] = @[]
          for teleIx, isBool in teleIsBool:
            let teleSym = genSym(nskParam, "indexedFamilyGroupHoArg" & $teleIx)
            ihTeleSyms.add(teleSym)
            ihFormal.add(newIdentDefs(teleSym,
              hoTeleCarrierAt(teleCarriers, teleIsBool, teleIx,
                hoNativeBool), newEmptyNode()))
          for dom in ihDoms:
            let restSym = genSym(nskParam, "indexedFamilyGroupHoRest")
            ihRestSyms.add(restSym)
            ihFormal.add(newIdentDefs(restSym, nimReprType(dom),
              newEmptyNode()))
          var ihBody = newCall(foldSym, producedNode(ihTeleSyms),
            newLit(targetFamily),
            hoIndexCode(hoNativeBool, hoReprProcs, nodeSym, mapping
              .runtimeIndexedFamilyHoPayloadIndices[ordinal][hoOrdinal],
              position, ihTeleSyms, teleIsBool, ordinal))
          if ihRestSyms.len > 0:
            var applied = newCall(ihBody)
            for restSym in ihRestSyms: applied.add(restSym)
            ihBody = applied
          let ihClosure = newTree(nnkLambda, newEmptyNode(),
            newEmptyNode(), newEmptyNode(), ihFormal,
            newTree(nnkPragma, ident"closure"), newEmptyNode(),
            newStmtList(hoTeleChecks(ihTeleSyms), ihBody))
          let ihSym = genSym(nskLet, "indexedFamilyGroupHoIh")
          branch.add(newLetStmt(ihSym, ihClosure))
          ctx.registerBinderReprType(ihSym,
            hoBinderReprType(teleDomains, teleCarriers, teleIsBool,
              hoNativeBool, resultRt))
          methodArgs.add(fieldSym)
          methodArgs.add(ihSym)
          continue
        let containerOrdinal = containerArgumentPositions(ordinal)
          .find(position)
        if containerOrdinal >= 0:
          # Nested container field (#581): reconstruct the
          # checked container from erased storage; the IH folds
          # each element at the descriptor expected index,
          # validating family and index eagerly before the
          # method consumes the field.
          let storedSym = genSym(nskLet,
            "indexedFamilyGroupContainerStored")
          branch.add(newLetStmt(storedSym, fieldValue))
          let containerKind = mapping
            .runtimeIndexedFamilyContainerPayloadKinds[ordinal][
              containerOrdinal]
          let chain = containerPayloadChainOf(mapping, ordinal,
            containerOrdinal)
          let chainOtherKinds = containerPayloadChainOtherKindsOf(
            mapping, ordinal, containerOrdinal)
          let hoTele = containerPayloadHoTeleOf(mapping, ordinal,
            containerOrdinal)
          let hoTeleDomains = containerHoTeleDomainsOf(mapping,
            ordinal, containerOrdinal)
          let hoTeleCarriers = containerHoTeleCarriersOf(mapping,
            ordinal, containerOrdinal).mapIt(
              if hoParameterCarriers.len > 0:
                substIndexedFamilyParameters(it,
                  hoParameterCarriers)
              else: it)
          let otherKind = mapping
            .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
              ordinal][containerOrdinal]
          let effChain = if chain.len > 0: chain
            else: @[containerKind]
          let effOtherKinds = if chain.len > 0: chainOtherKinds
            else: @[otherKind]
          proc containerExpected(teleSyms: seq[NimNode]): NimNode =
            ## Expected leaf index for one higher-order
            ## invocation (#581): deep chains read the Sigma and
            ## telescope placeholders bound around the call;
            ## one-level leaves read the Sigma other component
            ## and invocation arguments as telescope leaves.
            if chain.len > 1:
              hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                mapping
                  .runtimeIndexedFamilyContainerPayloadIndices[
                    ordinal][containerOrdinal], position, @[], @[],
                ordinal)
            else:
              var syms: seq[NimNode] = @[]
              var kinds: seq[bool] = @[]
              if containerKind == containerPayloadSigmaSecond:
                syms.add(newTree(nnkBracketExpr,
                  copyNimTree(storedSym), newLit(0)))
                kinds.add(otherKind == 1)
              syms.add(teleSyms)
              kinds.add(hoTele)
              hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                mapping
                  .runtimeIndexedFamilyContainerPayloadIndices[
                    ordinal][containerOrdinal], position, syms,
                kinds, ordinal)
          proc containerTeleChecks(
              teleSyms: seq[NimNode]): NimNode =
            ## Invocation-time compound telescope validation
            ## (#581) for a container-of-HO leaf.
            result = newStmtList()
            if hoTeleDomains.allIt(teleDomainIsScalar(it)):
              return result
            for teleIx, desc in hoTeleDomains:
              if teleDomainIsScalar(desc): continue
              var lengthCodes: seq[NimNode] = @[]
              for lengthExpr in desc.vecLengths:
                if lengthExpr.kind == rnieLiteral and lengthExpr.literal < 0:
                  lengthCodes.add(nil)
                elif chain.len > 1:
                  lengthCodes.add(hoIndexCode(hoNativeBool,
                    hoReprProcs, nodeSym, lengthExpr, position,
                    @[], @[], ordinal))
                else:
                  var syms: seq[NimNode] = @[]
                  var kinds: seq[bool] = @[]
                  if containerKind ==
                      containerPayloadSigmaSecond:
                    syms.add(newTree(nnkBracketExpr,
                      copyNimTree(storedSym), newLit(0)))
                    kinds.add(otherKind == 1)
                  syms.add(teleSyms)
                  kinds.add(hoTele)
                  lengthCodes.add(hoIndexCode(hoNativeBool,
                    hoReprProcs, nodeSym, lengthExpr, position,
                    syms, kinds, ordinal))
              result.add(teleDomainCheckCode(desc,
                copyNimTree(teleSyms[teleIx]), hoNativeBool,
                lengthCodes))
          if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
            # Deep chain / higher-order leaf (#581): validate
            # boxed structure and Vec lengths before
            # reconstructing; leaves fold (and validate)
            # through the IH below.
            let chainVecLengths =
              containerPayloadChainVecLengthsOf(mapping, ordinal,
                containerOrdinal)
            let ctxPtr = unsafeAddr ctx
            branch.add(containerPayloadValidateChainCode(effChain,
              effOtherKinds, storedSym, hoNativeBool,
              proc(layer: int): NimNode =
                if layer < chainVecLengths.len:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    chainVecLengths[layer], position, @[], @[],
                    ordinal)
                elif containerKind == containerPayloadVec:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    mapping
                      .runtimeIndexedFamilyContainerPayloadVecLengths[
                        ordinal][containerOrdinal], position, @[],
                    @[], ordinal)
                else: nil,
              proc(elem: NimNode): NimNode =
                newTree(nnkDiscardStmt, elem),
              hoTele,
              containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                containerOrdinal, unsafeAddr ctx.reps),
              hoNodeType, hoTeleCarriers,
              validateWrapperPayload = proc(info: WrapperLayerInfo,
                  node: NimNode, ctorIndex: int): NimNode =
                wrapperPayloadValidationCode(ctxPtr, info,
                  node, ctorIndex)))
          let ctxPtr = unsafeAddr ctx
          branch.add(newLetStmt(fieldSym,
            if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
              containerPayloadReconstructChainCode(effChain,
                effOtherKinds, storedSym, hoNodeType,
                hoNativeBool, hoTele,
                proc(produced: NimNode,
                    teleSyms: seq[NimNode]): NimNode =
                  let producedSym = genSym(nskLet,
                    "indexedFamilyGroupContainerHoProduced")
                  var body = newStmtList()
                  if chain.len > 1:
                    body.add(containerHoTeleBindings(hoTele,
                      teleSyms, hoNativeBool, hoTeleDomains))
                  body.add(containerTeleChecks(teleSyms))
                  body.add(newLetStmt(producedSym, produced))
                  body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
                    newTree(nnkInfix, ident"or",
                      newCall(ident"isNil", producedSym),
                      newTree(nnkInfix, ident"or",
                        newTree(nnkInfix, ident"!=",
                          newCall(
                            bindSym"runtimeIndexedFamilyFamilyTag",
                            producedSym),
                          newLit(mapping
                            .runtimeIndexedFamilyContainerPayloadFamilies[
                              ordinal][containerOrdinal])),
                        newTree(nnkInfix, ident"!=",
                          newCall(bindSym"runtimeIndexedFamilyIndex",
                            producedSym),
                          containerExpected(teleSyms)))),
                    newStmtList(newTree(nnkRaiseStmt,
                      newCall(bindSym"newException", ident"ValueError",
                        newLit("runtime indexed-family nested " &
                          "container higher-order payload produced " &
                          "a node of the wrong family or index")))))))
                  body.add(producedSym)
                  body,
                containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                  containerOrdinal, unsafeAddr ctx.reps),
                hoTeleCarriers,
                wrapWrapperHo = proc(info: WrapperLayerInfo,
                    node: NimNode, ctorIndex, fieldIndex: int,
                    field: NimNode): NimNode =
                  wrapperExternalHoPresentCode(ctxPtr, info,
                    node, ctorIndex, fieldIndex, field))
            else:
              containerPayloadReconstructCode(containerKind,
                storedSym, hoNodeType)))
          let targetFamily = mapping
            .runtimeIndexedFamilyContainerPayloadFamilies[ordinal][
              containerOrdinal]
          var teleSyms: seq[NimNode] = @[]
          var teleIsBool: seq[bool] = @[]
          if chain.len <= 1 and
              containerKind == containerPayloadSigmaSecond:
            teleSyms.add(newTree(nnkBracketExpr, copyNimTree(storedSym),
              newLit(0)))
            teleIsBool.add(otherKind == 1)
          let expectedCode = if hoTele.len > 0: newLit(0)
            else: hoIndexCode(hoNativeBool, hoReprProcs,
              nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadIndices[ordinal][
                  containerOrdinal], position, teleSyms, teleIsBool,
                ordinal)
          if chain.len <= 1 and containerKind == containerPayloadVec and
              hoTele.len == 0:
            let lengthCode = hoIndexCode(hoNativeBool, hoReprProcs,
              nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ordinal][containerOrdinal], position, @[], @[], ordinal)
            branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
              newTree(nnkInfix, ident"!=",
                newDotExpr(copyNimTree(fieldSym), ident"len"),
                lengthCode),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(bindSym"newException", ident"ValueError",
                  newLit("runtime indexed-family nested container " &
                    "Vec payload length does not match its index")))))))
          let ihSym = genSym(nskLet, "indexedFamilyGroupContainerIh")
          branch.add(newLetStmt(ihSym,
            if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
              containerPayloadIhChainCode(effChain, effOtherKinds,
                fieldSym, hoNodeType, nimReprType(resultRt),
                hoNativeBool,
                proc(elem: NimNode): NimNode =
                  newCall(foldSym, elem, newLit(targetFamily),
                    copyNimTree(expectedCode)),
                hoTele,
                proc(elem: NimNode,
                    teleSyms: seq[NimNode]): NimNode =
                  var call = newCall(copyNimTree(elem))
                  for teleSym in teleSyms:
                    call.add(copyNimTree(teleSym))
                  var body = newStmtList()
                  if chain.len > 1:
                    body.add(containerHoTeleBindings(hoTele,
                      teleSyms, hoNativeBool, hoTeleDomains))
                  body.add(containerTeleChecks(teleSyms))
                  body.add(newCall(foldSym, call,
                    newLit(targetFamily),
                    containerExpected(teleSyms)))
                  body,
                containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                  containerOrdinal, unsafeAddr ctx.reps),
                hoTeleCarriers)
            else:
              containerPayloadIhCode(containerKind, fieldSym,
                hoNodeType, nimReprType(resultRt),
                proc(elem: NimNode): NimNode =
                  newCall(foldSym, elem, newLit(targetFamily),
                    copyNimTree(expectedCode)))))
          methodArgs.add(fieldSym)
          methodArgs.add(ihSym)
          continue
        branch.add(newLetStmt(fieldSym, fieldValue))
      methodArgs.add(fieldSym)
    var methodBody = appArgs[parameterCount + motiveCount + ordinal]
    for _ in 0 ..< methodArities[ordinal]:
      methodBody = methodBody.scope.bdy
    var bodyEnv: seq[NimNode] = @[]
    for arg in methodArgs.reversed:
      bodyEnv.add(arg)
    bodyEnv.add(env)
    # The method body is in its member motive result's position
    # (#867), mirroring the single-family fold: a callback motive's
    # lambda compiles through the func-value path under the result
    # descriptor, and data constructions select their shape from it.
    let familyTag = mapping.runtimeIndexedFamilyConstructorFamilyTags[ordinal]
    let memberRt = motiveRts[familyTag]
    let savedExpected = ctx.expectedRepr
    let savedHasExpected = ctx.hasExpectedRepr
    ctx.expectedRepr = memberRt
    ctx.hasExpectedRepr = true
    let methodCode = if memberRt.kind == repFunc:
        cgReprFuncValue(ctx, methodBody, bodyEnv, memberRt,
          forceClosure = true)
      else:
        cgRepr(ctx, methodBody, bodyEnv)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
    if motiveDependent[familyTag]:
      # Validate this node's result against the expected index
      # (#867): the motive result's de Bruijn context is
      # [value, index], so the check environment binds the node and
      # the expected index (as the canonical Bool carrier's host
      # value for a Bool-indexed member). A callable result gets
      # the invocation adapter; data positions run the shared
      # boundary walk's shape and indexed-family obligations.
      let foldedResult = genSym(nskLet, "indexedFamilyGroupFoldResult")
      branch.add(newTree(nnkLetSection,
        newIdentDefs(foldedResult, nimReprType(resultRt), methodCode)))
      let motiveEnv = @[nodeSym,
        if motiveIndexIsBool[familyTag]:
          ctx.indexToBoolCode(expectedSym)
        else:
          expectedSym]
      let motiveQtys = @[qOmega, qOmega]
      var motiveFailure = ""
      if reprPlanNeedsInvocationAdapter(memberRt):
        let adapted = adaptVecCallbackValue(ctx, memberRt,
          motiveResults[familyTag], foldedResult, motiveEnv, motiveQtys,
          newSeq[NimNode](if memberHasIndex[familyTag]: 2 else: 1) &
            ctx.reprTypeVarsAtEnv(env), motiveFailure)
        if adapted.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup dependent motive result cannot " &
            "be validated: " & motiveFailure)
        let discardedShape = newStmtList()
        let dataChecks = newStmtList()
        appendBoundaryChecks(ctx, memberRt, motiveResults[familyTag],
          foldedResult, motiveEnv, motiveQtys, false, discardedShape,
          dataChecks, motiveFailure, indexedChecksOnly = true)
        if motiveFailure.len > 0:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup dependent motive result cannot " &
            "be validated: " & motiveFailure)
        for stmt in dataChecks: branch.add(stmt)
        let adaptedSym = genSym(nskLet, "indexedFamilyGroupFoldAdapted")
        branch.add(newLetStmt(adaptedSym, adapted))
        branch.add(adaptedSym)
      else:
        let shapeChecks = newStmtList()
        let indexedChecks = newStmtList()
        appendBoundaryChecks(ctx, memberRt, motiveResults[familyTag],
          foldedResult, motiveEnv, motiveQtys, true, shapeChecks,
          indexedChecks, motiveFailure, indexedChecksOnly = true)
        if motiveFailure.len > 0:
          raise newException(CgUnsupported,
            "runtimeIndexedFamilyGroup dependent motive result cannot " &
            "be validated: " & motiveFailure)
        for stmt in shapeChecks: branch.add(stmt)
        for stmt in indexedChecks: branch.add(stmt)
        branch.add(foldedResult)
    else:
      branch.add(methodCode)
    dispatch.add(newTree(nnkOfBranch, newLit(ordinal), branch))
  dispatch.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
    newCall(bindSym"newException", ident"ValueError",
      newLit("runtimeIndexedFamilyGroup constructor tag is invalid"))))))
  foldBody.add(dispatch)
  var foldProc = newNimNode(nnkProcDef)
  foldProc.add(foldSym)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  var foldNodeType = copyNimTree(mapping.nimType)
  if parameterCount > 0:
    var parameterCarriers: seq[NimNode] = @[]
    for parameterIndex in 0 ..< parameterCount:
      let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
        typeVars = ctx.reprTypeVarsAtEnv(env))
      parameterCarriers.add(nimReprType(parameterRt))
    foldNodeType = substIndexedFamilyParameters(foldNodeType,
      parameterCarriers)
  var foldFormal = newNimNode(nnkFormalParams)
  foldFormal.add(nimReprType(resultRt))
  foldFormal.add(newIdentDefs(nodeSym, foldNodeType, newEmptyNode()))
  foldFormal.add(newIdentDefs(familySym, ident"int", newEmptyNode()))
  foldFormal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
  foldProc.add(foldFormal)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  foldProc.add(foldBody)
  let valueCode = cgRepr(ctx, appArgs[^1], env)
  let expectedIndex = if not enteredHasIndex:
      newLit(0)
    else:
      let indexCode = cgRepr(ctx,
        appArgs[parameterCount + motiveCount + constructorCount], env)
      if mapping.runtimeIndexedFamilyIndexIsBool:
        ctx.boolToIndexCode(indexCode)
      else:
        indexCode
  result = newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    foldProc,
    newLetStmt(valueSym, valueCode),
    newCall(foldSym, valueSym,
      newLit(mapping.runtimeIndexedFamilyFamilyTag), expectedIndex)))

proc cgReprIndexedFamilyElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode  # forward
proc cgReprCExprElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode  # forward
proc cgReprElimClosure(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                       env: seq[NimNode]): NimNode  # forward
proc cgReprCtor(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                env: seq[NimNode]): NimNode  # forward

proc sameReprType(a, b: ReprType): bool =
  ## Structural equality of two representation types: same host Nim type.
  ## Vector length indices are runtime values, not part of the host type,
  ## so only the vector flag is compared.
  if a.kind != b.kind: return false
  case a.kind
  of repUnit, repInt, repBool: true
  of repSeq: a.isVector == b.isVector and sameReprType(a.elem[], b.elem[])
  of repArray: a.arrayLen == b.arrayLen and sameReprType(a.elem[], b.elem[])
  of repOption: sameReprType(a.elem[], b.elem[])
  of repOpaque: sameNimTypeName(a.hostType, b.hostType)
  of repIndexedNat: sameNimTypeName(a.hostType, b.hostType)
  of repSigma:
    a.sigmaFields.len == b.sigmaFields.len and
      toSeq(0 ..< a.sigmaFields.len).allIt(
        sameReprType(a.sigmaFields[it], b.sigmaFields[it]))
  of repFunc:
    a.checkedDependentVecCallback == b.checkedDependentVecCallback and
      sameReprType(a.funcDom[], b.funcDom[]) and
      sameReprType(a.funcCod[], b.funcCod[])

proc sameReprHostShape(a, b: ReprType): bool =
  ## `sameReprType` ignoring `checkedDependentVecCallback`: that flag
  ## records whether a signature position's index mentions an earlier
  ## binder, not a host-layout difference. A dependent motive result
  ## `Pi(y, Vec A i)` and the definition result `Pi(y, Vec A n)` share
  ## one closure carrier although only the latter's index is a binder
  ## in scope (#867).
  if a.kind != b.kind: return false
  case a.kind
  of repUnit, repInt, repBool: true
  of repSeq: a.isVector == b.isVector and
      sameReprHostShape(a.elem[], b.elem[])
  of repArray: a.arrayLen == b.arrayLen and
      sameReprHostShape(a.elem[], b.elem[])
  of repOption: sameReprHostShape(a.elem[], b.elem[])
  of repOpaque: sameNimTypeName(a.hostType, b.hostType)
  of repIndexedNat: sameNimTypeName(a.hostType, b.hostType)
  of repSigma:
    a.sigmaFields.len == b.sigmaFields.len and
      toSeq(0 ..< a.sigmaFields.len).allIt(
        sameReprHostShape(a.sigmaFields[it], b.sigmaFields[it]))
  of repFunc:
    sameReprHostShape(a.funcDom[], b.funcDom[]) and
      sameReprHostShape(a.funcCod[], b.funcCod[])

proc motiveCodomain(motive: Term): Term  # forward
proc motiveTypeVars(ctx: CodegenCtx, motive: Term,
                    env: seq[NimNode] = @[]): seq[NimNode]  # forward

proc selectableExpectedRepr(expected, motiveRt: ReprType,
                            allowArraySelection = false): bool =
  ## Can branch constructions for a motive result of representation
  ## `motiveRt` select the enclosing position's `expected` descriptor at
  ## the construction site? The one shape change construction can make
  ## is a literal-length Vec building a `seq` where the descriptor is
  ## seq-based (a dependent Sigma component); it composes through
  ## Option, Sigma, function codomains, and container elements. The
  ## reverse (a seq-based motive result into a fixed array descriptor)
  ## is selectable only where the caller knows the branch result is
  ## not a varying-length fold accumulator (`allowArraySelection`):
  ## a single branch construction can build the array directly, but
  ## an accumulator whose length varies per step cannot.
  if sameReprType(expected, motiveRt):
    return true
  if expected.kind == repSeq and expected.isVector and
      motiveRt.kind == repArray and not expected.elem.isNil and
      not motiveRt.elem.isNil:
    return selectableExpectedRepr(expected.elem[], motiveRt.elem[],
      allowArraySelection)
  if allowArraySelection and expected.kind == repArray and
      expected.arrayLen >= 0 and motiveRt.kind == repSeq and
      motiveRt.isVector and not expected.elem.isNil and
      not motiveRt.elem.isNil:
    return selectableExpectedRepr(expected.elem[], motiveRt.elem[],
      allowArraySelection)
  if expected.kind == motiveRt.kind:
    case expected.kind
    of repSeq, repArray, repOption:
      if expected.kind == repArray and
          expected.arrayLen != motiveRt.arrayLen:
        return false
      if expected.kind == repSeq and
          expected.isVector != motiveRt.isVector:
        return false
      return not expected.elem.isNil and not motiveRt.elem.isNil and
        selectableExpectedRepr(expected.elem[], motiveRt.elem[],
          allowArraySelection)
    of repSigma:
      if expected.sigmaFields.len != motiveRt.sigmaFields.len:
        return false
      for i in 0 ..< expected.sigmaFields.len:
        if not selectableExpectedRepr(expected.sigmaFields[i],
            motiveRt.sigmaFields[i], allowArraySelection):
          return false
      return true
    of repFunc:
      return sameReprType(expected.funcDom[], motiveRt.funcDom[]) and
        selectableExpectedRepr(expected.funcCod[], motiveRt.funcCod[],
          allowArraySelection)
    else:
      return false
  false

proc reprContainsVecShape(rt: ReprType): bool  # forward

proc elimBranchRepr(ctx: CodegenCtx, resultRt: ReprType,
                    elimName: string,
                    allowArraySelection = false): ReprType =
  ## The descriptor eliminator branch results compile under: the
  ## enclosing position's expected descriptor when construction can
  ## select it (see `selectableExpectedRepr`), otherwise the motive
  ## result descriptor. An expected descriptor the branches cannot
  ## select fails closed by name instead of emitting ill-typed Nim
  ## or inserting an array/seq coercion.
  if not ctx.hasExpectedRepr:
    return resultRt
  if selectableExpectedRepr(ctx.expectedRepr, resultRt,
      allowArraySelection):
    return ctx.expectedRepr
  # A descriptor whose shape is unrelated to the motive result does
  # not describe this eliminator's result at all (e.g. a closure
  # codomain descriptor reaching a function-valued fold body):
  # ignore it rather than rejecting a shape that compiled before
  # propagation. Related Vec shapes that cannot select fail closed.
  let expected = ctx.expectedRepr
  let related = expected.kind == resultRt.kind or
    (expected.kind in {repSeq, repArray} and
      resultRt.kind in {repSeq, repArray})
  if not related or not reprContainsVecShape(expected):
    return resultRt
  let expectedName = reprTypeName(ctx.expectedRepr)
  let resultName = reprTypeName(resultRt)
  let rule = arraySeqConversionRule
  raise newException(CgUnsupported,
    "eliminator '" & elimName & "' branch result representation " &
    resultName & " cannot select the expected " & expectedName &
    " representation at the construction site without a coercion: " &
    rule)

proc elimBranchReprOpt(ctx: CodegenCtx, motive: Term,
                       elimName: string,
                       allowArraySelection = false):
                       tuple[found: bool, rt: ReprType] =
  ## `elimBranchRepr` for eliminators whose motive result was not
  ## previously required to denote a representation (natElim/boolElim
  ## enforced only that branch bodies compile). When the motive result
  ## has no representation and no expected descriptor is present, the
  ## caller keeps the old descriptor-free branch compilation; with an
  ## expected descriptor present, branches compile under it directly.
  var resultRt: ReprType
  try:
    resultRt = ctx.reprTypeOf(motiveCodomain(motive),
      typeVars = ctx.motiveTypeVars(motive))
  except CgUnsupported:
    if ctx.hasExpectedRepr:
      return (true, ctx.expectedRepr)
    return (false, ReprType(kind: repInt))
  (true, ctx.elimBranchRepr(resultRt, elimName, allowArraySelection))

proc reprContainsVecShape(rt: ReprType): bool =
  ## Whether construction-site selection could matter for this
  ## descriptor: a Vec array/seq choice anywhere inside it.
  case rt.kind
  of repSeq, repArray: true
  of repOption: reprContainsVecShape(rt.elem[])
  of repSigma: rt.sigmaFields.anyIt(reprContainsVecShape(it))
  of repFunc: reprContainsVecShape(rt.funcDom[]) or
      reprContainsVecShape(rt.funcCod[])
  else: false

proc cgReprElimBranch(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
                      branchRt: ReprType, elimName: string,
                      useBranchRt = true): NimNode =
  ## Compile an eliminator branch result under the branch descriptor:
  ## constructor chains select its array/seq shape, and an existing
  ## value of the other shape fails closed by name. With
  ## `useBranchRt = false` (no descriptor could be established) the
  ## branch compiles descriptor-free, as before this propagation.
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  if useBranchRt:
    ctx.rejectExistingArraySeqMismatch(t, env, branchRt,
      "an eliminator '" & elimName & "' branch result")
    ctx.expectedRepr = branchRt
    ctx.hasExpectedRepr = true
  else:
    ctx.hasExpectedRepr = false
  result = cgRepr(ctx, t, env)
  ctx.expectedRepr = savedExpected
  ctx.hasExpectedRepr = savedHasExpected

proc cgReprElimScrutinee(ctx: var CodegenCtx, t: Term,
                         env: seq[NimNode]): NimNode =
  ## Compile an eliminator scrutinee (or other non-branch argument):
  ## the enclosing expected descriptor describes the eliminator's
  ## result, never its scrutinee.
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  ctx.hasExpectedRepr = false
  result = cgRepr(ctx, t, env)
  ctx.expectedRepr = savedExpected
  ctx.hasExpectedRepr = savedHasExpected

proc termAppSpine(t: Term): tuple[head: Term, args: seq[Term]] =
  result.head = t
  while not result.head.isNil and result.head.kind == tApp:
    result.args.add(result.head.arg)
    result.head = result.head.fn
  result.args.reverse()

proc indexedVecCallbackSpec(ctx: CodegenCtx, ty: Term,
    spec: var InternalIndexedVecCallbackSpec): bool =
  ## Recognize only the callback needed by checked zip:
  ## `Pi(n: Nat, Vec B n -> Vec C (natMin i n))`. The free `i` is the
  ## surrounding Vec fold index; the caller supplies its runtime value when
  ## it constructs the closure. This parser is intentionally separate from
  ## `reprTypeOf`, which continues rejecting this type at user boundaries.
  if ty.isNil or ty.kind != tPi or ty.qty == q0 or ty.dom.isNil or
      ty.dom.kind != tR or ty.dom.refId notin ctx.refs or
      ctx.refs[ty.dom.refId].name != "Nat":
    return false
  let vectorPi = ty.scope.bdy
  if vectorPi.isNil or vectorPi.kind != tPi or vectorPi.qty == q0:
    return false
  let (_, inputArgs) = termAppSpine(vectorPi.dom)
  let (inputHead, _) = termAppSpine(vectorPi.dom)
  if inputHead.isNil or inputHead.kind != tR or
      inputHead.refId notin ctx.reps or
      not ctx.reps[inputHead.refId].isRuntimeVector or
      inputArgs.len != 2 or inputArgs[1].isNil or
      inputArgs[1].kind != tV or inputArgs[1].idx != 0:
    return false
  let (resultHead, resultArgs) = termAppSpine(vectorPi.scope.bdy)
  if resultHead.isNil or resultHead.kind != tR or
      resultHead.refId notin ctx.reps or
      not ctx.reps[resultHead.refId].isRuntimeVector or
      resultArgs.len != 2:
    return false
  let (minHead, minArgs) = termAppSpine(resultArgs[1])
  if minHead.isNil or minHead.kind != tR or minHead.refId notin ctx.refs or
      ctx.refs[minHead.refId].name != "natMin" or minArgs.len != 2 or
      minArgs[0].isNil or minArgs[0].kind != tV or minArgs[0].idx != 3 or
      minArgs[1].isNil or minArgs[1].kind != tV or minArgs[1].idx != 1:
    return false
  try:
    let inputVecRt = ctx.reprTypeOf(vectorPi.dom,
      typeVars = ctx.reprTypeVars)
    let outputVecRt = ctx.reprTypeOf(vectorPi.scope.bdy,
      typeVars = ctx.reprTypeVars)
    if inputVecRt.kind != repSeq or not inputVecRt.isVector or
        outputVecRt.kind != repSeq or not outputVecRt.isVector:
      return false
    let intRt = ReprType(kind: repInt)
    let inputRt = ReprType(kind: repFunc, funcDom: boxRepr(intRt),
      funcCod: boxRepr(ReprType(kind: repFunc,
        funcDom: boxRepr(inputVecRt), funcCod: boxRepr(outputVecRt))))
    spec = InternalIndexedVecCallbackSpec(reprType: inputRt,
      inputElem: inputVecRt.elem[], outputElem: outputVecRt.elem[])
    true
  except CgUnsupported:
    false

proc flattenFuncType(rt: ReprType): tuple[doms: seq[ReprType], cod: ReprType] =
  ## The flattened reading of a (possibly curried) function representation:
  ## `repFunc(d1, repFunc(d2, R))` is `proc (d1, d2): R {.closure.}`.
  result.doms = @[]
  var cur = rt
  while cur.kind == repFunc:
    result.doms.add(cur.funcDom[])
    cur = cur.funcCod[]
  result.cod = cur

proc termMentionsClosureOuter(t: Term, localDepth: int, depth = 0): bool =
  ## After peeling a closure's lambda spine, a variable at or beyond the
  ## lambda-local depth refers to the surrounding codegen environment.  Keep
  ## genuinely closed closures as nimcall procs: Nim otherwise shares the
  ## enclosing closure environment between sibling closures, which can make
  ## a nil-case closure capture the fold's accumulator and create a cycle.
  if t.isNil: return false
  case t.kind
  of tV: t.idx >= localDepth + depth
  of tPi, tSi, tLam:
    termMentionsClosureOuter(t.dom, localDepth, depth) or
      termMentionsClosureOuter(t.scope.bdy, localDepth, depth + 1)
  of tApp:
    termMentionsClosureOuter(t.fn, localDepth, depth) or
      termMentionsClosureOuter(t.arg, localDepth, depth)
  of tPair:
    termMentionsClosureOuter(t.pFst, localDepth, depth) or
      termMentionsClosureOuter(t.pSnd, localDepth, depth) or
      termMentionsClosureOuter(t.pScope.bdy, localDepth, depth + 1)
  of tFst, tSnd, tAbsurd:
    termMentionsClosureOuter(t.sub, localDepth, depth)
  of tLet:
    termMentionsClosureOuter(t.letVal, localDepth, depth) or
      termMentionsClosureOuter(t.letTy, localDepth, depth) or
      termMentionsClosureOuter(t.letScope.bdy, localDepth, depth + 1)
  of tPrim:
    termMentionsClosureOuter(t.primTy, localDepth, depth)
  of tMeta:
    for s in t.metaSpine:
      if termMentionsClosureOuter(s, localDepth, depth): return true
    false
  else: false

proc cgReprClosure(ctx: var CodegenCtx, t: Term,
                   env: seq[NimNode], expected: ReprType,
                   forceClosure = false): NimNode =
  ## Representation closure for a checked lambda passed as a function value.
  ## The callback's q1 binders have the same host representation as ordinary
  ## binders; quantity is enforced by the checked term and does not require a
  ## second runtime representation.
  var cur = t
  # The expected type remaining after the lambda spine actually present:
  # a curried lambda may stop early and return a function value (e.g.
  # `lam(u: Nat) => suc`), in which case the closure returns a closure
  # rather than the fully-flattened codomain.
  var remaining = expected
  var formal: seq[NimNode] = @[]
  var innerEnv = env
  var localDepth = 0
  while not cur.isNil and cur.kind == tLam:
    if cur.qty == q0:
      innerEnv = @[newLit(0)] & innerEnv
    else:
      if cur.dom.isNil:
        raise newException(CgUnsupported, "nil closure lambda domain")
      # The lambda domain indexes through the enclosing environment
      # (method binders of a fold, earlier closure binders), so the
      # type variables align to `innerEnv`, not the definition
      # telescope alone: a generic group fold's rest-argument lambda
      # `lam(d: A)` sits past its method binders (#581).
      let rt = ctx.reprTypeOf(cur.dom,
        typeVars = ctx.reprTypeVarsAtEnv(innerEnv))
      let psym = nextCodegenSym(ctx, nskParam, "cgClosureArg")
      ctx.registerBinderReprType(psym, rt)
      formal.add(newIdentDefs(psym, nimReprType(rt), newEmptyNode()))
      innerEnv = @[psym] & innerEnv
    if remaining.kind == repFunc:
      remaining = remaining.funcCod[]
    inc localDepth
    cur = cur.scope.bdy
  if cur.isNil:
    raise newException(CgUnsupported, "nil closure body")
  let capturesOuter = termMentionsClosureOuter(cur, localDepth)
  var bodyCode: NimNode
  if remaining.kind == repFunc:
    # Flattened closure ABI: eta-expand the returned function value over
    # the remaining domains so the emitted proc matches the expected
    # flattened type (`lam(u: Nat) => suc` becomes `proc(u, y) = suc y`).
    let (doms, cod) = flattenFuncType(remaining)
    formal.insert(nimReprType(cod), 0)
    var call = newCall(cgReprFuncValue(ctx, cur, innerEnv, remaining))
    for dom in doms:
      let psym = nextCodegenSym(ctx, nskParam, "cgClosureEtaArg")
      ctx.registerBinderReprType(psym, dom)
      formal.add(newIdentDefs(psym, nimReprType(dom), newEmptyNode()))
      call.add(psym)
    bodyCode = call
  else:
    formal.insert(nimReprType(remaining), 0)
    let savedExpected = ctx.expectedRepr
    let savedHasExpected = ctx.hasExpectedRepr
    ctx.rejectExistingArraySeqMismatch(cur, innerEnv, remaining,
      "a closure result")
    ctx.expectedRepr = remaining
    ctx.hasExpectedRepr = true
    bodyCode = cgRepr(ctx, cur, innerEnv)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
  result = newProc(params = formal,
    pragmas = if capturesOuter or forceClosure:
                newTree(nnkPragma, ident"closure")
              else: newEmptyNode(),
    body = newStmtList(newTree(nnkReturnStmt, bodyCode)))

proc cgReprFuncValue(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
                     expected: ReprType, forceClosure = false): NimNode =
  ## Compile a term at a position whose expected representation is a
  ## function type (#805). Lambdas use the existing closure path. A bare or
  ## partially-applied constructor (e.g. `suc` passed to `map`, or
  ## `cons Nat x` awaiting its tail) eta-expands into a typed closure whose
  ## parameters are the expected runtime domains and whose body is the
  ## saturated constructor compiled by `cgReprCtor`; provided arguments are
  ## weakened under the new binders. The expected type comes from the
  ## checked binder/formal/element, so the remaining constructor telescope
  ## is known to match it up to the erased type/index arguments the
  ## saturated path already handles (a bare `some`/`cons` arrives with
  ## its type argument already instantiated from the expected type by
  ## the elaborator, Issue #869): if the saturated arity does not line
  ## up, `cgReprCtor` raises its named unsupported diagnostic instead
  ## of guessing. A bare or partially-applied definition — in particular an
  ## inline generic helper with only its type arguments supplied, e.g.
  ## `map[Nat, Nat]` as a definition body or `map[Nat, Nat](suc)` awaiting
  ## its list — eta-expands the same way, provided the remaining telescope
  ## is exactly the expected runtime domains: a remaining erased (q0)
  ## binder cannot be filled from the expected type, so that shape keeps
  ## the existing diagnostic instead of guessing. Anything else compiles
  ## as before.
  if t.isNil:
    raise newException(CgUnsupported, "nil function value")
  if t.kind == tLam:
    return cgReprClosure(ctx, t, env, expected, forceClosure)
  var argTerms: seq[Term] = @[]
  var head = t
  while not head.isNil and head.kind == tApp:
    argTerms.add(head.arg)
    head = head.fn
  if not head.isNil and head.kind == tR and head.refId in ctx.refs and
      ctx.refs[head.refId].kind == cgkDefn and expected.kind == repFunc and
      (head.refId in ctx.inlineGenericDefs or
       head.refId in ctx.reprProcs):
    let spine = if head.refId in ctx.inlineGenericDefs:
                  piQuantities(ctx.inlineGenericDefs[head.refId].tyTm)
                else: ctx.refs[head.refId].piQuantities
    let (doms, cod) = flattenFuncType(expected)
    if argTerms.len <= spine.len:
      let remaining = spine[argTerms.len .. ^1]
      if remaining.len == doms.len and remaining.allIt(it != q0):
        let k = doms.len
        var paramSyms: seq[NimNode] = @[]
        for j in 0 ..< k:
          let psym = nextCodegenSym(ctx, nskParam, "cgDefnEtaArg")
          ctx.registerBinderReprType(psym, doms[j])
          paramSyms.add(psym)
        var env2 = env
        for j in 0 ..< k:
          env2 = @[paramSyms[j]] & env2
        var full = shiftN(t, k)
        for j in 0 ..< k:
          full = Term(kind: tApp, fn: full, arg: vv(k - 1 - j))
        let savedExpected = ctx.expectedRepr
        let savedHasExpected = ctx.hasExpectedRepr
        ctx.expectedRepr = cod
        ctx.hasExpectedRepr = true
        let bodyCode = cgRepr(ctx, full, env2)
        ctx.expectedRepr = savedExpected
        ctx.hasExpectedRepr = savedHasExpected
        var formal: seq[NimNode] = @[nimReprType(cod)]
        for j in 0 ..< k:
          formal.add(newIdentDefs(paramSyms[j], nimReprType(doms[j]),
            newEmptyNode()))
        return newProc(params = formal,
          pragmas = newTree(nnkPragma, ident"closure"),
          body = newStmtList(newTree(nnkReturnStmt, bodyCode)))
  if head.isNil or head.kind != tR or head.refId notin ctx.refs or
      ctx.refs[head.refId].kind != cgkCtor or expected.kind != repFunc:
    return cgRepr(ctx, t, env)
  let r = ctx.refs[head.refId]
  var appArgs: seq[Term] = @[]
  for i in countdown(argTerms.high, 0):
    appArgs.add(argTerms[i])
  let (doms, cod) = flattenFuncType(expected)
  let k = doms.len
  var paramSyms: seq[NimNode] = @[]
  for j in 0 ..< k:
    # Issue #869: genSym symbols sharing a name redefine each other in
    # one parameter list (bare `cons` eta-expands over two arguments);
    # the definition path above already uses nextCodegenSym.
    paramSyms.add(nextCodegenSym(ctx, nskParam, "cgCtorEtaArg"))
  var env2 = env
  for j in 0 ..< k:
    env2 = @[paramSyms[j]] & env2
  var fullArgs: seq[Term] = @[]
  for arg in appArgs:
    fullArgs.add(shiftN(arg, k))
  for j in 0 ..< k:
    fullArgs.add(vv(k - 1 - j))
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  ctx.expectedRepr = cod
  ctx.hasExpectedRepr = true
  let bodyCode = cgReprCtor(ctx, r, fullArgs, env2)
  ctx.expectedRepr = savedExpected
  ctx.hasExpectedRepr = savedHasExpected
  var formal: seq[NimNode] = @[nimReprType(cod)]
  for j in 0 ..< k:
    formal.add(newIdentDefs(paramSyms[j], nimReprType(doms[j]),
      newEmptyNode()))
  newProc(params = formal,
    pragmas = newTree(nnkPragma, ident"closure"),
    body = newStmtList(newTree(nnkReturnStmt, bodyCode)))

proc cgReprInternalIndexedVecCallback(ctx: var CodegenCtx, t: Term,
    env: seq[NimNode], spec: InternalIndexedVecCallbackSpec,
    outerIndex: NimNode): NimNode =
  ## Build the narrow internal zip callback. The index and Vec argument are
  ## checked on entry; the returned Vec is checked against `min(i, n)` on
  ## exit. This helper is called only by `cgReprVecElim`; normal function
  ## signatures still go through `reprTypeOf` and reject dependent Vec
  ## callbacks.
  if t.isNil or t.kind != tLam or t.qty == q0 or t.dom.isNil or
      t.scope.bdy.isNil or t.scope.bdy.kind != tLam or
      t.scope.bdy.qty == q0 or t.scope.bdy.dom.isNil:
    raise newException(CgUnsupported,
      "internal indexed Vec callback must be a two-lambda n/Vec function")
  let nLam = t
  let vecLam = t.scope.bdy
  let nRt = ctx.reprTypeOf(nLam.dom, typeVars = ctx.reprTypeVars)
  let vecRt = ctx.reprTypeOf(vecLam.dom, typeVars = ctx.reprTypeVars)
  if nRt.kind != repInt or vecRt.kind != repSeq or not vecRt.isVector or
      not sameReprType(vecRt.elem[], spec.inputElem):
    raise newException(CgUnsupported,
      "internal indexed Vec callback arguments do not match its checked type")
  if not sameReprType(spec.outputElem,
      spec.reprType.funcCod[].funcCod[].elem[]):
    raise newException(CgUnsupported,
      "internal indexed Vec callback result does not match its checked type")

  let nSym = genSym(nskParam, "cgVecCallbackN")
  let ysSym = genSym(nskParam, "cgVecCallbackYs")
  let resultSym = genSym(nskLet, "cgVecCallbackResult")
  let bodyCode = cgRepr(ctx, vecLam.scope.bdy, @[ysSym, nSym] & env)
  var body = newStmtList()
  body.add(newCall(bindSym"validateRuntimeVectorLength", ysSym, nSym))
  body.add(newLetStmt(resultSym, bodyCode))
  body.add(newCall(bindSym"validateRuntimeVectorLength", resultSym,
    newCall(bindSym"min", outerIndex, nSym)))
  body.add(newTree(nnkReturnStmt, resultSym))
  var formal: seq[NimNode] = @[nimReprType(spec.reprType.funcCod[].funcCod[])]
  formal.add(newIdentDefs(nSym, ident"int", newEmptyNode()))
  formal.add(newIdentDefs(ysSym,
    newTree(nnkBracketExpr, ident"seq", nimReprType(spec.inputElem)),
    newEmptyNode()))
  let capturesIndex = outerIndex.kind notin {nnkIntLit, nnkInt8Lit,
    nnkInt16Lit, nnkInt32Lit, nnkInt64Lit}
  let capturesOuter = capturesIndex or
    termMentionsClosureOuter(vecLam.scope.bdy, 2)
  newProc(params = formal,
    pragmas = if capturesOuter: newTree(nnkPragma, ident"closure")
              else: newEmptyNode(),
    body = body)

proc cgReprArg(ctx: var CodegenCtx, t: Term,
               env: seq[NimNode]): NimNode =
  if not t.isNil and t.kind == tLam:
    raise newException(CgUnsupported,
      "lambda argument needs an expected representation closure type")
  else:
    cgRepr(ctx, t, env)

proc cgReprApp(ctx: var CodegenCtx, t: Term, env: seq[NimNode]): NimNode =
  ## Compile a `tApp` chain in the repr tier. Primitive Int ops become direct
  ## Nim arithmetic (the interpreter fires them as `x + y` etc. on machine
  ## ints, so this is exactly sound); immediately-applied lambdas are
  ## beta-reduced to let-bindings (the fragment's lambdas never escape —
  ## see below); anything else is a direct call of a compiled head.
  var argTerms: seq[Term] = @[]
  var head = t
  while head.kind == tApp:
    argTerms.add(head.arg)
    head = head.fn
  var appArgs: seq[Term] = @[]
  for i in countdown(argTerms.high, 0):
    appArgs.add(argTerms[i])
  # The enclosing expected descriptor describes this application's
  # result, not its arguments: constructor heads consume it, a
  # beta-reduced body inherits it, and every other head's arguments
  # compile under their own formal descriptors (or none).
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  ctx.hasExpectedRepr = false
  if head.kind == tPrim:
    # A repr-tier body only ever applies primops to ints (the signature
    # check admits only int-typed binders), so direct arithmetic is sound.
    if appArgs.len != 2:
      raise newException(CgUnsupported,
        "primitive op applied to " & $appArgs.len & " args, needs 2")
    let a = cgRepr(ctx, appArgs[0], env)
    let b = cgRepr(ctx, appArgs[1], env)
    let op = case head.primOp
      of opAdd: "+"
      of opSub: "-"
      of opMul: "*"
    return newTree(nnkInfix, ident(op), a, b)
  if head.kind == tR and head.refId in ctx.refs:
    let rh = ctx.refs[head.refId]
    if rh.kind == cgkElim:
      if appArgs.len < rh.nargs:
        # Issue #407 slice 2: a partially-applied eliminator eta-expands
        # into a typed closure proc instead of falling back.
        return cgReprElimClosure(ctx, rh, appArgs, env)
      if appArgs.len > rh.nargs:
        let elimCode = cgReprElim(ctx, rh, appArgs[0 ..< rh.nargs], env)
        var callbackSpec: InternalIndexedVecCallbackSpec
        if rh.name == "vecElim" and appArgs.len > 1 and
            indexedVecCallbackSpec(ctx, motiveCodomain(appArgs[1]),
              callbackSpec):
          # The internal indexed callback is a curried Eponym function but
          # uses Nim's flattened closure ABI. Apply the extra spine arguments
          # together so `VecElim ... n xs n ys` becomes `callback(n, ys)`.
          var call = newCall(elimCode)
          for i in rh.nargs ..< appArgs.len:
            call.add(cgReprArg(ctx, appArgs[i], env))
          return call
        var acc = elimCode
        for i in rh.nargs ..< appArgs.len:
          acc = newCall(acc, cgReprArg(ctx, appArgs[i], env))
        return acc
      # A saturated eliminator's branch results are in the enclosing
      # expected position: restore the descriptor so the match
      # compilers can refine it into their branches (scrutinees and
      # other non-branch arguments compile without it there).
      ctx.expectedRepr = savedExpected
      ctx.hasExpectedRepr = savedHasExpected
      return cgReprElim(ctx, rh, appArgs, env)
    if rh.kind == cgkCtor:
      ctx.expectedRepr = savedExpected
      ctx.hasExpectedRepr = savedHasExpected
      return cgReprCtor(ctx, rh, appArgs, env)
    if rh.kind == cgkPostulate and head.refId in ctx.postulateReprAdapters:
      # Issue #409 slice 3: a fully-applied call to a
      # `bindPostulateValue`-bound postulate whose type arguments match an
      # emitted repr-tier adapter becomes a direct call of the repr
      # forwarder. Value arguments compile in the repr tier; codecs run
      # only on the adapter's value boundary (type binders are erased,
      # their witnesses baked into the Value-tier adapter it calls).
      # Anything else (partial application, non-matching instantiation)
      # falls through to the existing paths below.
      for adapter in ctx.postulateReprAdapters[head.refId]:
        if appArgs.len != adapter.isTypeBinder.len: continue
        var keys: seq[string] = @[]
        var ok = true
        for i in 0 ..< appArgs.len:
          if adapter.isTypeBinder[i]:
            let k = postulateTypeArgKey409(ctx, appArgs[i])
            if k.len == 0:
              ok = false
              break
            keys.add(k)
        if not ok: continue
        if keys.join(";") != adapter.typeKey: continue
        var call = newCall(ident(adapter.procName))
        for i in 0 ..< appArgs.len:
          if not adapter.isTypeBinder[i]:
            call.add(cgReprArg(ctx, appArgs[i], env))
        return call
    if rh.kind in {cgkDefn, cgkPostulate} and head.refId in ctx.reprProcs and
        head.refId notin ctx.inlineGenericDefs:
      # Issue #401: a bound postulate with an emitted forwarder (see
      # `compilePostulateProcRepr`) is called directly, like a compiled
      # definition. A postulate without a forwarder stays outside the
      # fragment (the caller falls back to the Phase 1 backend).
      let qtys = if rh.kind == cgkPostulate:
        ctx.reprPostulateQtys.getOrDefault(head.refId, @[])
      else: rh.piQuantities
      let calleeSig = ctx.reprProcs[head.refId].sig
      var args: seq[NimNode] = @[]
      var argIdx = 0
      var sigPos = 0
      let indexPositions = ctx.reprPostulateIndexPositions.getOrDefault(
        head.refId, @[])
      let staticPositions = ctx.reprProcs[head.refId].staticPositions
      for binderPos, qty in qtys:
        if argIdx >= appArgs.len: break
        if binderPos < staticPositions.len and staticPositions[binderPos]:
          inc argIdx
          continue
        if binderPos < indexPositions.len and indexPositions[binderPos]:
          inc argIdx
          continue
        if qty != q0:
          if sigPos < calleeSig.len - 1:
            let formalRt = calleeSig[sigPos]
            let argTm = appArgs[argIdx]
            if formalRt.kind == repFunc and argTm.kind == tR and
                argTm.refId in ctx.reprProcs:
              # Issue #407 slice 3: a bare compiled definition at a
              # function-typed formal. The emitted proc is uncurried; the
              # formal is the flattened closure type. Nim converts a
              # `nimcall` proc to the `{.closure.}` type implicitly only
              # when the shapes agree — anything else would be a hard Nim
              # type error for the whole block, so it is an honest named
              # fallback instead (eta-expansion of def references is future
              # work).
              let aSig = ctx.reprProcs[argTm.refId].sig
              let (doms, cod) = flattenFuncType(formalRt)
              var ok = aSig.len - 1 == doms.len and
                sameReprType(aSig[^1], cod)
              if ok:
                for i in 0 ..< doms.len:
                  if not sameReprType(aSig[i], doms[i]):
                    ok = false
                    break
              if not ok:
                raise newException(CgUnsupported,
                  "passing compiled definition '" &
                  ctx.refs[argTm.refId].name &
                  "' as a function value needs eta-expansion (outside the " &
                  "representation fragment)")
          if sigPos < calleeSig.len - 1 and
              calleeSig[sigPos].kind == repFunc:
            args.add(cgReprFuncValue(ctx, appArgs[argIdx], env,
              calleeSig[sigPos]))
          elif sigPos < calleeSig.len - 1:
            # The argument compiles under the callee formal's
            # descriptor, so a constructor chain selects the formal's
            # array/seq shape; an existing value of the other shape
            # fails closed by name.
            ctx.rejectExistingArraySeqMismatch(appArgs[argIdx], env,
              calleeSig[sigPos], "a compiled definition argument")
            ctx.expectedRepr = calleeSig[sigPos]
            ctx.hasExpectedRepr = true
            args.add(cgReprArg(ctx, appArgs[argIdx], env))
            ctx.hasExpectedRepr = false
          else:
            args.add(cgReprArg(ctx, appArgs[argIdx], env))
          inc sigPos
        inc argIdx
      if argIdx != appArgs.len:
        raise newException(CgUnsupported,
          "compiled repr call to '" & rh.name & "' has mismatched arity")
      # Issue #805: a checked-body call to a definition with a
      # registered body entry selects it -- the values in `args` are
      # canonical by the checked-code invariant (see
      # `reprBodySymbols`), whether this caller is a checked entry or
      # a body entry, and whether the callee was compiled in this
      # block or reused cross-block.
      let bodySymbol = ctx.reprBodySymbols.getOrDefault(head.refId)
      var call = if bodySymbol.isNil:
          newCall(ident(ctx.reprProcs[head.refId].name))
        else:
          newCall(bodySymbol)
      for arg in args: call.add(arg)
      return call
    if rh.kind == cgkDefn and head.refId in ctx.inlineGenericDefs:
      # Specialize leading universe binders with the static type arguments,
      # then beta-reduce the remaining lambda spine in the caller's repr.
      let genericDef = ctx.inlineGenericDefs[head.refId]
      var genericTy = genericDef.tyTm
      # Erase quantities while the helper is still closed. After substituting
      # a caller's generic type variable, the body is open in that variable;
      # `eraseQ0Arguments` evaluates binder domains in an empty environment
      # and cannot safely process that specialized open term.
      var genericBody = ctx.eraseQ0ForCodegen(genericDef.tmTm)
      var specializedArgs = appArgs
      while not genericTy.isNil and genericTy.kind == tPi and
          not genericTy.dom.isNil and
          (genericTy.dom.kind == tType or
           (genericTy.dom.kind == tR and
            genericTy.dom.refId in ctx.refs and
            ctx.refs[genericTy.dom.refId].name == "Univ")):
        if genericBody.isNil or genericBody.kind != tLam or
            specializedArgs.len == 0:
          raise newException(CgUnsupported,
            "generic helper '" & rh.name & "' has an incomplete type application")
        genericBody = subst(genericBody.scope.bdy, 0, specializedArgs[0])
        specializedArgs.delete(0)
        genericTy = genericTy.scope.bdy
      head = genericBody
      appArgs = specializedArgs
  block variableHead:
    # Issue #805: a variable-headed application whose binder carries a
    # registered function representation (a callback parameter, a closure
    # or beta binder, a let, an eliminator case element), possibly
    # projected out of a Sigma binder with `fst`/`snd`. Arguments at
    # function-typed domains compile through `cgReprFuncValue` with the
    # domain representation as the expected closure type, so
    # `g(lam(x: Nat) => suc(x))` works like the compiled-definition and
    # beta-reduction paths. A partially-applied callback eta-expands over
    # the remaining flattened domains, matching the closure ABI.
    var headCode: NimNode
    var binderRt: ReprType
    var found = false
    var proj: seq[int] = @[]
    var base = head
    while not base.isNil and base.kind in {tFst, tSnd}:
      proj.add(if base.kind == tFst: 0 else: 1)
      base = base.sub
    if not base.isNil and base.kind == tV and base.idx >= 0 and
        base.idx < env.len:
      let (binderFound, rt0) = ctx.binderReprType(env[base.idx])
      if binderFound:
        binderRt = rt0
        headCode = env[base.idx]
        found = true
        for i in countdown(proj.high, 0):
          if binderRt.kind != repSigma or
              proj[i] >= binderRt.sigmaFields.len:
            found = false
            break
          binderRt = binderRt.sigmaFields[proj[i]]
          headCode = newTree(nnkBracketExpr, headCode, newLit(proj[i]))
    if found and binderRt.kind == repFunc:
      let (doms, cod) = flattenFuncType(binderRt)
      if appArgs.len > doms.len:
        raise newException(CgUnsupported,
          "callback binder applied to " & $appArgs.len &
          " arguments, its representation takes " & $doms.len)
      var call = newCall(headCode)
      for i in 0 ..< appArgs.len:
        ctx.rejectArraySeqVecMismatch(appArgs[i], env, doms[i])
        if doms[i].kind == repFunc:
          call.add(cgReprFuncValue(ctx, appArgs[i], env, doms[i]))
        else:
          let savedExpectSeqVec = ctx.expectSeqVec
          ctx.expectSeqVec = doms[i].kind == repSeq and doms[i].isVector
          ctx.expectedRepr = doms[i]
          ctx.hasExpectedRepr = true
          let argCode = cgReprArg(ctx, appArgs[i], env)
          ctx.expectSeqVec = savedExpectSeqVec
          ctx.hasExpectedRepr = false
          call.add(argCode)
      if appArgs.len == doms.len:
        return call
      var formal: seq[NimNode] = @[nimReprType(cod)]
      for i in appArgs.len ..< doms.len:
        let psym = nextCodegenSym(ctx, nskParam, "cgCallbackEtaArg")
        ctx.registerBinderReprType(psym, doms[i])
        formal.add(newIdentDefs(psym, nimReprType(doms[i]),
          newEmptyNode()))
        call.add(psym)
      return newProc(params = formal,
        pragmas = newTree(nnkPragma, ident"closure"),
        body = newStmtList(newTree(nnkReturnStmt, call)))
  # Beta-reduce immediately-applied lambdas. For ordinary binders, arguments
  # compile under the original environment; function-valued lambda arguments
  # use the binder's expected representation so they can be passed as Nim
  # closures. Only the final body sees the bound parameters.
  var curEnv = env
  var argIdx = 0
  var preStmts = newStmtList()
  while head.kind == tLam:
    if argIdx >= appArgs.len:
      raise newException(CgUnsupported, "unapplied lambda in repr body")
    if head.qty == q0:
      curEnv = @[newLit(0)] & curEnv
    else:
      if head.dom.isNil:
        raise newException(CgUnsupported, "nil lambda domain")
      # The binder must denote a representation in the fragment. A lambda
      # argument needs the expected function representation to produce the
      # matching closure type; other let-bound symbols infer their Nim type
      # from the argument.
      # (Issue #386: the fallback report keeps the established
      # diagnostic for a non-representable binder domain.)
      var binderRt: ReprType
      # A specialized generic helper can be called inside eliminator
      # callbacks, whose de Bruijn binders live in `env` but are not part of
      # the enclosing definition's cached type-variable telescope. Pad those
      # local term binders so a type variable such as A is resolved at its
      # actual de Bruijn index.
      let helperTypeVars = ctx.reprTypeVarsAtEnv(curEnv)
      try: binderRt = ctx.reprTypeOf(head.dom, typeVars = helperTypeVars)
      except CgUnsupported:
        raise newException(CgUnsupported, "non-atomic binder domain")
      let psym = genSym(nskLet, "cgReprBeta")
      ctx.registerBinderReprType(psym, binderRt)
      let argCode =
        if binderRt.kind == repFunc:
          cgReprFuncValue(ctx, appArgs[argIdx], env, binderRt)
        else:
          cgReprArg(ctx, appArgs[argIdx], env)
      preStmts.add(newLetStmt(psym, argCode))
      curEnv = @[psym] & curEnv
    head = head.scope.bdy
    inc argIdx
  if argIdx > 0 and argIdx < appArgs.len and head.kind != tR:
    # The beta-reduced head is a first-order value, yet arguments remain:
    # over-applied. (A tR head is a defn reference and stays callable.)
    # Unreachable in well-typed bodies; falls back to the Phase 1 backend.
    raise newException(CgUnsupported, "over-applied lambda in repr body")
  if argIdx == appArgs.len:
    # Fully beta-reduced: the body is in the enclosing expected
    # position.
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
  let h = cgRepr(ctx, head, curEnv)
  ctx.hasExpectedRepr = false
  var final: NimNode
  if argIdx < appArgs.len:
    var call = newCall(h)
    for i in argIdx ..< appArgs.len:
      call.add(cgReprArg(ctx, appArgs[i], curEnv))
    final = call
  else:
    # All arguments were consumed by beta-reduced lambdas: the head is the
    # value. (argIdx > 0 here — cgReprApp only runs on tApp chains.)
    final = h
  if preStmts.len == 0:
    return final
  # Left-to-right evaluation order, matching the interpreter's head-then-
  # args application order: each argument is bound before the body runs.
  preStmts.add(final)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(preStmts)
  blk

proc checkElimCases(r: CgRef, elimName: string, arities: openArray[int],
                    nParams = 0) =
  ## Structural sanity for a match-compiled eliminator: the registered
  ## cases must be exactly the expected constructor arities (as a
  ## multiset), with the expected number of family parameters (index
  ## parameters excluded from the arities, as the Phase-1 backend does).
  ## Guards the name-based dispatch below against a same-named eliminator
  ## with a different shape.
  if r.nParams != nParams:
    raise newException(CgUnsupported, "eliminator '" & elimName &
      "' has " & $r.nParams & " parameters, expected " & $nParams)
  if r.cases.len != arities.len:
    raise newException(CgUnsupported, "eliminator '" & elimName &
      "' has " & $r.cases.len & " cases, expected " & $arities.len)
  var remaining = @arities
  for _, cs in r.cases.pairs:
    let i = remaining.find(cs.ctorArity)
    if i < 0:
      raise newException(CgUnsupported, "eliminator '" & elimName &
        "' has unexpected case arity " & $cs.ctorArity)
    remaining.del(i)

proc checkSeqElemArg(ctx: CodegenCtx, appArgs: seq[Term], elimName: string,
                     env: seq[NimNode]): ReprType =
  ## The eliminator's family parameter is a supported scalar, collection,
  ## non-dependent Sigma pair, or nondependent callable representation.
  if appArgs.len == 0:
    raise newException(CgUnsupported, "eliminator '" & elimName &
      "' has no element type")
  try:
    result = ctx.collectionElemRepr(appArgs[0],
      "eliminator '" & elimName & "'", ctx.reprTypeVarsAtEnv(env))
  except CgUnsupported as e:
    raise newException(CgUnsupported, e.msg)

proc motiveCodomain(motive: Term): Term =
  ## Peel the motive's lambdas to its codomain type. A non-lambda motive
  ## falls back to the Phase-1 backend (the codomain kind cannot be
  ## established structurally).
  result = motive
  while not result.isNil and result.kind == tLam:
    result = result.scope.bdy

proc motiveTypeVars(ctx: CodegenCtx, motive: Term,
                    env: seq[NimNode]): seq[NimNode] =
  ## `motiveCodomain` peels lambda nodes but the returned codomain still
  ## indexes through those binders. Preserve their slots when classifying
  ## type variables in a motive such as `lam(xs: List[A]) => List[B]`.
  var binders = 0
  var cur = motive
  while not cur.isNil and cur.kind == tLam:
    inc binders
    cur = cur.scope.bdy
  newSeq[NimNode](binders) & ctx.reprTypeVarsAtEnv(env)

proc checkMotiveKind(ctx: CodegenCtx, r: CgRef, appArgs: seq[Term],
                     motiveIdx: int, env: seq[NimNode]) =
  ## The eliminator's result must denote a representation in the fragment:
  ## establish it structurally from the motive's codomain, mirroring
  ## reprSigOfType's result-type check on definitions.
  let cod = motiveCodomain(appArgs[motiveIdx])
  if cod.isNil:
    raise newException(CgUnsupported, "eliminator '" & r.name &
      "' has no motive codomain")
  discard ctx.reprTypeOf(cod, typeVars = ctx.motiveTypeVars(
    appArgs[motiveIdx], env))

proc termUsesInnerBinder(t: Term, nInner: int, depth: int = 0): bool =
  ## Scope-aware variable check for the #331 destination-passing fold:
  ## true iff `t` mentions a variable bound by one of the `nInner`
  ## innermost binders of `t`'s own scope (de Bruijn index, adjusted for
  ## binders traversed inside `t`, in `0 ..< nInner`).
  if t.isNil: return false
  case t.kind
  of tV:
    let rel = t.idx - depth
    return rel >= 0 and rel < nInner
  of tPi, tSi, tLam:
    return termUsesInnerBinder(t.dom, nInner, depth) or
           termUsesInnerBinder(t.scope.bdy, nInner, depth + 1)
  of tPair:
    return termUsesInnerBinder(t.pFst, nInner, depth) or
           termUsesInnerBinder(t.pSnd, nInner, depth) or
           termUsesInnerBinder(t.pScope.bdy, nInner, depth + 1)
  of tApp:
    return termUsesInnerBinder(t.fn, nInner, depth) or
           termUsesInnerBinder(t.arg, nInner, depth)
  of tFst, tSnd, tAbsurd:
    return termUsesInnerBinder(t.sub, nInner, depth)
  of tLet:
    return termUsesInnerBinder(t.letVal, nInner, depth) or
           termUsesInnerBinder(t.letTy, nInner, depth) or
           termUsesInnerBinder(t.letScope.bdy, nInner, depth + 1)
  of tMeta:
    for s in t.metaSpine:
      if termUsesInnerBinder(s, nInner, depth): return true
    return false
  of tPrim:
    return termUsesInnerBinder(t.primTy, nInner, depth)
  else:
    return false

proc dpsConsHead(ctx: CodegenCtx, body: Term, nInnerHead: int): Term =
  ## Shared cons-rebuild recognition for #331 (`nInnerHead = 2`: the head
  ## mentions neither the accumulator nor the materialized tail) and #602
  ## (`nInnerHead = 3`: under one extra lambda, the head mentions neither
  ## the lambda binder, the accumulator, nor the tail). `body` is the cons
  ## application; the tail must be exactly the innermost binder
  ## (de Bruijn 0 in `body`'s scope). The vector/list distinction follows
  ## the cons's own family (read off the constructor), not the enclosing
  ## eliminator. Returns the head term, or nil when the shape does not
  ## apply (the caller keeps the allocating fold).
  ##
  ## Soundness note: the destination-passing emission is valid for any
  ## `ih` quantity — the destination is freshly allocated and the initial
  ## accumulator is only read, never mutated — so, unlike the in-place
  ## refinements (#331 follow-up), this step is not gated on linearity.
  var fn = body
  var revArgs: seq[Term] = @[]
  while fn.kind == tApp:
    revArgs.add(fn.arg)
    fn = fn.fn
  if fn.kind != tR or fn.refId notin ctx.refs:
    return nil
  let rh = ctx.refs[fn.refId]
  if rh.kind != cgkCtor or rh.name != "cons" or
      rh.famRefId notin ctx.reps:
    return nil
  let m = ctx.reps[rh.famRefId]
  if not (m.isRuntimeVector or m.isRuntimeList):
    return nil
  let consIsVec = m.isRuntimeVector
  var appArgs: seq[Term] = @[]
  for i in countdown(revArgs.high, 0):
    appArgs.add(revArgs[i])
  let (xHead, tail) =
    if consIsVec:
      if appArgs.len != 4: return nil
      (appArgs[2], appArgs[3])
    else:
      if appArgs.len != 3: return nil
      (appArgs[1], appArgs[2])
  if tail.isNil or tail.kind != tV or tail.idx != 0:
    return nil
  if termUsesInnerBinder(xHead, nInnerHead):
    return nil
  xHead

proc dpsRebuildHead(ctx: CodegenCtx, body: Term): Term =
  ## #331: recognize the cons-rebuild shape `cons A [n] xHead ih`, where
  ## the tail is exactly the fold accumulator (`ih`, de Bruijn 0 in the
  ## cons-case scope) and the head mentions neither the accumulator nor
  ## the materialized tail (`tl`/`xs2`, de Bruijn 1). The vector/list
  ## distinction follows the cons's own family (read off the constructor),
  ## not the enclosing eliminator. Returns the head term, or nil when the
  ## shape does not apply (the caller keeps the allocating fold).
  dpsConsHead(ctx, body, 2)

proc dpsPiRebuildHead(ctx: CodegenCtx, body: Term): Term =
  ## #602: recognize the Pi-motive cons-rebuild shape
  ##   `lam(a). ih (cons A [n] xHead a)`
  ## in the cons-case body of a function-valued `listElim`, where the tail
  ## is exactly the lambda's own binder (`a`, de Bruijn 0 inside the
  ## lambda) and the head mentions neither `a`, the accumulator `ih`, nor
  ## the materialized tail `tl`. Returns the head term, or nil when the
  ## shape does not apply (the caller keeps the closure-chain fold, which
  ## is correct but O(n^2) for seq cons).
  ##
  ## Soundness: the fold's accumulator after processing `x_k..x_{n-1}` is
  ## `lam(a). f0([x_{n-1}, .., x_k] & a)` with `f0` the nil-case function,
  ## so the whole fold is `lam(a). f0(prefix & a)` with `prefix` the
  ## reversed element list — exactly what the destination-passing emission
  ## builds. The head check (`nInnerHead = 3`) is what keeps the
  ## destination fill independent of the accumulator, as in #331.
  if body.isNil or body.kind != tLam:
    return nil
  let inner = body.scope.bdy
  var fn = inner
  var revArgs: seq[Term] = @[]
  while fn.kind == tApp:
    revArgs.add(fn.arg)
    fn = fn.fn
  if fn.isNil or fn.kind != tV or fn.idx != 1 or revArgs.len != 1:
    return nil
  dpsConsHead(ctx, revArgs[0], 3)

proc dpsFilterShape(ctx: CodegenCtx, body: Term):
    tuple[cond, head: Term] =
  ## #331: recognize the conditional-cons (filter) shape
  ##   `boolElim motive (cons A [i] xHead ih) ih cond`
  ## in the cons-case body, where the true branch is the cons-rebuild shape
  ## (`dpsRebuildHead`), the false branch is exactly the accumulator
  ## (`ih`, de Bruijn 0), and the condition mentions neither the
  ## accumulator nor the materialized tail (`termUsesInnerBinder(cond, 2)`
  ## is false; it may mention the head `x` and, for Vec, the index `i`).
  ## Returns (cond, head), or (nil, nil) when the shape does not apply
  ## (the caller keeps the allocating fold).
  ##
  ## Soundness note: as with the unconditional rebuild, the destination is
  ## freshly allocated and the initial accumulator is only read, so the
  ## transform is valid for any `ih` quantity — not gated on linearity.
  result = (nil, nil)
  var fn = body
  var revArgs: seq[Term] = @[]
  while fn.kind == tApp:
    revArgs.add(fn.arg)
    fn = fn.fn
  if fn.kind != tR or fn.refId notin ctx.refs:
    return
  let rh = ctx.refs[fn.refId]
  if rh.kind != cgkElim or rh.name != "boolElim":
    return
  var appArgs: seq[Term] = @[]
  for i in countdown(revArgs.high, 0):
    appArgs.add(revArgs[i])
  # `boolElim motive t f b`: true-branch, false-branch, scrutinee.
  if appArgs.len != 4:
    return
  let tBranch = appArgs[1]
  let fBranch = appArgs[2]
  let cond = appArgs[3]
  if fBranch.isNil or fBranch.kind != tV or fBranch.idx != 0:
    return
  let head = dpsRebuildHead(ctx, tBranch)
  if head.isNil:
    return
  if termUsesInnerBinder(cond, 2):
    return
  result = (cond, head)

proc seqParamNeedsOwnership(param: NimNode,
                            roots: seq[NimNode]): bool
  ## Forward: defined with the boundary ownership analysis below;
  ## the eliminator element-binding decision reuses it.

proc cgElemBorrow(elemRt: ReprType, xSym, bodyCode: NimNode): bool =
  ## Whether a fold/option element binder may borrow its element
  ## (#581 Gate 4 nested Vec): the element carrier contains a seq
  ## (binding it by value deep-copies the inner buffer per step)
  ## and the generated step body only reads through the binder --
  ## the same conservative ownership analysis that decides `sink`
  ## formals. An escaping, stored, captured, or callee-passed
  ## element keeps the owning copy.
  reprContainsVecShape(elemRt) and
    not seqParamNeedsOwnership(xSym, @[bodyCode])

proc cgElemBindStmt(xSym, xsSym, kNode: NimNode,
                    borrow: bool): NimNode =
  ## Bind the fold element at `kNode`: a `{.cursor.}` let over the
  ## element lvalue when borrowing, else the owning copy.
  if borrow:
    newTree(nnkLetSection, newTree(nnkIdentDefs,
      newTree(nnkPragmaExpr, xSym,
        newTree(nnkPragma, ident"cursor")),
      newEmptyNode(),
      newTree(nnkBracketExpr, xsSym, kNode)))
  else:
    newLetStmt(xSym, newCall(bindSym"eponymSeqAt", xsSym, kNode))

proc cgBorrowLetStmt(sym, code: NimNode): NimNode =
  ## Bind an eliminator scrutinee without copying its seq buffer
  ## (#581 Gate 4): when the scrutinee is an lvalue (a parameter or
  ## an earlier binding), a `{.cursor.}` let borrows it -- the fold
  ## only reads through the binding, and the owner's lifetime covers
  ## the fold. A temporary scrutinee (a call, a slice, a literal)
  ## keeps an owning let so the buffer lives for the fold.
  if code.kind in {nnkIdent, nnkSym}:
    newTree(nnkLetSection, newTree(nnkIdentDefs,
      newTree(nnkPragmaExpr, sym,
        newTree(nnkPragma, ident"cursor")),
      newEmptyNode(), code))
  else:
    newLetStmt(sym, code)

proc cgDpsFoldBlock(xsCode, nilCode, headCode, resultElemType: NimNode,
                    kSym, xSym, iSym: NimNode): NimNode =
  ## #331 destination-passing fold over `xsCode` (a `seq[int]` expression):
  ## allocate one destination of `xs.len + acc0.len`, copy the initial
  ## accumulator into its tail, then fill positions `k` — right-to-left in
  ## time, left-to-right in space — with `headCode`. `headCode` may mention
  ## `xSym` (bound per iteration to `xs[k]`) and, for Vec, `iSym` (bound to
  ## `len-1-k`); `iSym` is nil for List. One allocation and O(n) element
  ## writes replace the per-step `@[x] & acc` allocation of the plain fold.
  let xsSym = genSym(nskLet, "cgDpsXs")
  let acc0Sym = genSym(nskLet, "cgDpsAcc0")
  let mSym = genSym(nskLet, "cgDpsM")
  let dstSym = genSym(nskVar, "cgDpsDst")
  let jSym = genSym(nskForVar, "cgDpsJ")
  var stmts = newStmtList()
  stmts.add(cgBorrowLetStmt(xsSym, xsCode))
  stmts.add(cgBorrowLetStmt(acc0Sym, nilCode))
  stmts.add(newLetStmt(mSym, newCall(bindSym"eponymSeqLen", xsSym)))
  stmts.add(newVarStmt(dstSym,
      newTree(nnkCall,
      newTree(nnkBracketExpr, ident"newSeq", resultElemType),
      newTree(nnkInfix, ident"+", mSym,
        newCall(bindSym"len", acc0Sym)))))
  var copyBody = newStmtList()
  copyBody.add(newTree(nnkAsgn,
    newTree(nnkBracketExpr, dstSym,
      newTree(nnkInfix, ident"+", mSym, jSym)),
    newTree(nnkBracketExpr, acc0Sym, jSym)))
  stmts.add(newTree(nnkForStmt, jSym,
    newTree(nnkInfix, ident"..<",
      newLit(0), newCall(bindSym"len", acc0Sym)),
    copyBody))
  var loopBody = newStmtList()
  if not iSym.isNil:
    loopBody.add(newLetStmt(iSym,
      newTree(nnkInfix, ident"-",
        newTree(nnkInfix, ident"-", mSym, kSym),
        newLit(1))))
  loopBody.add(newLetStmt(xSym,
    newCall(bindSym"eponymSeqAt", xsSym, kSym)))
  loopBody.add(newTree(nnkAsgn,
    newTree(nnkBracketExpr, dstSym, kSym), headCode))
  stmts.add(newTree(nnkForStmt, kSym,
    newCall(ident"countdown",
      newTree(nnkInfix, ident"-", mSym, newLit(1)),
      newLit(0)),
    loopBody))
  stmts.add(dstSym)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgDpsFilterBlock(xsCode, nilCode, condCode, headCode, elemType: NimNode,
                      kSym, xSym, iSym: NimNode): NimNode =
  ## #331 destination-passing fold for the conditional-cons (filter) shape:
  ## the result length is not known statically, so the destination is
  ## allocated with capacity `xs.len + acc0.len` and a write pointer `w`
  ## tracks the kept prefix. Per iteration the condition is tested; on
  ## true the head is written at `w` and `w` advances, on false the write
  ## is skipped. Afterwards the initial accumulator is copied at offset
  ## `w` and the destination is truncated to `w + acc0.len`. One
  ## allocation and O(n) element writes replace the per-step `@[x] & acc`
  ## allocation of the plain fold.
  ##
  ## Iteration runs left-to-right (`0 ..< m`), unlike the unconditional
  ## `cgDpsFoldBlock`'s right-to-left order: the write pointer needs the
  ## kept elements in source order. The order difference is unobservable —
  ## the representation fragment is pure and total (primitive arithmetic,
  ## structural eliminator folds over finite data, constructors), so
  ## neither divergence nor effects can distinguish the orders, and the
  ## interpreter/Phase-1 twins agree on values either way.
  let xsSym = genSym(nskLet, "cgDpsFXs")
  let acc0Sym = genSym(nskLet, "cgDpsFAcc0")
  let mSym = genSym(nskLet, "cgDpsFM")
  let dstSym = genSym(nskVar, "cgDpsFDst")
  let wSym = genSym(nskVar, "cgDpsFW")
  let jSym = genSym(nskForVar, "cgDpsFJ")
  var stmts = newStmtList()
  stmts.add(cgBorrowLetStmt(xsSym, xsCode))
  stmts.add(cgBorrowLetStmt(acc0Sym, nilCode))
  stmts.add(newLetStmt(mSym, newCall(bindSym"eponymSeqLen", xsSym)))
  stmts.add(newVarStmt(dstSym,
      newTree(nnkCall,
      newTree(nnkBracketExpr, ident"newSeq", elemType),
      newTree(nnkInfix, ident"+", mSym,
        newCall(bindSym"len", acc0Sym)))))
  stmts.add(newVarStmt(wSym, newLit(0)))
  var loopBody = newStmtList()
  if not iSym.isNil:
    loopBody.add(newLetStmt(iSym,
      newTree(nnkInfix, ident"-",
        newTree(nnkInfix, ident"-", mSym, kSym),
        newLit(1))))
  loopBody.add(newLetStmt(xSym,
    newCall(bindSym"eponymSeqAt", xsSym, kSym)))
  var thenBody = newStmtList()
  thenBody.add(newTree(nnkAsgn,
    newTree(nnkBracketExpr, dstSym, wSym), headCode))
  thenBody.add(newCall(ident"inc", wSym))
  loopBody.add(newTree(nnkIfStmt,
    newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=", condCode, newLit(0)), thenBody)))
  stmts.add(newTree(nnkForStmt, kSym,
    newTree(nnkInfix, ident"..<",
      newLit(0), mSym),
    loopBody))
  var copyBody = newStmtList()
  copyBody.add(newTree(nnkAsgn,
    newTree(nnkBracketExpr, dstSym,
      newTree(nnkInfix, ident"+", wSym, jSym)),
    newTree(nnkBracketExpr, acc0Sym, jSym)))
  stmts.add(newTree(nnkForStmt, jSym,
    newTree(nnkInfix, ident"..<",
      newLit(0), newCall(bindSym"len", acc0Sym)),
    copyBody))
  stmts.add(newCall(
    newTree(nnkDotExpr, dstSym, ident"setLen"),
    newTree(nnkInfix, ident"+", wSym,
      newCall(bindSym"len", acc0Sym))))
  stmts.add(dstSym)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgDpsPiFoldBlock(xsCode, nilCode, headCode, elemType: NimNode,
                      kSym, xSym: NimNode, resultRt: ReprType): NimNode =
  ## #602: destination-passing fold for the Pi-motive rebuild shape
  ## `lam(a). ih (cons A xHead a)`: allocate one destination of `xs.len`,
  ## fill it right-to-left in time so `dst[m-1-k] = x_k` (the reversed
  ## prefix), then return the single closure `lam(a). f0(dst & a)` where
  ## `f0` is the nil-case function. One allocation and O(n) element writes
  ## replace the closure chain's O(n^2) seq concats. The result closure is
  ## created once, outside the loop, so no loop-closure capture issue
  ## arises. `headCode` may mention `xSym` only (bound per iteration to
  ## `xs[k]`); `nilCode` is the nil-case closure value, bound once. The
  ## result type's domains may be curried (`Pi a. Pi b. R` is one closure
  ## taking both), so the closure applies `f0` to `dst & a` and the
  ## remaining arguments.
  let flattened = flattenFuncType(resultRt)
  if flattened.doms.len < 1:
    raise newException(CgUnsupported,
      "Pi-motive DPS fold needs a function-valued result")
  let xsSym = genSym(nskLet, "cgDpsPiXs")
  let f0Sym = genSym(nskLet, "cgDpsPiF0")
  let mSym = genSym(nskLet, "cgDpsPiM")
  let dstSym = genSym(nskVar, "cgDpsPiDst")
  var stmts = newStmtList()
  stmts.add(cgBorrowLetStmt(xsSym, xsCode))
  stmts.add(newLetStmt(f0Sym, nilCode))
  stmts.add(newLetStmt(mSym, newCall(bindSym"eponymSeqLen", xsSym)))
  stmts.add(newVarStmt(dstSym,
    newTree(nnkCall,
      newTree(nnkBracketExpr, ident"newSeq", elemType), mSym)))
  var loopBody = newStmtList()
  loopBody.add(newLetStmt(xSym,
    newCall(bindSym"eponymSeqAt", xsSym, kSym)))
  loopBody.add(newTree(nnkAsgn,
    newTree(nnkBracketExpr, dstSym,
      newTree(nnkInfix, ident"-",
        newTree(nnkInfix, ident"-", mSym, kSym), newLit(1))),
    headCode))
  stmts.add(newTree(nnkForStmt, kSym,
    newCall(ident"countdown",
      newTree(nnkInfix, ident"-", mSym, newLit(1)), newLit(0)),
    loopBody))
  var formal: seq[NimNode] = @[nimReprType(flattened.cod)]
  var argSyms: seq[NimNode] = @[]
  for d in flattened.doms:
    let aSym = genSym(nskParam, "cgDpsPiArg")
    argSyms.add(aSym)
    formal.add(newIdentDefs(aSym, nimReprType(d), newEmptyNode()))
  var applyNode = newNimNode(nnkCall)
  applyNode.add(f0Sym)
  applyNode.add(newTree(nnkInfix, ident"&", dstSym, argSyms[0]))
  for i in 1 ..< argSyms.len:
    applyNode.add(argSyms[i])
  let closureNode = newProc(params = formal,
    pragmas = newTree(nnkPragma, ident"closure"),
    body = newStmtList(newTree(nnkReturnStmt, applyNode)))
  let resSym = genSym(nskLet, "cgDpsPiRes")
  stmts.add(newLetStmt(resSym, closureNode))
  stmts.add(resSym)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk


proc cgSeqTailCode(xsSym, kSym: NimNode, tailView: bool): NimNode =
  ## Tail binder value at fold step `k`: a zero-copy suffix window when
  ## every tail use is an eliminator scrutinee, else the materialized
  ## suffix copy the `seq` carrier requires (#581 Gate 4).
  let fromIdx = newTree(nnkInfix, ident"+", kSym, newLit(1))
  if tailView:
    newCall(bindSym"eponymSeqViewTail", xsSym, fromIdx)
  else:
    newCall(bindSym"eponymSeqMaterializeTail", xsSym, fromIdx)

proc cgHeadOnlyElimBlock(xsCode, nilCode, bodyCode, xSym,
                         iSym: NimNode, borrowElem = false): NimNode =
  ## Head-only eliminator shortcut (#581 Gate 4): the cons body uses
  ## neither the accumulator nor the tail and is pure, so the fold
  ## result is the outermost step alone -- O(1) instead of a full loop
  ## whose inner steps are unobservable. `iSym` (tail length) is nil
  ## for List.
  let xsSym = genSym(nskLet, "cgHeadXs")
  var stmts = newStmtList()
  stmts.add(cgBorrowLetStmt(xsSym, xsCode))
  var elseBody = newStmtList()
  if not iSym.isNil:
    elseBody.add(newLetStmt(iSym,
      newTree(nnkInfix, ident"-",
        newCall(bindSym"eponymSeqLen", xsSym), newLit(1))))
  elseBody.add(cgElemBindStmt(xSym, xsSym, newLit(0), borrowElem))
  elseBody.add(bodyCode)
  stmts.add(newTree(nnkIfStmt,
    newTree(nnkElifBranch,
      newTree(nnkInfix, ident"==",
        newCall(bindSym"eponymSeqLen", xsSym), newLit(0)),
      newStmtList(nilCode)),
    newTree(nnkElse, elseBody)))
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgReprListElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                    env: seq[NimNode]): NimNode =
  ## `listElim A motive nilC consC xs` over the `seq[int]` representation,
  ## compiled to a right-to-left fold:
  ##   var acc = nilC
  ##   for k in countdown(xs.len-1, 0):
  ##     acc = consC(xs[k], xs[k+1..^1], acc)
  ##   acc
  ## Right-to-left: `listElim` is a right fold
  ## (`consC x0 tl0 (consC x1 tl1 ...)`), so a left-to-right loop would
  ## build the list backwards; this also matches the interpreter's
  ## inside-out evaluation order (deepest consC application first).
  ## The cons case must be a syntactic triple lambda
  ## `lam (x). lam (tl). lam (ih). body` with a supported element
  ## representation; the body is compiled with `x`, `tl`, `ih` bound to the head,
  ## the materialized tail, and the accumulator. The motive (appArgs[1])
  ## is a type family: skipped, as for `natElim`. The tail slice is O(n)
  ## per step; the #19-framed benchmark against Phase 1 says whether the
  ## unused-binder optimization is needed.
  ##
  ## #331 destination-passing: when the cons-case body is the cons-rebuild
  ## shape `cons A xHead ih` with the accumulator as the tail and the head
  ## not mentioning `ih`/`tl` (see `dpsRebuildHead`), the fold compiles to
  ## a single preallocated destination — one `newSeq`, O(n) writes —
  ## instead of per-step `@[x] & acc` allocation. The conditional-cons
  ## (filter) shape `boolElim motive (cons A xHead ih) ih cond` (see
  ## `dpsFilterShape`) compiles to the same destination with a write
  ## pointer: the condition is tested per iteration and only kept heads
  ## are written. The destination is fresh and the initial accumulator is
  ## only read, so both transforms are sound for any `ih` quantity (not
  ## gated on linearity).
  checkElimCases(r, "listElim", [0, 2], nParams = 1)
  let elemRt = ctx.checkSeqElemArg(appArgs, "listElim", env)
  let elemType = nimReprType(elemRt)
  ctx.checkMotiveKind(r, appArgs, 1, env)
  let resultRt = ctx.reprTypeOf(motiveCodomain(appArgs[1]),
    typeVars = ctx.motiveTypeVars(appArgs[1], env))
  let consLam = appArgs[3]
  if consLam.kind != tLam or consLam.scope.bdy.kind != tLam or
      consLam.scope.bdy.scope.bdy.kind != tLam:
    raise newException(CgUnsupported,
      "listElim cons case is not a syntactic triple lambda")
  let tlLam = consLam.scope.bdy
  let ihLam = tlLam.scope.bdy
  if consLam.dom.isNil or not sameReprType(
      ctx.reprTypeOf(consLam.dom,
        typeVars = ctx.reprTypeVarsAtEnv(env)), elemRt):
    raise newException(CgUnsupported,
      "listElim element domain outside the scalar representation fragment")
  let branchRt = ctx.elimBranchRepr(resultRt, "listElim",
    ctx.hasExpectedRepr and ctx.expectedRepr.kind == repArray and
      resultRt.kind == repSeq and not resultRt.index.isNil and
      resultRt.index.kind == tNatLit and
      resultRt.index.natLitVal == ctx.expectedRepr.arrayLen)
  let nilCode =
    if branchRt.kind == repFunc:
      cgReprClosure(ctx, appArgs[2], env, branchRt)
    else:
      cgReprElimBranch(ctx, appArgs[2], env, branchRt, "listElim")
  let xsCode = cgReprElimScrutinee(ctx, appArgs[4], env)
  let xsSym = genSym(nskLet, "cgListXs")
  let accSym = genSym(nskVar, "cgListAcc")
  ctx.registerBinderReprType(accSym, branchRt)
  let kSym = genSym(nskForVar, "cgListK")
  let xSym = genSym(nskLet, "cgListX")
  ctx.registerBinderReprType(xSym, elemRt)
  let tlSym = genSym(nskLet, "cgListTl")
  # Tail binder: skip the suffix copy when unused, bind a zero-copy
  # window when every use is an eliminator scrutinee (#581 Gate 4).
  # Function-valued folds keep the seq carrier: the step closure
  # captures the tail and can outlive the borrowed buffer.
  let tailUsed = termUsesBinder(ihLam.scope.bdy, 1)
  let tailView = tailUsed and branchRt.kind != repFunc and
    tailOnlyElimScrutinee(ctx, ihLam.scope.bdy, 1)
  let headOnly = branchRt.kind != repFunc and
    not termUsesBinder(ihLam.scope.bdy, 0) and not tailUsed and
    elimBodyPure(ctx, ihLam.scope.bdy) and elimBodyPure(ctx, appArgs[2])
  let dpsHead = dpsRebuildHead(ctx, ihLam.scope.bdy)
  if not dpsHead.isNil and branchRt.kind == repSeq:
    # #331 destination-passing fold: de Bruijn V0 = ih, V1 = tl are absent
    # by the shape check (the empty nodes are never referenced), V2 = x.
    # The destination is a seq, so this path requires the branch
    # descriptor itself to be seq-based; the head element compiles
    # under the descriptor's element type.
    let headCode = cgReprElimBranch(ctx, dpsHead,
      @[newEmptyNode(), newEmptyNode(), xSym] & env, branchRt.elem[],
      "listElim")
    cgDpsFoldBlock(xsCode, nilCode, headCode,
      nimReprType(branchRt.elem[]), kSym, xSym, nil)
  else:
    let (filtCond, filtHead) = dpsFilterShape(ctx, ihLam.scope.bdy)
    if not filtHead.isNil and branchRt.kind == repSeq:
      # #331 destination-passing filter: cond and head may mention only x
      # (V2); V0 = ih, V1 = tl are absent by the shape check.
      let condCode = cgReprElimScrutinee(ctx, filtCond,
        @[newEmptyNode(), newEmptyNode(), xSym] & env)
      let headCode = cgReprElimBranch(ctx, filtHead,
        @[newEmptyNode(), newEmptyNode(), xSym] & env, branchRt.elem[],
        "listElim")
      cgDpsFilterBlock(xsCode, nilCode, condCode, headCode,
        nimReprType(branchRt.elem[]), kSym, xSym, nil)
    else:
      # de Bruijn: V0 = ih (innermost), V1 = tl, V2 = x; env
      # innermost-first.
      if branchRt.kind == repFunc:
        let piHead = dpsPiRebuildHead(ctx, ihLam.scope.bdy)
        if not piHead.isNil:
          # Pi-motive destination-passing fold: the head mentions only x
          # (de Bruijn 3 in the lambda scope), so the loop env pads three
          # binders before xSym.
          let headCode = cgReprElimScrutinee(ctx, piHead,
            @[newEmptyNode(), newEmptyNode(), newEmptyNode(), xSym] & env)
          return cgDpsPiFoldBlock(xsCode, nilCode, headCode, elemType,
            kSym, xSym, branchRt)
      if headOnly:
        let bodyCode = cgReprElimBranch(ctx, ihLam.scope.bdy,
          @[newEmptyNode(), newEmptyNode(), xSym] & env, branchRt,
          "listElim")
        return cgHeadOnlyElimBlock(xsCode, nilCode, bodyCode, xSym, nil,
          cgElemBorrow(elemRt, xSym, bodyCode))
      # Non-function folds compile the step body first so the
      # element binding can borrow a seq-carrying element the body
      # only reads (#581 Gate 4 nested Vec).
      var bodyCode: NimNode = nil
      var borrowElem = false
      if branchRt.kind != repFunc:
        bodyCode = cgReprElimBranch(ctx, ihLam.scope.bdy,
          @[accSym, tlSym, xSym] & env, branchRt, "listElim")
        borrowElem = cgElemBorrow(elemRt, xSym, bodyCode)
      var stmts = newStmtList()
      stmts.add(cgBorrowLetStmt(xsSym, xsCode))
      var loopBody = newStmtList()
      loopBody.add(cgElemBindStmt(xSym, xsSym, kSym, borrowElem))
      if tailUsed:
        loopBody.add(newLetStmt(tlSym,
          cgSeqTailCode(xsSym, kSym, tailView)))
      if branchRt.kind == repFunc:
        # Function-valued fold: each step wraps the previous accumulator
        # in a closure. A closure literal created in the loop body is
        # wrong here: Nim lifts captured loop-body lets into one env cell
        # shared across iterations, so every step ends up calling the
        # final accumulator (itself) and recurses forever. Build each
        # step through a helper proc instead: every call has a fresh
        # frame, so each returned closure captures its own (prev, x, tl).
        # Verified with a standalone Nim repro of both shapes: the
        # literal-in-loop shape recurses, the helper-per-step shape
        # terminates with the right result.
        let stepSym = genSym(nskProc, "cgListStep")
        let stepPrevSym = genSym(nskParam, "cgListStepPrev")
        ctx.registerBinderReprType(stepPrevSym, branchRt)
        let stepXSym = genSym(nskParam, "cgListStepX")
        ctx.registerBinderReprType(stepXSym, elemRt)
        let stepTlSym = genSym(nskParam, "cgListStepTl")
        let stepClosure = cgReprClosure(ctx, ihLam.scope.bdy,
          @[stepPrevSym, stepTlSym, stepXSym] & env, branchRt)
        var formal = newNimNode(nnkFormalParams)
        formal.add(nimReprType(branchRt))
        formal.add(newIdentDefs(stepPrevSym, nimReprType(branchRt),
          newEmptyNode()))
        formal.add(newIdentDefs(stepXSym, elemType, newEmptyNode()))
        formal.add(newIdentDefs(stepTlSym,
          newTree(nnkBracketExpr, ident"seq", elemType), newEmptyNode()))
        var stepProc = newNimNode(nnkProcDef)
        stepProc.add(stepSym)
        stepProc.add(newEmptyNode())
        stepProc.add(newEmptyNode())
        stepProc.add(formal)
        stepProc.add(newTree(nnkPragma, ident"closure"))
        stepProc.add(newEmptyNode())
        stepProc.add(newStmtList(newTree(nnkReturnStmt, stepClosure)))
        stmts.add(stepProc)
        stmts.add(newVarStmt(accSym, nilCode))
        var tailArg = tlSym
        if not tailUsed:
          let emptyTailSym = genSym(nskLet, "cgUnusedListTail")
          stmts.add(newLetStmt(emptyTailSym,
            newCall(newTree(nnkBracketExpr, bindSym"newSeq", elemType))))
          tailArg = emptyTailSym
        loopBody.add(newTree(nnkAsgn, accSym,
          newCall(stepSym, accSym, xSym, tailArg)))
      else:
        stmts.add(newVarStmt(accSym, nilCode))
        loopBody.add(newTree(nnkAsgn, accSym, bodyCode))
      stmts.add(newTree(nnkForStmt, kSym,
        newCall(ident"countdown",
          newTree(nnkInfix, ident"-", newCall(bindSym"eponymSeqLen", xsSym), newLit(1)),
          newLit(0)),
        loopBody))
      stmts.add(accSym)
      var blk = newNimNode(nnkBlockStmt)
      blk.add(newEmptyNode())
      blk.add(stmts)
      blk

proc cgReprVecElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                   env: seq[NimNode]): NimNode =
  ## `vecElim A motive nilC consC n xs` over the `seq[int]`
  ## representation, compiled to a right-to-left fold:
  ##   var acc = nilC
  ##   for k in countdown(xs.len-1, 0):
  ##     acc = consC(xs.len-1-k, xs[k], xs[k+1..^1], acc)
  ##   acc
  ## The cons case must be a syntactic quadruple lambda
  ## `lam (i). lam (x). lam (xs2). lam (ih). body` with int-representable
  ## index and element domains; the `i` binder (tail length) is computed
  ## as `xs.len-1-k`, not passed. Right-to-left matches the interpreter's
  ## inside-out evaluation order (deepest consC application first). The
  ## motive (appArgs[1]) is skipped, as for `natElim`; the length index
  ## (appArgs[4]) is not evaluated (an index: type-level, author's
  ## problem if divergent, as with motives).
  ##
  ## #331 destination-passing: when the cons-case body is the cons-rebuild
  ## shape `cons A idx xHead ih` with the accumulator as the tail and the
  ## head not mentioning `ih`/`xs2` (see `dpsRebuildHead`), the fold
  ## compiles to a single preallocated destination — one `newSeq`, O(n)
  ## writes — instead of per-step `@[x] & acc` allocation. The
  ## conditional-cons (filter) shape
  ## `boolElim motive (cons A idx xHead ih) ih cond` (see `dpsFilterShape`)
  ## compiles to the same destination with a write pointer: the condition
  ## is tested per iteration and only kept heads are written. The
  ## destination is fresh and the initial accumulator is only read, so both
  ## transforms are sound for any `ih` quantity (not gated on linearity).
  checkElimCases(r, "vecElim", [0, 3], nParams = 1)
  let elemRt = ctx.checkSeqElemArg(appArgs, "vecElim", env)
  let elemType = nimReprType(elemRt)
  var callbackSpec: InternalIndexedVecCallbackSpec
  let hasIndexedVecCallback = indexedVecCallbackSpec(ctx,
    motiveCodomain(appArgs[1]), callbackSpec)
  if not hasIndexedVecCallback:
    ctx.checkMotiveKind(r, appArgs, 1, env)
  let resultRt = if hasIndexedVecCallback:
    callbackSpec.reprType
  else:
    ctx.reprTypeOf(motiveCodomain(appArgs[1]),
      typeVars = ctx.motiveTypeVars(appArgs[1], env))
  let consLam = appArgs[3]
  if consLam.kind != tLam or consLam.scope.bdy.kind != tLam or
      consLam.scope.bdy.scope.bdy.kind != tLam or
      consLam.scope.bdy.scope.bdy.scope.bdy.kind != tLam:
    raise newException(CgUnsupported,
      "vecElim cons case is not a syntactic quadruple lambda")
  let xLam = consLam.scope.bdy
  let xsLam = xLam.scope.bdy
  let ihLam = xsLam.scope.bdy
  for (lam, what) in [(consLam, "index"), (xLam, "element")]:
    if lam.dom.isNil or
        (what == "element" and not sameReprType(
          ctx.reprTypeOf(lam.dom,
            typeVars = @[NimNode(nil)] & ctx.reprTypeVarsAtEnv(env)), elemRt)) or
        (what == "index" and (lam.dom.kind != tR or
          ctx.reprKindOf(lam.dom.refId) != repInt)):
      raise newException(CgUnsupported,
        "vecElim " & what & " domain outside the scalar representation fragment")
  let branchRt = ctx.elimBranchRepr(resultRt, "vecElim",
    ctx.hasExpectedRepr and ctx.expectedRepr.kind == repArray and
      resultRt.kind == repSeq and not resultRt.index.isNil and
      resultRt.index.kind == tNatLit and
      resultRt.index.natLitVal == ctx.expectedRepr.arrayLen)
  let nilCode = if hasIndexedVecCallback:
    cgReprInternalIndexedVecCallback(ctx, appArgs[2], env, callbackSpec,
      newLit(0))
  else:
    cgReprElimBranch(ctx, appArgs[2], env, branchRt, "vecElim")
  let xsCode = cgReprElimScrutinee(ctx, appArgs[5], env)
  let xsSym = genSym(nskLet, "cgVecXs")
  let accSym = genSym(nskVar, "cgVecAcc")
  ctx.registerBinderReprType(accSym, branchRt)
  let kSym = genSym(nskForVar, "cgVecK")
  let iSym = genSym(nskLet, "cgVecI")
  let xSym = genSym(nskLet, "cgVecX")
  ctx.registerBinderReprType(xSym, elemRt)
  let tlSym = genSym(nskLet, "cgVecTl")
  # V1 is the tail binder in the four-lambda cons case. Slicing a Nim seq
  # copies it, so materializing every suffix turns an otherwise linear fold
  # into quadratic work when the body does not inspect that binder; a
  # tail inspected only as an eliminator scrutinee binds a zero-copy
  # window instead (#581 Gate 4). Indexed-callback folds keep the seq
  # carrier: the step closure captures the tail and can outlive the
  # borrowed buffer.
  let tailUsed = termUsesBinder(ihLam.scope.bdy, 1)
  let tailView = tailUsed and not hasIndexedVecCallback and
    tailOnlyElimScrutinee(ctx, ihLam.scope.bdy, 1)
  let headOnly = not hasIndexedVecCallback and branchRt.kind != repFunc and
    not termUsesBinder(ihLam.scope.bdy, 0) and not tailUsed and
    elimBodyPure(ctx, ihLam.scope.bdy) and elimBodyPure(ctx, appArgs[2])
  let dpsHead = dpsRebuildHead(ctx, ihLam.scope.bdy)
  if not dpsHead.isNil and branchRt.kind == repSeq:
    # #331 destination-passing fold: de Bruijn V0 = ih, V1 = xs2 are
    # absent by the shape check (the empty nodes are never referenced),
    # V2 = x, V3 = i. The destination is a seq, so this path requires
    # the branch descriptor itself to be seq-based; the head element
    # compiles under the descriptor's element type.
    let headCode = cgReprElimBranch(ctx, dpsHead,
      @[newEmptyNode(), newEmptyNode(), xSym, iSym] & env, branchRt.elem[],
      "vecElim")
    cgDpsFoldBlock(xsCode, nilCode, headCode,
      nimReprType(branchRt.elem[]), kSym, xSym, iSym)
  else:
    let (filtCond, filtHead) = dpsFilterShape(ctx, ihLam.scope.bdy)
    if not filtHead.isNil and branchRt.kind == repSeq:
      # #331 destination-passing filter: cond and head may mention only x
      # (V2) and i (V3); V0 = ih, V1 = xs2 are absent by the shape check.
      let condCode = cgReprElimScrutinee(ctx, filtCond,
        @[newEmptyNode(), newEmptyNode(), xSym, iSym] & env)
      let headCode = cgReprElimBranch(ctx, filtHead,
        @[newEmptyNode(), newEmptyNode(), xSym, iSym] & env, branchRt.elem[],
        "vecElim")
      cgDpsFilterBlock(xsCode, nilCode, condCode, headCode,
        nimReprType(branchRt.elem[]), kSym, xSym, iSym)
    else:
      # de Bruijn: V0 = ih, V1 = xs2, V2 = x, V3 = i; env innermost-first.
      if headOnly:
        let bodyCode = cgReprElimBranch(ctx, ihLam.scope.bdy,
          @[newEmptyNode(), newEmptyNode(), xSym, iSym] & env, branchRt,
          "vecElim")
        return cgHeadOnlyElimBlock(xsCode, nilCode, bodyCode, xSym, iSym,
          cgElemBorrow(elemRt, xSym, bodyCode))
      # Non-callback folds compile the step body first so the
      # element binding can borrow a seq-carrying element the body
      # only reads (#581 Gate 4 nested Vec).
      var bodyCode: NimNode = nil
      var borrowElem = false
      if not hasIndexedVecCallback:
        bodyCode = cgReprElimBranch(ctx, ihLam.scope.bdy,
          @[accSym, tlSym, xSym, iSym] & env, branchRt, "vecElim")
        borrowElem = cgElemBorrow(elemRt, xSym, bodyCode)
      var stmts = newStmtList()
      stmts.add(cgBorrowLetStmt(xsSym, xsCode))
      var loopBody = newStmtList()
      loopBody.add(newLetStmt(iSym,
        newTree(nnkInfix, ident"-",
          newTree(nnkInfix, ident"-", newCall(bindSym"eponymSeqLen", xsSym), kSym),
          newLit(1))))
      loopBody.add(cgElemBindStmt(xSym, xsSym, kSym, borrowElem))
      if tailUsed:
        loopBody.add(newLetStmt(tlSym,
          cgSeqTailCode(xsSym, kSym, tailView)))
      if hasIndexedVecCallback:
        # The fold accumulator is a checked callback. Each step gets a fresh
        # helper frame so its returned closure captures that step's index,
        # element, tail, and previous callback rather than Nim's reused loop
        # cells. The branch result index is suc(i), where `iSym` is the
        # runtime length of the tail being folded.
        let stepSym = genSym(nskProc, "cgVecCallbackStep")
        let stepPrevSym = genSym(nskParam, "cgVecCallbackPrev")
        ctx.registerBinderReprType(stepPrevSym, branchRt)
        let stepISym = genSym(nskParam, "cgVecCallbackTailIndex")
        let stepXSym = genSym(nskParam, "cgVecCallbackX")
        ctx.registerBinderReprType(stepXSym, elemRt)
        let stepTlSym = genSym(nskParam, "cgVecCallbackTl")
        let stepClosure = cgReprInternalIndexedVecCallback(ctx,
          ihLam.scope.bdy,
          @[stepPrevSym, stepTlSym, stepXSym, stepISym] & env,
          callbackSpec,
          newTree(nnkInfix, ident"+", stepISym, newLit(1)))
        var stepFormal = newNimNode(nnkFormalParams)
        stepFormal.add(nimReprType(branchRt))
        stepFormal.add(newIdentDefs(stepPrevSym, nimReprType(branchRt),
          newEmptyNode()))
        stepFormal.add(newIdentDefs(stepISym, ident"int", newEmptyNode()))
        stepFormal.add(newIdentDefs(stepXSym, elemType, newEmptyNode()))
        stepFormal.add(newIdentDefs(stepTlSym,
          newTree(nnkBracketExpr, ident"seq", elemType), newEmptyNode()))
        var stepProc = newNimNode(nnkProcDef)
        stepProc.add(stepSym)
        stepProc.add(newEmptyNode())
        stepProc.add(newEmptyNode())
        stepProc.add(stepFormal)
        stepProc.add(newTree(nnkPragma, ident"closure"))
        stepProc.add(newEmptyNode())
        stepProc.add(newStmtList(newTree(nnkReturnStmt, stepClosure)))
        stmts.add(stepProc)
        stmts.add(newTree(nnkVarSection,
          newIdentDefs(accSym, nimReprType(branchRt), nilCode)))
        var tailArg = tlSym
        if not tailUsed:
          let emptyTailSym = genSym(nskLet, "cgUnusedVecTail")
          stmts.add(newLetStmt(emptyTailSym,
            newCall(newTree(nnkBracketExpr, bindSym"newSeq", elemType))))
          tailArg = emptyTailSym
        loopBody.add(newTree(nnkAsgn, accSym,
          newCall(stepSym, accSym, iSym, xSym, tailArg)))
      else:
        stmts.add(newVarStmt(accSym, nilCode))
        loopBody.add(newTree(nnkAsgn, accSym, bodyCode))
      stmts.add(newTree(nnkForStmt, kSym,
        newCall(ident"countdown",
          newTree(nnkInfix, ident"-", newCall(bindSym"eponymSeqLen", xsSym), newLit(1)),
          newLit(0)),
        loopBody))
      stmts.add(accSym)
      var blk = newNimNode(nnkBlockStmt)
      blk.add(newEmptyNode())
      blk.add(stmts)
      blk

proc cgReprOptionElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                      env: seq[NimNode]): NimNode =
  ## `optionElim A motive noneC someC o` over `Option[element]`
  ## representation: `if o.isSome: someC(o.get) else: noneC`. The some
  ## case must be a syntactic single lambda `lam (v). body` with an
  ## already-supported element representation, including a nondependent
  ## closure. `noneC` is evaluated before the test,
  ## matching the interpreter's strict argument evaluation (a diverging
  ## none-branch diverges the eliminator on both sides); the motive is
  ## skipped, as for `boolElim`.
  checkElimCases(r, "optionElim", [0, 1], nParams = 1)
  let elemRt = ctx.checkSeqElemArg(appArgs, "optionElim", env)
  ctx.checkMotiveKind(r, appArgs, 1, env)
  let someLam = appArgs[3]
  if someLam.kind != tLam:
    raise newException(CgUnsupported,
      "optionElim some case is not a syntactic lambda")
  if someLam.dom.isNil or
      not sameReprType(ctx.reprTypeOf(someLam.dom,
        typeVars = ctx.reprTypeVarsAtEnv(env)), elemRt):
    raise newException(CgUnsupported,
      "optionElim value domain outside the supported representation fragment")
  let resultRt = ctx.reprTypeOf(motiveCodomain(appArgs[1]),
    typeVars = ctx.motiveTypeVars(appArgs[1], env))
  let branchRt = ctx.elimBranchRepr(resultRt, "optionElim", true)
  let noneCode = cgReprElimBranch(ctx, appArgs[2], env, branchRt,
    "optionElim")
  let oCode = cgReprElimScrutinee(ctx, appArgs[4], env)
  let noneSym = genSym(nskLet, "cgOptNone")
  let oSym = genSym(nskLet, "cgOptO")
  let vSym = genSym(nskLet, "cgOptV")
  ctx.registerBinderReprType(vSym, elemRt)
  let someCode = cgReprElimBranch(ctx, someLam.scope.bdy, @[vSym] & env,
    branchRt, "optionElim")
  var stmts = newStmtList()
  stmts.add(newLetStmt(noneSym, noneCode))
  stmts.add(cgBorrowLetStmt(oSym, oCode))
  var thenBranch = newStmtList()
  if cgElemBorrow(elemRt, vSym, someCode):
    # `get` returns `lent T`: a cursor let borrows the element
    # instead of deep-copying a seq-carrying payload (#581 Gate 4).
    thenBranch.add(newTree(nnkLetSection, newTree(nnkIdentDefs,
      newTree(nnkPragmaExpr, vSym,
        newTree(nnkPragma, ident"cursor")),
      newEmptyNode(),
      newTree(nnkDotExpr, oSym, ident"get"))))
  else:
    thenBranch.add(newLetStmt(vSym,
      newTree(nnkDotExpr, oSym, ident"get")))
  thenBranch.add(someCode)
  stmts.add(newTree(nnkIfStmt,
    newTree(nnkElifBranch,
      newTree(nnkDotExpr, oSym, ident"isSome"), thenBranch),
    newTree(nnkElse, noneSym)))
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgReprNatElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                   env: seq[NimNode]): NimNode =
  ## `natElim motive z s n` over the int representation, compiled to an
  ## iterative fold:
  ##   var acc = z; var k = 0; while k < n: acc = s(k, acc); inc k; acc
  ## The step case must be a syntactic double lambda `lam (p). lam (ih).
  ## body` with an int-representable predecessor domain; the body is
  ## compiled with `p` and `ih` bound to the loop variables. This computes
  ## exactly the interpreter's recursion `s k (fold k)` (each iteration
  ## extends the fold by one successor step) but in constant stack space.
  ## The motive (appArgs[0]) is a type family: it is not evaluated. The
  ## interpreter evaluates it only to a closure value that reduction never
  ## uses, so skipping it is observably identical for every terminating
  ## motive; a diverging type-level motive is the author's problem, as
  ## with all type-level computation in Eponym. Evaluation order of the
  ## remaining args (z, then the scrutinee) matches the interpreter's
  ## strict left-to-right application.
  checkElimCases(r, "natElim", [0, 1])
  let sArg = appArgs[2]
  let nArg = appArgs[3]
  if sArg.kind != tLam or sArg.scope.bdy.kind != tLam:
    raise newException(CgUnsupported,
      "natElim step case is not a syntactic double lambda")
  let ihLam = sArg.scope.bdy
  if sArg.dom.isNil or sArg.dom.kind != tR or
      ctx.reprKindOf(sArg.dom.refId) != repInt:
    raise newException(CgUnsupported,
      "natElim predecessor domain outside the int fragment")
  # The ih domain is `motive p` (not atomic); ih is bound at int and the
  # body must denote an int computation — cgRepr enforces that, so the
  # induction below stays within the fragment by construction.
  let (haveBranchRt, branchRt) = ctx.elimBranchReprOpt(appArgs[0],
    "natElim", true)
  let zCode = cgReprElimBranch(ctx, appArgs[1], env, branchRt, "natElim",
    haveBranchRt)
  let nCode = cgReprElimScrutinee(ctx, nArg, env)
  let zSym = genSym(nskLet, "cgNatZ")
  let nSym = genSym(nskLet, "cgNatN")
  let accSym = genSym(nskVar, "cgNatAcc")
  # The accumulator holds branch results, so its registered
  # representation is the branch descriptor (the expected shape when
  # construction selected it), not the motive's own.
  if haveBranchRt:
    ctx.registerBinderReprType(accSym, branchRt)
  elif not ihLam.dom.isNil:
    try:
      ctx.registerBinderReprType(accSym,
        ctx.reprTypeOf(ihLam.dom, typeVars = ctx.reprTypeVarsAtEnv(env)))
    except CgUnsupported:
      discard
  let kSym = genSym(nskVar, "cgNatK")
  # de Bruijn: V0 = ih (innermost), V1 = p; env is innermost-first.
  let bodyCode = cgReprElimBranch(ctx, ihLam.scope.bdy,
    @[accSym, kSym] & env, branchRt, "natElim", haveBranchRt)
  var stmts = newStmtList()
  stmts.add(newLetStmt(zSym, zCode))
  stmts.add(newLetStmt(nSym, nCode))
  stmts.add(newVarStmt(accSym, zSym))
  stmts.add(newVarStmt(kSym, newLit(0)))
  var loopBody = newStmtList()
  # `acc = body`: the right-hand side is evaluated before the assignment,
  # so the step body may mention the accumulator (as `ih`) soundly.
  loopBody.add(newTree(nnkAsgn, accSym, bodyCode))
  loopBody.add(newCall(ident"inc", kSym))
  stmts.add(newTree(nnkWhileStmt,
    newTree(nnkInfix, ident"<", kSym, nSym), loopBody))
  stmts.add(accSym)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgReprBoolElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                    env: seq[NimNode]): NimNode =
  ## `boolElim motive t f b` over the selected Bool representation. Both branches are evaluated
  ## before the test, matching the interpreter's strict argument
  ## evaluation (a diverging branch diverges the eliminator on both
  ## sides). The motive is skipped, as for `natElim`.
  checkElimCases(r, "boolElim", [0, 0])
  let (haveBranchRt, branchRt) = ctx.elimBranchReprOpt(appArgs[0],
    "boolElim", true)
  let tCode = cgReprElimBranch(ctx, appArgs[1], env, branchRt, "boolElim",
    haveBranchRt)
  let fCode = cgReprElimBranch(ctx, appArgs[2], env, branchRt, "boolElim",
    haveBranchRt)
  let bCode = cgReprElimScrutinee(ctx, appArgs[3], env)
  let tSym = genSym(nskLet, "cgBoolT")
  let fSym = genSym(nskLet, "cgBoolF")
  let bSym = genSym(nskLet, "cgBoolB")
  var stmts = newStmtList()
  stmts.add(newLetStmt(tSym, tCode))
  stmts.add(newLetStmt(fSym, fCode))
  stmts.add(newLetStmt(bSym, bCode))
  let test = if ctx.hasNativeBoolMapping: bSym
    else: newTree(nnkInfix, ident"!=", bSym, newLit(0))
  stmts.add(newTree(nnkIfStmt,
    newTree(nnkElifBranch,
      test, tSym),
    newTree(nnkElse, fSym)))
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgReprEqElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                  env: seq[NimNode]): NimNode =
  ## Equality elimination is representation-preserving when the proof
  ## argument is erased and the motive's codomain has one supported host
  ## representation independent of its equality index. Under those guards,
  ## every Eq proof computes to `refl`, so the eliminator is the base value.
  ## Motives whose result shape is not representable fail closed here.
  checkElimCases(r, "eqElim", [0], nParams = 2)
  if appArgs.len != 6 or r.elimQuantities.len != 6 or
      r.elimQuantities[^1] == q1:
    raise newException(CgUnsupported,
      "eqElim has a linear proof argument that cannot be erased")
  let motive = appArgs[2]
  if motive.kind != tLam or motive.scope.bdy.kind != tLam:
    raise newException(CgUnsupported,
      "eqElim motive is not a syntactic equality family")
  let resultTy = motiveCodomain(motive)
  if resultTy.isNil:
    raise newException(CgUnsupported, "eqElim motive has no result type")
  let resultRt = ctx.reprTypeOf(resultTy,
    typeVars = ctx.motiveTypeVars(motive, env))
  let branchRt = ctx.elimBranchRepr(resultRt, "eqElim", true)
  cgReprElimBranch(ctx, appArgs[3], env, branchRt, "eqElim")

proc cgReprElim(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                env: seq[NimNode]): NimNode =
  ## Match-compile an eliminator application in the repr tier. Only the
  ## canonical eliminators of int-mapped families are supported; anything
  ## else falls back to the Phase 1 backend via CgUnsupported.
  if appArgs.len != r.nargs:
    raise newException(CgUnsupported, "eliminator '" & r.name &
      "' applied to " & $appArgs.len & " args, needs " & $r.nargs &
      " (partial application falls back)")
  case r.name
  of "eqElim": cgReprEqElim(ctx, r, appArgs, env)
  of "natElim": cgReprNatElim(ctx, r, appArgs, env)
  of "boolElim": cgReprBoolElim(ctx, r, appArgs, env)
  of "vecElim": cgReprVecElim(ctx, r, appArgs, env)
  of "listElim": cgReprListElim(ctx, r, appArgs, env)
  of "optionElim": cgReprOptionElim(ctx, r, appArgs, env)
  else:
    # Indexed-family/CExpr/indexed-Nat fold methods compile into
    # separate fold procedures with the motive's own result
    # representation; they do not yet consume the expected
    # descriptor. Fail closed by name where selection could matter
    # instead of letting the descriptor leak into scrutinee or
    # method compilation.
    var familyMapping: HostRuntimeType
    var found = false
    for ctorId, _ in r.cases.pairs:
      if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
        raise newException(CgUnsupported,
          "indexed-family eliminator has an unknown constructor")
      let familyId = ctx.refs[ctorId].famRefId
      if familyId notin ctx.reps:
        raise newException(CgUnsupported, "eliminator '" & r.name &
          "' outside the representation fragment")
      familyMapping = ctx.reps[familyId]
      found = true
    if not found:
      raise newException(CgUnsupported,
        "indexed-family eliminator has no constructor case")
    if ctx.hasExpectedRepr and reprContainsVecShape(ctx.expectedRepr):
      # No selection is needed when the motive result already denotes
      # the expected shape (e.g. a Vec-valued indexed fold in a seq
      # position); only a shape the fold methods would have to select
      # at construction sites fails closed. A parameterized family's
      # motive follows its uniform parameter arguments (#867).
      let motivePosition = if familyMapping.isRuntimeIndexedFamily:
          familyMapping.runtimeIndexedFamilyParameterCount
        else: 0
      var motiveMatches = false
      if motivePosition < appArgs.len:
        try:
          var resultRt = ctx.reprTypeOf(
            motiveCodomain(appArgs[motivePosition]),
            typeVars = ctx.motiveTypeVars(appArgs[motivePosition]))
          # An eta-expanded definition applies the fold result, so
          # the expected descriptor may sit under the motive
          # result's function codomains (#867 callback motive).
          while not motiveMatches:
            motiveMatches = sameReprHostShape(ctx.expectedRepr, resultRt)
            if not motiveMatches and resultRt.kind == repFunc and
                not resultRt.funcCod.isNil:
              resultRt = resultRt.funcCod[]
            else:
              break
        except CgUnsupported:
          motiveMatches = false
      if not motiveMatches:
        let expectedName = reprTypeName(ctx.expectedRepr)
        let rule = arraySeqConversionRule
        raise newException(CgUnsupported, "eliminator '" & r.name &
          "' branch result representation cannot select the expected " &
          expectedName &
          " representation at the construction site without a " &
          "coercion: " & rule)
    let savedHasExpected = ctx.hasExpectedRepr
    let savedExpected = ctx.expectedRepr
    ctx.hasExpectedRepr = false
    defer:
      ctx.hasExpectedRepr = savedHasExpected
      ctx.expectedRepr = savedExpected
    if familyMapping.isRuntimeCExpr:
      return cgReprCExprElim(ctx, r, appArgs, env, familyMapping)
    if familyMapping.isRuntimeIndexedFamily:
      if familyMapping.isRuntimeIndexedFamilyGroup:
        return cgReprIndexedFamilyGroupElim(ctx, r, appArgs, env,
          familyMapping)
      return cgReprIndexedFamilyElim(ctx, r, appArgs, env, familyMapping)
    if not familyMapping.isRuntimeIndexedNat:
      raise newException(CgUnsupported, "eliminator '" & r.name &
        "' outside the representation fragment")
    if familyMapping.isRuntimeIndexedNatRecursive:
      return cgReprIndexedNatRecursiveElim(ctx, r, appArgs, env,
        familyMapping)
    if r.cases.len != 2:
      raise newException(CgUnsupported,
        "runtimeIndexedNat eliminator must have two constructor cases")
    cgReprIndexedNatElim(ctx, r, appArgs, env, familyMapping)

proc cgReprCExprElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode =
  ## Fold the checked CExpr tree directly. The typed wrapper validates the
  ## complete value once at the host boundary; the recursive fold uses only
  ## shallow per-node tag/field checks.
  let ctorNames = mapping.runtimeCExprConstructorNames
  let constructorCount = ctorNames.len
  let expectedNargs = constructorCount + 2
  if constructorCount notin {1, 2, 3, 4} or r.nParams != 0 or
      r.nargs != expectedNargs or appArgs.len != expectedNargs or
      r.cases.len != constructorCount:
    raise newException(CgUnsupported,
      "runtimeCExpr eliminator requires the mapped constructors, methods, " &
      "and a scrutinee")
  let motive = appArgs[0]
  if motive.isNil or motive.kind != tLam or motive.qty == q0 or
      motive.scope.bdy.isNil or motive.scope.bdy.kind != tR:
    raise newException(CgUnsupported,
      "runtimeCExpr motive must return an index-independent atomic type")
  let resultRt = ctx.reprTypeOf(motive.scope.bdy,
    typeVars = ctx.reprTypeVars)
  let methodOrdinals = @[
    ctorNames.find(mapping.runtimeCExprLogSumConstructorName),
    if mapping.runtimeCExprAddConstructorName.len > 0:
      ctorNames.find(mapping.runtimeCExprAddConstructorName) else: -1,
    if mapping.runtimeCExprConstantConstructorName.len > 0:
      ctorNames.find(mapping.runtimeCExprConstantConstructorName) else: -1,
    if mapping.runtimeCExprScaleConstructorName.len > 0:
      ctorNames.find(mapping.runtimeCExprScaleConstructorName) else: -1]
  if methodOrdinals[0] < 0 or
      methodOrdinals.filterIt(it >= 0).toHashSet.len != constructorCount:
    raise newException(CgUnsupported,
      "runtimeCExpr constructor order does not match its mapping")
  let methodArities = @[2, 4, 1, 3]
  let fieldPositions = @[@[0, 1], @[0, 2], @[0], @[0, 1]]
  let constructorArities = @[2, 2, 1, 2]
  var seen = newSeq[bool](constructorCount)
  for ctorId, candidate in r.cases.pairs:
    if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
      raise newException(CgUnsupported,
        "runtimeCExpr eliminator has an unknown constructor")
    let name = ctx.refs[ctorId].name
    let ordinal = ctorNames.find(name)
    if ordinal < 0 or ordinal >= constructorCount or seen[ordinal]:
      raise newException(CgUnsupported,
        "runtimeCExpr eliminator has an unsupported constructor shape")
    let tag = if name == mapping.runtimeCExprLogSumConstructorName: 0
      elif name == mapping.runtimeCExprAddConstructorName: 1
      elif name == mapping.runtimeCExprConstantConstructorName: 2
      elif name == mapping.runtimeCExprScaleConstructorName: 3
      else: -1
    if tag < 0:
      raise newException(CgUnsupported,
        "runtimeCExpr eliminator has an unmapped constructor case")
    let methodSlot = candidate.ctorArity +
      (constructorCount - 1 - ordinal)
    var head = candidate.contractum
    var branchArgs: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      branchArgs.add(head.arg)
      head = head.fn
    branchArgs.reverse()
    if candidate.ctorArity != constructorArities[tag]:
      raise newException(CgUnsupported,
        "runtimeCExpr constructor has an unsupported field count")
    let expectedMethodArity = methodArities[tag]
    if head.isNil or head.kind != tV or head.idx != methodSlot or
        branchArgs.len != expectedMethodArity:
      var argShape: seq[string] = @[]
      for arg in branchArgs:
        argShape.add(if arg.kind == tV: "v" & $arg.idx else: $arg.kind)
      raise newException(CgUnsupported,
        "runtimeCExpr case must apply its method to the supported fields " &
        "and induction hypotheses (" & name & ": " & $argShape & ")")
    for j, fieldPos in fieldPositions[tag]:
      if branchArgs[fieldPos].isNil or branchArgs[fieldPos].kind != tV or
          branchArgs[fieldPos].idx != candidate.ctorArity - 1 - j:
        raise newException(CgUnsupported,
          "runtimeCExpr method fields are not in constructor order")
    if tag in {1, 3}:
      let inductionPositions = if tag == 1: @[(1, 1), (3, 0)] else: @[(2, 0)]
      for (ihPos, childIdx) in inductionPositions:
        var recHead = branchArgs[ihPos]
        var recArgs: seq[Term] = @[]
        while not recHead.isNil and recHead.kind == tApp:
          recArgs.add(recHead.arg)
          recHead = recHead.fn
        recArgs.reverse()
        if recHead.isNil or recHead.kind != tR or
            recHead.refId notin ctx.refs or
            ctx.refs[recHead.refId].kind != cgkElim or
            ctx.refs[recHead.refId].name != r.name or
            recArgs.len != expectedNargs or recArgs[^1].isNil or
            recArgs[^1].kind != tV or recArgs[^1].idx != childIdx:
          raise newException(CgUnsupported,
            "runtimeCExpr induction hypotheses must fold the child fields")
        for argPos in 0 ..< recArgs.len - 1:
          let expectedVar = if argPos == recArgs.len - 2: 2
            else: candidate.ctorArity + recArgs.len - 2 - argPos
          if recArgs[argPos].isNil or recArgs[argPos].kind != tV or
              recArgs[argPos].idx != expectedVar:
            raise newException(CgUnsupported,
              "runtimeCExpr induction hypotheses must reuse their motive " &
              "and methods")
    seen[ordinal] = true
  if seen.anyIt(not it):
    raise newException(CgUnsupported,
      "runtimeCExpr eliminator is missing a mapped constructor case")

  var methods = newSeq[Term](constructorCount)
  methods.setLen(4)
  for tag, ordinal in methodOrdinals:
    if ordinal < 0: continue
    methods[tag] = appArgs[1 + ordinal]
    var methodTerm = methods[tag]
    for _ in 0 ..< methodArities[tag]:
      if methodTerm.isNil or methodTerm.kind != tLam or
          methodTerm.qty == q0 or methodTerm.dom.isNil:
        raise newException(CgUnsupported,
          "runtimeCExpr methods must be computational lambdas with the " &
          "supported field/IH arities")
      discard ctx.reprTypeOf(methodTerm.dom, typeVars = ctx.reprTypeVars)
      methodTerm = methodTerm.scope.bdy

  let logSumMethod = methods[0]
  let addMethod = methods[1]
  let constantMethod = methods[2]
  let scaleMethod = methods[3]
  let valueSym = genSym(nskLet, "runtimeCExprValue")
  let foldSym = genSym(nskProc, "runtimeCExprFold")
  let nodeSym = genSym(nskParam, "runtimeCExprNode")
  let logFieldsSym = genSym(nskLet, "runtimeCExprLogSumFields")
  let indexSym = genSym(nskLet, "runtimeCExprIndex")
  let exprSym = genSym(nskLet, "runtimeCExprExpr")
  let logSumBody = cgRepr(ctx,
    logSumMethod.scope.bdy.scope.bdy,
    @[exprSym, indexSym] & env)
  let logSumBranch = newStmtList(
    newLetStmt(logFieldsSym,
      newCall(bindSym"runtimeCExprLogSumFieldsShallow", nodeSym)),
    newLetStmt(indexSym, newDotExpr(logFieldsSym, ident"index")),
    newLetStmt(exprSym, newDotExpr(logFieldsSym, ident"expression")),
    newTree(nnkReturnStmt, logSumBody))
  var dispatch = newNimNode(nnkCaseStmt)
  dispatch.add(newCall(bindSym"runtimeCExprTag", nodeSym))
  dispatch.add(newTree(nnkOfBranch, newLit(0), logSumBranch))
  var foldBody = newStmtList()
  if addMethod != nil:
    let addFieldsSym = genSym(nskLet, "runtimeCExprAddFields")
    let leftSym = genSym(nskLet, "runtimeCExprLeft")
    let leftIhSym = genSym(nskLet, "runtimeCExprLeftIh")
    let rightSym = genSym(nskLet, "runtimeCExprRight")
    let rightIhSym = genSym(nskLet, "runtimeCExprRightIh")
    let addBody = cgRepr(ctx,
      addMethod.scope.bdy.scope.bdy.scope.bdy.scope.bdy,
      @[rightIhSym, rightSym, leftIhSym, leftSym] & env)
    let addBranch = newStmtList(
      newLetStmt(addFieldsSym,
        newCall(bindSym"runtimeCExprAddFieldsShallow", nodeSym)),
      newLetStmt(leftSym, newDotExpr(addFieldsSym, ident"left")),
      newLetStmt(leftIhSym, newCall(foldSym, leftSym)),
      newLetStmt(rightSym, newDotExpr(addFieldsSym, ident"right")),
      newLetStmt(rightIhSym, newCall(foldSym, rightSym)),
      newTree(nnkReturnStmt, addBody))
    dispatch.add(newTree(nnkOfBranch, newLit(1), addBranch))
  if constantMethod != nil:
    let scalarSym = genSym(nskLet, "runtimeCExprConstant")
    let constantBody = cgRepr(ctx,
      constantMethod.scope.bdy,
      @[scalarSym] & env)
    let constantBranch = newStmtList(
      newLetStmt(scalarSym,
        newCall(bindSym"runtimeCExprConstantValueShallow", nodeSym)),
      newTree(nnkReturnStmt, constantBody))
    dispatch.add(newTree(nnkOfBranch, newLit(2), constantBranch))
  if scaleMethod != nil:
    let scaleFieldsSym = genSym(nskLet, "runtimeCExprScaleFields")
    let factorSym = genSym(nskLet, "runtimeCExprScaleFactor")
    let childSym = genSym(nskLet, "runtimeCExprScaleChild")
    let childIhSym = genSym(nskLet, "runtimeCExprScaleChildIh")
    let scaleBody = cgRepr(ctx,
      scaleMethod.scope.bdy.scope.bdy.scope.bdy,
      @[childIhSym, childSym, factorSym] & env)
    let scaleBranch = newStmtList(
      newLetStmt(scaleFieldsSym,
        newCall(bindSym"runtimeCExprScaleFieldsShallow", nodeSym)),
      newLetStmt(factorSym, newDotExpr(scaleFieldsSym, ident"factor")),
      newLetStmt(childSym, newDotExpr(scaleFieldsSym, ident"child")),
      newLetStmt(childIhSym, newCall(foldSym, childSym)),
      newTree(nnkReturnStmt, scaleBody))
    dispatch.add(newTree(nnkOfBranch, newLit(3), scaleBranch))
  dispatch.add(newTree(nnkElse,
    newCall(bindSym"raiseInvalidRuntimeCExpr")))
  foldBody.add(dispatch)

  var foldProc = newNimNode(nnkProcDef)
  foldProc.add(foldSym)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  var foldFormal = newNimNode(nnkFormalParams)
  foldFormal.add(nimReprType(resultRt))
  foldFormal.add(newIdentDefs(nodeSym,
    newTree(nnkBracketExpr, bindSym"RuntimeCExpr",
      newLit(mapping.runtimeFamilyKey)), newEmptyNode()))
  foldProc.add(foldFormal)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  foldProc.add(foldBody)

  let valueCode = cgRepr(ctx, appArgs[^1], env)
  result = newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    newLetStmt(valueSym, valueCode),
    foldProc,
    newCall(foldSym, valueSym)))

proc cgReprIndexedFamilyElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode =
  ## Directly fold a family described by runtimeIndexedFamily metadata.
  ## Constructor ordinals, field positions, and recursive indices all come
  ## from the checked descriptor; names are used only to match the kernel's
  ## constructor refs to those descriptor entries.
  let constructorCount = mapping.runtimeIndexedFamilyConstructorNames.len
  let indexCount = if mapping.runtimeIndexedFamilyHasIndex: 1 else: 0
  let parameterCount = mapping.runtimeIndexedFamilyParameterCount
  # motive + methods + indices + value, preceded by the uniform Univ
  # parameter arguments for a parameterized family (#867)
  let expectedNargs = constructorCount + indexCount + 2 + parameterCount
  if constructorCount == 0 or r.nParams != parameterCount or
      r.nargs != expectedNargs or
      appArgs.len != expectedNargs or r.cases.len != constructorCount:
    raise newException(CgUnsupported,
      "runtimeIndexedFamily eliminator requires its mapped constructors, " &
      "methods, index arguments, and scrutinee")

  let motive = appArgs[parameterCount]
  var motiveResult = motive
  for _ in 0 ..< indexCount + 1:
    if motiveResult.isNil or motiveResult.kind != tLam or
        motiveResult.qty == q0 or motiveResult.scope.bdy.isNil:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily motive must bind its indices and value")
    motiveResult = motiveResult.scope.bdy

  proc dependsOnFamilyIndex(t: Term, depth = 0): bool =
    if t.isNil: return false
    case t.kind
    of tV:
      t.idx == depth + 1
    of tApp:
      dependsOnFamilyIndex(t.fn, depth) or
        dependsOnFamilyIndex(t.arg, depth)
    of tPi, tSi, tLam:
      dependsOnFamilyIndex(t.dom, depth) or
        dependsOnFamilyIndex(t.scope.bdy, depth + 1)
    of tLet:
      dependsOnFamilyIndex(t.letTy, depth) or
        dependsOnFamilyIndex(t.letVal, depth) or
        dependsOnFamilyIndex(t.letScope.bdy, depth + 1)
    of tPair:
      dependsOnFamilyIndex(t.pFst, depth) or
        dependsOnFamilyIndex(t.pSnd, depth) or
        dependsOnFamilyIndex(t.pScope.bdy, depth + 1)
    of tFst, tSnd, tAbsurd:
      dependsOnFamilyIndex(t.sub, depth)
    of tMeta:
      for arg in t.metaSpine:
        if dependsOnFamilyIndex(arg, depth): return true
      false
    of tPrim:
      dependsOnFamilyIndex(t.primTy, depth)
    else:
      false

  proc dependsOnFamilyValue(t: Term, depth = 0): bool =
    if t.isNil: return false
    case t.kind
    of tV:
      t.idx == depth
    of tApp:
      dependsOnFamilyValue(t.fn, depth) or
        dependsOnFamilyValue(t.arg, depth)
    of tPi, tSi, tLam:
      dependsOnFamilyValue(t.dom, depth) or
        dependsOnFamilyValue(t.scope.bdy, depth + 1)
    of tLet:
      dependsOnFamilyValue(t.letTy, depth) or
        dependsOnFamilyValue(t.letVal, depth) or
        dependsOnFamilyValue(t.letScope.bdy, depth + 1)
    of tPair:
      dependsOnFamilyValue(t.pFst, depth) or
        dependsOnFamilyValue(t.pSnd, depth) or
        dependsOnFamilyValue(t.pScope.bdy, depth + 1)
    of tFst, tSnd, tAbsurd:
      dependsOnFamilyValue(t.sub, depth)
    of tMeta:
      for arg in t.metaSpine:
        if dependsOnFamilyValue(arg, depth): return true
      false
    of tPrim:
      dependsOnFamilyValue(t.primTy, depth)
    else:
      false

  var dependentVectorDataResult = false
  var dependentVecResult = false
  var dependentMotiveResult = false
  if mapping.runtimeIndexedFamilyHasIndex and
      dependsOnFamilyIndex(motiveResult):
    var resultHead = motiveResult
    var resultArgs: seq[Term] = @[]
    while not resultHead.isNil and resultHead.kind == tApp:
      resultArgs.add(resultHead.arg)
      resultHead = resultHead.fn
    resultArgs.reverse()
    if not resultHead.isNil and resultHead.kind == tR and
        resultHead.refId in ctx.refs and resultHead.refId in ctx.reps:
      if ctx.refs[resultHead.refId].name == "VectorData" and
          resultArgs.len == 1 and not resultArgs[0].isNil and
          resultArgs[0].kind == tV and resultArgs[0].idx == 1 and
          ctx.reps[resultHead.refId].isOpaqueIdentityMapping:
        dependentVectorDataResult = true
      elif ctx.reps[resultHead.refId].isRuntimeVector and
          resultArgs.len == 2 and not resultArgs[1].isNil and
          resultArgs[1].kind == tV and resultArgs[1].idx == 1:
        dependentVecResult = true
    if not (dependentVectorDataResult or dependentVecResult):
      # General dependent motive (#867): any data-shaped or callable
      # result whose representation the plan records -- Sigma,
      # Option/List/Vec containers, the family itself, a callback
      # returning an index-dependent Vec, a computed Vec index
      # (`Vec A (suc i)`). The fold validates each node's result
      # against the expected index with the shared boundary walk
      # (shape and indexed-family obligations; scalar domains stay
      # with checked construction, as for the Vec motive). A motive
      # depending on the scrutinee value itself has no host
      # denotation for its result obligations and fails closed.
      if dependsOnFamilyValue(motiveResult):
        raise newException(CgUnsupported,
          "runtimeIndexedFamily motive dependent on the scrutinee " &
          "value is not supported; the motive may depend on the index")
      dependentMotiveResult = true
  let resultRt = ctx.reprTypeOf(motiveResult,
    typeVars = ctx.motiveTypeVars(motive, env))

  proc matchesIndexTerm(context: CodegenCtx, term: Term,
      expr: RuntimeNatIndexExpr, constructorArity: int,
      placeholders: seq[string] = @[]): bool =
    if term.isNil: return false
    case expr.kind
    of rniePlaceholder:
      term.kind == tV and
        int(term.idx) == placeholders.find(expr.placeholderName)
    of rnieArgument, rniePayloadArgument:
      let expectedVar = placeholders.len + constructorArity - 1 -
        expr.argumentPosition
      term.kind == tV and term.idx == expectedVar
    of rnieLiteral:
      if term.kind == tNatLit:
        term.natLitVal == expr.literal
      elif expr.literal == 0 and term.kind == tR and
          term.refId in context.refs:
        context.refs[term.refId].name == "zero"
      elif mapping.runtimeIndexedFamilyIndexIsBool and
          term.kind == tR and term.refId in context.refs:
        context.refs[term.refId].name ==
          (if expr.literal == 1: "true" else: "false")
      else:
        false
    of rnieSuc, rnieAdd, rnieMul, rnieMin, rnieNot, rnieIf, rnieCall,
        rnieElim, rnieConstructor:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg)
        head = head.fn
      args.reverse()
      if head.kind != tR or head.refId notin context.refs: return false
      case expr.kind
      of rnieSuc, rnieNot:
        not expr.operand.isNil and
          context.refs[head.refId].name ==
            (if expr.kind == rnieSuc: "suc" else: "not") and
          args.len == 1 and
          matchesIndexTerm(context, args[0], expr.operand[], constructorArity, placeholders)
      of rnieAdd, rnieMul, rnieMin:
        not expr.left.isNil and not expr.right.isNil and
          context.refs[head.refId].name ==
            (if expr.kind == rnieAdd: "add"
             elif expr.kind == rnieMul: "mul" else: "natMin") and
          args.len == 2 and
          matchesIndexTerm(context, args[0], expr.left[], constructorArity, placeholders) and
          matchesIndexTerm(context, args[1], expr.right[], constructorArity, placeholders)
      of rnieIf:
        not expr.condition.isNil and not expr.thenIndex.isNil and
          not expr.elseIndex.isNil and
          ((context.refs[head.refId].name == "boolElim" and
            args.len == 4 and
            matchesIndexTerm(context, args[3], expr.condition[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, args[1], expr.thenIndex[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, args[2], expr.elseIndex[],
              constructorArity, placeholders)) or
           (context.refs[head.refId].name == "ifThenElse" and
            args.len in {3, 4} and
            matchesIndexTerm(context, args[^3], expr.condition[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, args[^2], expr.thenIndex[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, args[^1], expr.elseIndex[],
              constructorArity, placeholders)))
      of rnieCall:
        # Generic callee (#581): the checked spine carries Univ
        # instantiations and erased arguments the descriptor's
        # value-argument list omits; match the kept positions.
        context.refs[head.refId].name == expr.calleeName and
          (block:
            var valueArgs: seq[Term] = @[]
            let calleeRef = context.refs[head.refId]
            for i, arg in args:
              let dropped = calleeRef.kind == cgkDefn and
                ((i < calleeRef.piIsTypeBinder.len and
                  calleeRef.piIsTypeBinder[i]) or
                 (i < calleeRef.piQuantities.len and
                  calleeRef.piQuantities[i] == q0))
              if not dropped: valueArgs.add(arg)
            var allMatch = valueArgs.len == expr.callArgs.len
            if allMatch:
              for i, argExpr in expr.callArgs:
                if argExpr.isNil or not matchesIndexTerm(context, valueArgs[i],
                    argExpr[], constructorArity, placeholders):
                  allMatch = false
                  break
            allMatch)
      of rnieElim:
        # Descriptor eliminator index (#581): match the fold
        # shape; motive/type/proof arguments are not evaluated,
        # step binders match as placeholders in de Bruijn order.
        if context.refs[head.refId].name != expr.elimHead or
            expr.elimZero.isNil:
          return false
        let names = expr.elimPlaceholderNames
        case expr.elimHead
        of "natElim":
          if args.len != 4 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 2: return false
          var step = args[2]
          for _ in 0 ..< 2:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          matchesIndexTerm(context, args[1], expr.elimZero[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, step, expr.elimStep[],
              constructorArity, @[names[1], names[0]] & placeholders) and
            matchesIndexTerm(context, args[3], expr.elimScrut[],
              constructorArity, placeholders)
        of "optionElim":
          if args.len != 5 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 1: return false
          var step = args[3]
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
          matchesIndexTerm(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, step, expr.elimStep[],
              constructorArity, @[names[0]] & placeholders) and
            matchesIndexTerm(context, args[4], expr.elimScrut[],
              constructorArity, placeholders)
        of "listElim":
          if args.len != 5 or expr.elimStep.isNil or
              expr.elimScrut.isNil or names.len < 2: return false
          var step = args[3]
          for _ in 0 ..< 3:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          matchesIndexTerm(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, step, expr.elimStep[], constructorArity,
              @[names[1], (if names.len > 2: names[2] else: ""), names[0]] & placeholders) and
            matchesIndexTerm(context, args[4], expr.elimScrut[],
              constructorArity, placeholders)
        of "vecElim":
          if args.len != 6 or expr.elimStep.isNil or
              expr.elimScrut.isNil or expr.elimLength.isNil or
              names.len < 3: return false
          var step = args[3]
          for _ in 0 ..< 4:
            if step.isNil or step.kind != tLam: return false
            step = step.scope.bdy
          matchesIndexTerm(context, args[2], expr.elimZero[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, step, expr.elimStep[], constructorArity,
              @[names[1], (if names.len > 3: names[3] else: ""), names[0], names[2]] & placeholders) and
            matchesIndexTerm(context, args[4], expr.elimLength[],
              constructorArity, placeholders) and
            matchesIndexTerm(context, args[5], expr.elimScrut[],
              constructorArity, placeholders)
        of "eqElim":
          args.len == 6 and
            matchesIndexTerm(context, args[3], expr.elimZero[],
              constructorArity, placeholders)
        else: false
      of rnieConstructor:
        if context.refs[head.refId].name != expr.ctorName:
          return false
        let valueOffset = if expr.ctorFamilyName == "Vec" and
            expr.ctorName == "cons": 2 else: 1
        if args.len != valueOffset + expr.ctorArgs.len:
          return false
        if not expr.ctorLength.isNil and
            not matchesIndexTerm(context, args[1],
              expr.ctorLength[], constructorArity, placeholders):
          return false
        var allMatch = true
        for i, argExpr in expr.ctorArgs:
          if argExpr.isNil or not matchesIndexTerm(context,
              args[valueOffset + i], argExpr[], constructorArity,
              placeholders):
            allMatch = false
            break
        allMatch
      else: false

  proc hoArgumentPositions(ordinal: int): seq[int] =
    for fieldIx in mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
        ordinal]:
      if fieldIx >= 0 and fieldIx <
          mapping.runtimeIndexedFamilyPayloadArgumentPositions[
            ordinal].len:
        result.add(mapping.runtimeIndexedFamilyPayloadArgumentPositions[
          ordinal][fieldIx])

  proc containerArgumentPositions(ordinal: int): seq[int] =
    for fieldIx in mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[ordinal]:
      if fieldIx >= 0 and fieldIx <
          mapping.runtimeIndexedFamilyPayloadArgumentPositions[
            ordinal].len:
        result.add(mapping.runtimeIndexedFamilyPayloadArgumentPositions[
          ordinal][fieldIx])

  proc externalContainerName(ordinal, containerIx: int): string =
    ## Container-of-other-family leaf name (#581), or "" for a
    ## recursive container field. An external field carries no
    ## induction hypothesis in the eliminator contractum.
    containerPayloadExternalNameOf(unsafeAddr mapping, ordinal,
      containerIx)

  proc hoTargetTag(ordinal, hoOrdinal: int): int =
    ## Higher-order payload target tag (#581): >= 0 recursive,
    ## negative for a parameter/scalar/external target, which
    ## carries no induction hypothesis in the contractum.
    if ordinal < mapping
          .runtimeIndexedFamilyHoPayloadFamilies.len and
        hoOrdinal < mapping.runtimeIndexedFamilyHoPayloadFamilies[
          ordinal].len:
      mapping.runtimeIndexedFamilyHoPayloadFamilies[ordinal][
        hoOrdinal]
    else: 0

  proc hoMatchesIndexTerm(context: CodegenCtx, term: Term,
      expr: RuntimeNatIndexExpr, constructorArity, fieldPosition,
      teleLen: int, placeholders: seq[string] = @[]): bool =
    if term.isNil: return false
    case expr.kind
    of rniePlaceholder:
      term.kind == tV and
        int(term.idx) == placeholders.find(expr.placeholderName)
    of rnieArgument, rniePayloadArgument:
      let expectedVar = placeholders.len + (
        if expr.argumentPosition < fieldPosition:
          teleLen + constructorArity - 1 - expr.argumentPosition
        else:
          teleLen - 1 - (expr.argumentPosition - fieldPosition))
      term.kind == tV and int(term.idx) == expectedVar
    of rnieLiteral:
      matchesIndexTerm(context, term, expr, constructorArity)
    of rnieSuc, rnieNot:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.operand.isNil and not head.isNil and head.kind == tR and
        head.refId in context.refs and
        context.refs[head.refId].name ==
          (if expr.kind == rnieSuc: "suc" else: "not") and
        args.len == 1 and hoMatchesIndexTerm(context, args[0],
          expr.operand[], constructorArity, fieldPosition, teleLen,
          placeholders)
    of rnieAdd, rnieMul, rnieMin:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.left.isNil and not expr.right.isNil and
        not head.isNil and head.kind == tR and
        head.refId in context.refs and
        context.refs[head.refId].name ==
          (if expr.kind == rnieAdd: "add"
           elif expr.kind == rnieMul: "mul" else: "natMin") and
        args.len == 2 and
        hoMatchesIndexTerm(context, args[0], expr.left[],
          constructorArity, fieldPosition, teleLen, placeholders) and
        hoMatchesIndexTerm(context, args[1], expr.right[],
          constructorArity, fieldPosition, teleLen, placeholders)
    of rnieElim:
      # Descriptor eliminator child index (#581) inside an IH
      # lambda: match the fold shape with step placeholders, as
      # in the direct matcher.
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.elimHead or
          expr.elimZero.isNil:
        return false
      let names = expr.elimPlaceholderNames
      case expr.elimHead
      of "natElim":
        if args.len != 4 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 2: return false
        var step = args[2]
        for _ in 0 ..< 2:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoMatchesIndexTerm(context, args[1], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoMatchesIndexTerm(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], names[0]] & placeholders) and
          hoMatchesIndexTerm(context, args[3], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "optionElim":
        if args.len != 5 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 1: return false
        var step = args[3]
        if step.isNil or step.kind != tLam: return false
        step = step.scope.bdy
        hoMatchesIndexTerm(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoMatchesIndexTerm(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen, @[names[0]] & placeholders) and
          hoMatchesIndexTerm(context, args[4], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "listElim":
        if args.len != 5 or expr.elimStep.isNil or
            expr.elimScrut.isNil or names.len < 2: return false
        var step = args[3]
        for _ in 0 ..< 3:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoMatchesIndexTerm(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoMatchesIndexTerm(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], (if names.len > 2: names[2] else: ""), names[0]] & placeholders) and
          hoMatchesIndexTerm(context, args[4], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "vecElim":
        if args.len != 6 or expr.elimStep.isNil or
            expr.elimScrut.isNil or expr.elimLength.isNil or
            names.len < 3: return false
        var step = args[3]
        for _ in 0 ..< 4:
          if step.isNil or step.kind != tLam: return false
          step = step.scope.bdy
        hoMatchesIndexTerm(context, args[2], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders) and
          hoMatchesIndexTerm(context, step, expr.elimStep[], constructorArity,
            fieldPosition, teleLen,
            @[names[1], (if names.len > 3: names[3] else: ""), names[0], names[2]] & placeholders) and
          hoMatchesIndexTerm(context, args[4], expr.elimLength[],
            constructorArity, fieldPosition, teleLen, placeholders) and
          hoMatchesIndexTerm(context, args[5], expr.elimScrut[],
            constructorArity, fieldPosition, teleLen, placeholders)
      of "eqElim":
        args.len == 6 and
          hoMatchesIndexTerm(context, args[3], expr.elimZero[], constructorArity,
            fieldPosition, teleLen, placeholders)
      else: false
    of rnieIf:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      not expr.condition.isNil and not expr.thenIndex.isNil and
        not expr.elseIndex.isNil and not head.isNil and
        head.kind == tR and head.refId in context.refs and
        ((context.refs[head.refId].name == "boolElim" and
          args.len == 4 and
          hoMatchesIndexTerm(context, args[3], expr.condition[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoMatchesIndexTerm(context, args[1], expr.thenIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoMatchesIndexTerm(context, args[2], expr.elseIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders)) or
         (context.refs[head.refId].name == "ifThenElse" and
          args.len in {3, 4} and
          hoMatchesIndexTerm(context, args[^3], expr.condition[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoMatchesIndexTerm(context, args[^2], expr.thenIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders) and
          hoMatchesIndexTerm(context, args[^1], expr.elseIndex[],
            constructorArity, fieldPosition, teleLen,
            placeholders)))
    of rnieCall:
      # Defined-function child index (#581) inside an IH lambda:
      # match the callee and its kept value arguments, as in the
      # direct matcher; a compound telescope binder is a payload
      # leaf (`length xs`).
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.calleeName:
        return false
      var valueArgs: seq[Term] = @[]
      let calleeRef = context.refs[head.refId]
      for i, arg in args:
        let dropped = calleeRef.kind == cgkDefn and
          ((i < calleeRef.piIsTypeBinder.len and
            calleeRef.piIsTypeBinder[i]) or
           (i < calleeRef.piQuantities.len and
            calleeRef.piQuantities[i] == q0))
        if not dropped: valueArgs.add(arg)
      if valueArgs.len != expr.callArgs.len: return false
      for i, argExpr in expr.callArgs:
        if argExpr.isNil or not hoMatchesIndexTerm(context,
            valueArgs[i], argExpr[], constructorArity,
            fieldPosition, teleLen, placeholders):
          return false
      true
    of rnieConstructor:
      var head = term
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg); head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR or
          head.refId notin context.refs or
          context.refs[head.refId].name != expr.ctorName:
        return false
      let valueOffset = if expr.ctorFamilyName == "Vec" and
          expr.ctorName == "cons": 2 else: 1
      if args.len != valueOffset + expr.ctorArgs.len:
        return false
      if not expr.ctorLength.isNil and
          not hoMatchesIndexTerm(context, args[1], expr.ctorLength[],
            constructorArity, fieldPosition, teleLen, placeholders):
        return false
      for i, argExpr in expr.ctorArgs:
        if argExpr.isNil or not hoMatchesIndexTerm(context,
            args[valueOffset + i], argExpr[], constructorArity,
            fieldPosition, teleLen, placeholders):
          return false
      true

  var seen = newSeq[bool](constructorCount)
  var methodArities = newSeq[int](constructorCount)
  var recursiveCounts = newSeq[int](constructorCount)
  for ctorId, branch in r.cases.pairs:
    if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily eliminator has an unknown constructor")
    let ordinal = mapping.runtimeIndexedFamilyConstructorRefIds.find(ctorId)
    if ordinal < 0 or ordinal >= constructorCount or seen[ordinal] or
        branch.ctorArity !=
          mapping.runtimeIndexedFamilyArgumentCounts[ordinal]:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily eliminator constructor shape disagrees with its descriptor")
    seen[ordinal] = true
    let recursivePositions =
      mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ordinal]
    recursiveCounts[ordinal] = recursivePositions.len
    let expectedMethodSlot = branch.ctorArity + indexCount +
      (constructorCount - 1 - ordinal)
    var head = branch.contractum
    var branchArgs: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      branchArgs.add(head.arg)
      head = head.fn
    branchArgs.reverse()
    if head.isNil or head.kind != tV or head.idx != expectedMethodSlot:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily reduction must apply its constructor method")
    let hoPositions = hoArgumentPositions(ordinal)
    let containerPositions = containerArgumentPositions(ordinal)
    var recursiveContainerCount = 0
    for containerIx in 0 ..< containerPositions.len:
      if externalContainerName(ordinal, containerIx).len == 0:
        inc recursiveContainerCount
    var selfHoCount = 0
    for hoOrdinal in 0 ..< hoPositions.len:
      if hoTargetTag(ordinal, hoOrdinal) >= 0: inc selfHoCount
    let expectedMethodArity = branch.ctorArity + recursivePositions.len +
      selfHoCount + recursiveContainerCount
    if branchArgs.len != expectedMethodArity:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily method must receive fields and interleaved induction hypotheses")
    var methodArg = 0
    for fieldPosition in 0 ..< branch.ctorArity:
      let expectedFieldVar = branch.ctorArity - 1 - fieldPosition
      let fieldArg = branchArgs[methodArg]
      if fieldArg.isNil or fieldArg.kind != tV or
          fieldArg.idx != expectedFieldVar:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily method fields are not in constructor order")
      inc methodArg
      let hoOrdinal = hoPositions.find(fieldPosition)
      if hoOrdinal >= 0 and hoTargetTag(ordinal, hoOrdinal) >= 0:
        let teleLen = mapping.runtimeIndexedFamilyHoPayloadTeleIsBool[
          ordinal][hoOrdinal].len
        var ihTerm = branchArgs[methodArg]
        for _ in 0 ..< teleLen:
          if ihTerm.isNil or ihTerm.kind != tLam:
            raise newException(CgUnsupported,
              "runtimeIndexedFamily higher-order induction hypothesis " &
              "must be a lambda over its telescope")
          ihTerm = ihTerm.scope.bdy
        var recHead = ihTerm
        var recArgs: seq[Term] = @[]
        while not recHead.isNil and recHead.kind == tApp:
          recArgs.add(recHead.arg)
          recHead = recHead.fn
        recArgs.reverse()
        var scrutinee = recArgs[^1]
        var scrutineeArgs: seq[Term] = @[]
        while not scrutinee.isNil and scrutinee.kind == tApp:
          scrutineeArgs.add(scrutinee.arg)
          scrutinee = scrutinee.fn
        scrutineeArgs.reverse()
        var scrutineeOk = not scrutinee.isNil and
          scrutinee.kind == tV and
          int(scrutinee.idx) == teleLen + expectedFieldVar and
          scrutineeArgs.len == teleLen
        if scrutineeOk:
          for teleIx, teleArg in scrutineeArgs:
            if teleArg.isNil or teleArg.kind != tV or
                int(teleArg.idx) != teleLen - 1 - teleIx:
              scrutineeOk = false
              break
        if recHead.isNil or recHead.kind != tR or
            recHead.refId notin ctx.refs or
            ctx.refs[recHead.refId].kind != cgkElim or
            ctx.refs[recHead.refId].name != r.name or
            recArgs.len != expectedNargs or not scrutineeOk:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order induction hypothesis " &
            "must fold the applied field")
        if mapping.runtimeIndexedFamilyHasIndex and
            not hoMatchesIndexTerm(ctx, recArgs[^2], mapping
              .runtimeIndexedFamilyHoPayloadIndices[ordinal][hoOrdinal],
              branch.ctorArity, fieldPosition, teleLen):
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order induction hypothesis " &
            "uses the wrong descriptor-derived child index")
        inc methodArg
        continue
      let containerOrdinal = containerPositions.find(fieldPosition)
      if containerOrdinal >= 0:
        if externalContainerName(ordinal,
            containerOrdinal).len > 0:
          # Container of another family (#581): no induction
          # hypothesis follows the field.
          continue
        if not containerIhTermOk(ctx, branchArgs[methodArg], mapping
            .runtimeIndexedFamilyContainerPayloadKinds[ordinal][
              containerOrdinal], expectedFieldVar, r.name,
            containerPayloadChainOf(mapping, ordinal,
              containerOrdinal),
            containerPayloadHoTeleOf(mapping, ordinal,
              containerOrdinal).len,
            containerPayloadWrapperNamesOf(unsafeAddr mapping, ordinal,
              containerOrdinal)):
          raise newException(CgUnsupported,
            "runtimeIndexedFamily nested container induction " &
            "hypothesis must map the family eliminator over the field")
        inc methodArg
        continue
      let childIndex = recursivePositions.find(fieldPosition)
      if childIndex >= 0:
        var recHead = branchArgs[methodArg]
        var recArgs: seq[Term] = @[]
        while not recHead.isNil and recHead.kind == tApp:
          recArgs.add(recHead.arg)
          recHead = recHead.fn
        recArgs.reverse()
        if recHead.isNil or recHead.kind != tR or
            recHead.refId notin ctx.refs or
            ctx.refs[recHead.refId].kind != cgkElim or
            ctx.refs[recHead.refId].name != r.name or
            recArgs.len != expectedNargs or recArgs[^1].isNil or
            recArgs[^1].kind != tV or recArgs[^1].idx != expectedFieldVar:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily induction hypothesis must fold its child")
        let recursiveIndex = mapping
          .runtimeIndexedFamilyRecursiveArgumentIndices[ordinal][childIndex]
        let recursiveIndexArgPosition = recArgs.len - 2
        for argPos in 0 ..< recArgs.len - 1:
          if mapping.runtimeIndexedFamilyHasIndex and
              argPos == recursiveIndexArgPosition:
            # A literal child index (zero/true/false) matches the
            # IH's index term directly; the fold validates the
            # child against that literal descriptor index.
            if not matchesIndexTerm(ctx, recArgs[argPos], recursiveIndex,
                branch.ctorArity):
              raise newException(CgUnsupported,
                "runtimeIndexedFamily induction hypothesis uses the wrong descriptor-derived child index")
            continue
          # The penultimate argument is the index only for an
          # indexed family; an unindexed family's penultimate
          # argument is its last method (#867).
          let expectedVar = if mapping.runtimeIndexedFamilyHasIndex and
              argPos == recArgs.len - 2: 2
            else: branch.ctorArity + recArgs.len - 2 - argPos
          if recArgs[argPos].isNil or recArgs[argPos].kind != tV or
              recArgs[argPos].idx != expectedVar:
            raise newException(CgUnsupported,
              "runtimeIndexedFamily induction hypothesis must reuse its motive, methods, and indices")
        inc methodArg
    methodArities[ordinal] = expectedMethodArity
  if seen.anyIt(not it):
    raise newException(CgUnsupported,
      "runtimeIndexedFamily eliminator is missing a constructor case")

  var methods = newSeq[Term](constructorCount)
  for ordinal in 0 ..< constructorCount:
    let methodTerm = appArgs[ordinal + 1 + parameterCount]
    methods[ordinal] = methodTerm
    checkMethodBinderDoms(ctx, methodTerm, methodArities[ordinal],
      "runtimeIndexedFamily methods must bind each field and induction hypothesis")

  let valueSym = genSym(nskLet, "indexedFamilyElimValue")
  let foldSym = genSym(nskProc, "indexedFamilyElimFold")
  let nodeSym = genSym(nskParam, "indexedFamilyElimNode")
  let expectedSym = genSym(nskParam, "indexedFamilyElimExpectedIndex")
  let fixedIndices = newTree(nnkBracket, mapping.runtimeIndexedFamilyFixedIndices.mapIt(
      newLit(it)))
  var childCountsValues: seq[int] = @[]
  for positions in mapping.runtimeIndexedFamilyRecursiveArgumentPositions:
    childCountsValues.add(positions.len)
  let childCounts = newTree(nnkBracket, childCountsValues.mapIt(newLit(it)))
  var hoNodeType = copyNimTree(mapping.nimType)
  var hoParameterCarriers: seq[NimNode] = @[]
  if parameterCount > 0:
    var parameterCarriers: seq[NimNode] = @[]
    for parameterIndex in 0 ..< parameterCount:
      let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
        typeVars = ctx.reprTypeVarsAtEnv(env))
      parameterCarriers.add(nimReprType(parameterRt))
    hoParameterCarriers = parameterCarriers
    hoNodeType = substIndexedFamilyParameters(hoNodeType,
      parameterCarriers)
  let hoNativeBool = ctx.hasNativeBoolMapping
  let hoReprProcs = ctx.reprProcs
  proc hoIndexCode(nativeBool: bool,
      reprProcs: typeof(ctx.reprProcs), node: NimNode,
      expr: RuntimeNatIndexExpr, fieldPosition: int,
      teleSyms: seq[NimNode], teleIsBool: seq[bool],
      ordinal = -1): NimNode =
    case expr.kind
    of rnieLiteral:
      newLit(expr.literal)
    of rnieArgument:
      if expr.argumentPosition < fieldPosition:
        newCall(bindSym"runtimeIndexedFamilyNatArgument", node,
          newLit(expr.argumentPosition))
      else:
        let teleIx = expr.argumentPosition - fieldPosition
        if teleIx < 0 or teleIx >= teleSyms.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order index descriptor " &
            "is inconsistent")
        if teleIsBool[teleIx]:
          if nativeBool: newCall(ident"ord", copyNimTree(teleSyms[teleIx]))
          else: newCall(bindSym"runtimeBoolIndexValue",
            copyNimTree(teleSyms[teleIx]))
        else:
          newCall(bindSym"natIndexAdd", copyNimTree(teleSyms[teleIx]),
            newLit(0))
    of rniePayloadArgument:
      # Payload leaf (#581): a compound telescope binder reads
      # its invocation argument carrier (`length xs`); otherwise
      # read the stored payload field of constructor `ordinal`,
      # which must precede the field whose index is evaluated.
      if expr.argumentPosition >= fieldPosition:
        let teleIx = expr.argumentPosition - fieldPosition
        if teleIx < 0 or teleIx >= teleSyms.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order payload-typed index argument " &
            "is not a telescope argument")
        return copyNimTree(teleSyms[teleIx])
      if ordinal < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order payload-typed index argument is not an " &
          "earlier constructor payload field")
      let fieldIndex = mapping
        .runtimeIndexedFamilyPayloadArgumentPositions[ordinal]
        .find(expr.argumentPosition)
      if fieldIndex < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order payload-typed index argument is not a " &
          "stored payload field")
      var payload = newCall(bindSym"runtimeIndexedFamilyPayload", node)
      for _ in 0 ..< ordinal:
        payload = newDotExpr(payload, ident"b")
      if ordinal < mapping.runtimeIndexedFamilyConstructorNames.len - 1:
        payload = newDotExpr(payload, ident"a")
      newDotExpr(payload, ident("field" & $fieldIndex))
    of rnieSuc, rnieNot:
      if expr.operand.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order index descriptor " &
          "is incomplete")
      let operand = hoIndexCode(nativeBool, reprProcs, node,
        expr.operand[], fieldPosition, teleSyms, teleIsBool, ordinal)
      if expr.kind == rnieSuc:
        newCall(bindSym"natIndexSucc", operand)
      else:
        newCall(bindSym"boolIndexNot", operand)
    of rnieAdd, rnieMul, rnieMin:
      if expr.left.isNil or expr.right.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order index descriptor " &
          "is incomplete")
      let left = hoIndexCode(nativeBool, reprProcs, node, expr.left[],
        fieldPosition, teleSyms, teleIsBool, ordinal)
      let right = hoIndexCode(nativeBool, reprProcs, node, expr.right[],
        fieldPosition, teleSyms, teleIsBool, ordinal)
      if expr.kind == rnieAdd:
        newCall(bindSym"natIndexAdd", left, right)
      elif expr.kind == rnieMul:
        newCall(bindSym"natIndexMul", left, right)
      else:
        newCall(bindSym"natIndexMin", left, right)
    of rnieIf:
      if expr.condition.isNil or expr.thenIndex.isNil or
          expr.elseIndex.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order index descriptor " &
          "is incomplete")
      newCall(bindSym"natIndexCond",
        hoIndexCode(nativeBool, reprProcs, node, expr.condition[],
          fieldPosition, teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.thenIndex[],
          fieldPosition, teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.elseIndex[],
          fieldPosition, teleSyms, teleIsBool, ordinal))
    of rnieCall:
      if expr.calleeRefId notin reprProcs:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order defined-function index " &
          "has no compiled representation proc")
      if reprProcs[expr.calleeRefId].bodyOnlyGeneric:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order defined-function index " &
          "callee has a type parameter mentioned only in its body, " &
          "which an index descriptor cannot instantiate")
      var call = newCall(ident(reprProcs[expr.calleeRefId].name))
      for i, arg in expr.callArgs:
        if arg.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order index descriptor " &
            "is incomplete")
        call.add(definedIndexCallArgCode(nativeBool,
          i < expr.callArgIsBool.len and expr.callArgIsBool[i],
          hoIndexCode(nativeBool, reprProcs, node, arg[], fieldPosition,
            teleSyms, teleIsBool, ordinal)))
      definedIndexCallResultCode(nativeBool, expr.callResultIsBool,
        call, expr.callResultIsPayload)
    of rnieConstructor:
      var argCodes: seq[NimNode] = @[]
      for arg in expr.ctorArgs:
        if arg.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily higher-order index descriptor " &
            "is incomplete")
        argCodes.add(hoIndexCode(nativeBool, reprProcs, node, arg[],
          fieldPosition, teleSyms, teleIsBool, ordinal))
      let built = descriptorConstructorCode(expr, argCodes,
        nativeBool)
      if built.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order constructor payload " &
          "index is unsupported")
      built
    of rniePlaceholder:
      ident(expr.placeholderName)
    of rnieElim:
      if expr.elimZero.isNil or
          (expr.elimHead != "eqElim" and
            (expr.elimStep.isNil or expr.elimScrut.isNil)):
        raise newException(CgUnsupported,
          "runtimeIndexedFamily higher-order index descriptor " &
          "is incomplete")
      let zero = hoIndexCode(nativeBool, reprProcs, node,
        expr.elimZero[], fieldPosition, teleSyms, teleIsBool,
        ordinal)
      if expr.elimHead == "eqElim": return zero
      descriptorElimCode(expr, zero,
        hoIndexCode(nativeBool, reprProcs, node, expr.elimStep[],
          fieldPosition, teleSyms, teleIsBool, ordinal),
        hoIndexCode(nativeBool, reprProcs, node, expr.elimScrut[],
          fieldPosition, teleSyms, teleIsBool, ordinal))
  var foldBody = newStmtList(newCall(
    bindSym"validateRuntimeIndexedFamilyValueShallow", nodeSym,
    expectedSym, fixedIndices, childCounts))
  var dispatch = newNimNode(nnkCaseStmt)
  dispatch.add(newCall(bindSym"runtimeIndexedFamilyConstructor", nodeSym))
  for ordinal in 0 ..< constructorCount:
    let payloadPositions =
      mapping.runtimeIndexedFamilyPayloadArgumentPositions[ordinal]
    let recursivePositions =
      mapping.runtimeIndexedFamilyRecursiveArgumentPositions[ordinal]
    var branch = newStmtList()
    var methodArgs: seq[NimNode] = @[]
    # Payload accessor returns by reference; reading fields
    # through it avoids copying the whole Layout (seq fields
    # included) into a let per fold node (Gate 4, #581).
    let payload = newCall(bindSym"runtimeIndexedFamilyPayload", nodeSym)
    for position in 0 ..< mapping.runtimeIndexedFamilyArgumentCounts[ordinal]:
      var fieldSym = genSym(nskLet, "indexedFamilyElimField")
      if ordinal < mapping
            .runtimeIndexedFamilyErasedArgumentPositions.len and
          position in mapping
            .runtimeIndexedFamilyErasedArgumentPositions[ordinal]:
        # Erased field (#581): dummy binding, as in the group
        # fold; never read relevantly (quantity-0 binder).
        branch.add(newLetStmt(fieldSym, newLit(0)))
      elif position == mapping.runtimeIndexedFamilyIndexArgumentPositions[ordinal]:
        let storedIndex = newCall(bindSym"runtimeIndexedFamilyIndex",
          nodeSym)
        branch.add(newLetStmt(fieldSym,
          if mapping.runtimeIndexedFamilyIndexIsBool:
            ctx.indexToBoolCode(storedIndex)
          else:
            storedIndex))
      elif position in mapping.runtimeIndexedFamilyNatArgumentPositions[ordinal]:
        let storedArgument = newCall(
          bindSym"runtimeIndexedFamilyNatArgument", nodeSym,
          newLit(position))
        branch.add(newLetStmt(fieldSym,
          if position in
              mapping.runtimeIndexedFamilyBoolArgumentPositions[ordinal]:
            ctx.indexToBoolCode(storedArgument)
          else:
            storedArgument))
      else:
        let childOrdinal = recursivePositions.find(position)
        if childOrdinal >= 0:
          let childResult = genSym(nskLet, "indexedFamilyElimChildResult")
          branch.add(newLetStmt(fieldSym,
            newCall(bindSym"runtimeIndexedFamilyChild", nodeSym,
              newLit(childOrdinal))))
          let expectedChildIndex = newCall(
            bindSym"runtimeIndexedFamilyChildExpectedIndex", nodeSym,
            newLit(childOrdinal))
          branch.add(newLetStmt(childResult,
            newCall(foldSym, fieldSym, expectedChildIndex)))
          methodArgs.add(fieldSym)
          methodArgs.add(childResult)
          continue
        let payloadOrdinal = payloadPositions.find(position)
        if payloadOrdinal < 0:
          return nil
        var fieldValue = copyNimTree(payload)
        for _ in 0 ..< ordinal:
          fieldValue = newDotExpr(fieldValue, ident"b")
        if ordinal < constructorCount - 1:
          fieldValue = newDotExpr(fieldValue, ident"a")
        fieldValue = newDotExpr(fieldValue, ident("field" & $payloadOrdinal))
        let hoOrdinal = hoArgumentPositions(ordinal).find(position)
        if hoOrdinal >= 0:
          let storedSym = genSym(nskLet, "indexedFamilyHoStored")
          branch.add(newLetStmt(storedSym, fieldValue))
          let teleIsBool = mapping
            .runtimeIndexedFamilyHoPayloadTeleIsBool[ordinal][hoOrdinal]
          let teleDomains = hoTeleDomainsOf(mapping, ordinal,
            hoOrdinal)
          let teleCarriers = hoTeleCarriersOf(mapping, ordinal,
            hoOrdinal).mapIt(
              if hoParameterCarriers.len > 0:
                substIndexedFamilyParameters(it,
                  hoParameterCarriers)
              else: it)
          if hoTargetTag(ordinal, hoOrdinal) < 0:
            # Non-recursive higher-order payload (#581): no
            # induction hypothesis; the field presents as a
            # validating closure (scalar/external target) or,
            # for a parameter target, as-is with a nil check
            # -- the produced member value validates where
            # the instantiation is walked (the wrapper chain
            # reconstruct/IH), not in this standalone fold.
            let hoTag = hoTargetTag(ordinal, hoOrdinal)
            let targetName = hoPayloadTargetNameOf(
              unsafeAddr mapping, ordinal, hoOrdinal)
            case hoTag
            of hoPayloadTargetParameter:
              let parameterIndex = mapping
                .runtimeIndexedFamilyParameterNames.find(targetName)
              if parameterIndex < 0 or
                  parameterIndex >= hoParameterCarriers.len:
                raise newException(CgUnsupported,
                  "runtimeIndexedFamily parameter higher-order " &
                  "payload target is not a family parameter")
              branch.add(hoPayloadNilCheckCode(storedSym))
              branch.add(newLetStmt(fieldSym, storedSym))
              ctx.registerBinderReprType(fieldSym,
                hoBinderReprType(teleDomains, teleCarriers,
                  teleIsBool, hoNativeBool,
                  ReprType(kind: repOpaque, hostType:
                    copyNimTree(
                      hoParameterCarriers[parameterIndex]))))
            of hoPayloadTargetScalar:
              let resultType = if targetName == "Bool" and
                  hoNativeBool: ident"bool" else: ident"int"
              branch.add(newLetStmt(fieldSym,
                hoPayloadPresentClosureCode(storedSym, teleIsBool,
                  teleDomains, hoNativeBool, resultType,
                  proc(produced: NimNode,
                      teleSyms: seq[NimNode]): NimNode =
                    hoScalarResultCheckCode(targetName, produced,
                      hoNativeBool),
                  teleCarriers)))
              ctx.registerBinderReprType(fieldSym,
                hoBinderReprType(teleDomains, teleCarriers,
                  teleIsBool, hoNativeBool,
                  ReprType(kind: if targetName == "Bool" and
                      hoNativeBool: repBool else: repInt)))
            of hoPayloadTargetExternal:
              var externalNodeType: NimNode = nil
              for _, candidate in ctx.reps.pairs:
                if candidate.eponymName == targetName and
                    candidate.isRuntimeIndexedFamily and
                    not candidate.isRuntimeIndexedFamilyGroup and
                    candidate
                      .runtimeIndexedFamilyParameterCount == 0:
                  externalNodeType = copyNimTree(candidate.nimType)
                  break
              if externalNodeType.isNil:
                raise newException(CgUnsupported,
                  "runtimeIndexedFamily external higher-order " &
                  "payload target `" & targetName & "` is not a " &
                  "standalone unparameterized family")
              let indexExpr = mapping
                .runtimeIndexedFamilyHoPayloadIndices[ordinal][
                  hoOrdinal]
              let ctxPtr = unsafeAddr ctx
              branch.add(newLetStmt(fieldSym,
                hoPayloadPresentClosureCode(storedSym, teleIsBool,
                  teleDomains, hoNativeBool,
                  copyNimTree(externalNodeType),
                  proc(produced: NimNode,
                      teleSyms: seq[NimNode]): NimNode =
                    let expectedCode = hoIndexCode(hoNativeBool,
                      hoReprProcs, nodeSym, indexExpr, position,
                      teleSyms, teleIsBool, ordinal)
                    let validation =
                      externalContainerLeafValidatorCode(ctxPtr[],
                        targetName, produced, expectedCode)
                    if validation.isNil:
                      raise newException(CgUnsupported,
                        "runtimeIndexedFamily external " &
                        "higher-order payload target cannot be " &
                        "validated")
                    validation,
                  teleCarriers,
                  castProduced = externalNodeType)))
              ctx.registerBinderReprType(fieldSym,
                hoBinderReprType(teleDomains, teleCarriers,
                  teleIsBool, hoNativeBool,
                  ReprType(kind: repIndexedNat,
                    hostType: copyNimTree(externalNodeType))))
            else:
              raise newException(CgUnsupported,
                "runtimeIndexedFamily higher-order payload " &
                "target tag is unknown")
            methodArgs.add(fieldSym)
            continue
          proc hoTeleChecks(teleSyms: seq[NimNode]): NimNode =
            result = newStmtList()
            for teleIx, desc in teleDomains:
              if teleDomainIsScalar(desc): continue
              var lengthCodes: seq[NimNode] = @[]
              for lenExpr in desc.vecLengths:
                lengthCodes.add(
                  if lenExpr.kind == rnieLiteral and
                      lenExpr.literal < 0: nil
                  else: hoIndexCode(hoNativeBool, hoReprProcs,
                    nodeSym, lenExpr, position, teleSyms,
                    teleIsBool, ordinal))
              result.add(teleDomainCheckCode(desc,
                teleSyms[teleIx], hoNativeBool, lengthCodes))
          proc hoClosure(resultType: NimNode,
              body: proc(teleSyms: seq[NimNode]): NimNode): NimNode =
            var teleSyms: seq[NimNode] = @[]
            var formal = newNimNode(nnkFormalParams)
            formal.add(resultType)
            for teleIx, isBool in teleIsBool:
              let teleSym = genSym(nskParam, "indexedFamilyHoArg" & $teleIx)
              teleSyms.add(teleSym)
              formal.add(newIdentDefs(teleSym,
                hoTeleCarrierAt(teleCarriers, teleIsBool, teleIx,
                  hoNativeBool),
                newEmptyNode()))
            newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
              newEmptyNode(), formal, newTree(nnkPragma, ident"closure"),
              newEmptyNode(), body(teleSyms))
          proc producedNode(teleSyms: seq[NimNode]): NimNode =
            var call = newCall(copyNimTree(storedSym))
            for teleSym in teleSyms: call.add(copyNimTree(teleSym))
            newTree(nnkCast, copyNimTree(hoNodeType), call)
          let fieldClosure = hoClosure(copyNimTree(hoNodeType),
            proc(teleSyms: seq[NimNode]): NimNode =
              let producedSym = genSym(nskLet, "indexedFamilyHoProduced")
              let expectedCode = hoIndexCode(hoNativeBool, hoReprProcs,
                nodeSym, mapping.runtimeIndexedFamilyHoPayloadIndices[
                  ordinal][hoOrdinal],
                position, teleSyms, teleIsBool, ordinal)
              newStmtList(hoTeleChecks(teleSyms),
                newLetStmt(producedSym, producedNode(teleSyms)),
                newTree(nnkIfStmt, newTree(nnkElifBranch,
                  newTree(nnkInfix, ident"or",
                    newCall(ident"isNil", producedSym),
                    newTree(nnkInfix, ident"!=",
                      newCall(bindSym"runtimeIndexedFamilyIndex",
                        producedSym),
                      expectedCode)),
                  newStmtList(newTree(nnkRaiseStmt,
                    newCall(bindSym"newException", ident"ValueError",
                      newLit("runtime indexed-family higher-order " &
                        "payload produced a node of the wrong index")))))),
                producedSym))
          branch.add(newLetStmt(fieldSym, fieldClosure))
          ctx.registerBinderReprType(fieldSym,
            hoBinderReprType(teleDomains, teleCarriers, teleIsBool,
              hoNativeBool, ReprType(kind: repIndexedNat,
                hostType: copyNimTree(hoNodeType))))
          # Flattened IH ABI, as in the group fold: the telescope
          # and a function-valued motive result's domains form one
          # closure parameter list (#581).
          var ihDoms: seq[ReprType] = @[]
          var ihCod = resultRt
          while ihCod.kind == repFunc:
            ihDoms.add(ihCod.funcDom[])
            ihCod = ihCod.funcCod[]
          var ihRestSyms: seq[NimNode] = @[]
          var ihFormal = newNimNode(nnkFormalParams)
          ihFormal.add(nimReprType(ihCod))
          var ihTeleSyms: seq[NimNode] = @[]
          for teleIx, isBool in teleIsBool:
            let teleSym = genSym(nskParam, "indexedFamilyHoArg" & $teleIx)
            ihTeleSyms.add(teleSym)
            ihFormal.add(newIdentDefs(teleSym,
              hoTeleCarrierAt(teleCarriers, teleIsBool, teleIx,
                hoNativeBool),
              newEmptyNode()))
          for dom in ihDoms:
            let restSym = genSym(nskParam, "indexedFamilyHoRest")
            ihRestSyms.add(restSym)
            ihFormal.add(newIdentDefs(restSym, nimReprType(dom),
              newEmptyNode()))
          var ihBody = newCall(foldSym, producedNode(ihTeleSyms),
            hoIndexCode(hoNativeBool, hoReprProcs, nodeSym, mapping
              .runtimeIndexedFamilyHoPayloadIndices[ordinal][hoOrdinal],
              position, ihTeleSyms, teleIsBool, ordinal))
          if ihRestSyms.len > 0:
            var applied = newCall(ihBody)
            for restSym in ihRestSyms: applied.add(restSym)
            ihBody = applied
          let ihClosure = newTree(nnkLambda, newEmptyNode(),
            newEmptyNode(), newEmptyNode(), ihFormal,
            newTree(nnkPragma, ident"closure"), newEmptyNode(),
            newStmtList(hoTeleChecks(ihTeleSyms), ihBody))
          let ihSym = genSym(nskLet, "indexedFamilyHoIh")
          branch.add(newLetStmt(ihSym, ihClosure))
          ctx.registerBinderReprType(ihSym,
            hoBinderReprType(teleDomains, teleCarriers, teleIsBool,
              hoNativeBool, resultRt))
          methodArgs.add(fieldSym)
          methodArgs.add(ihSym)
          continue
        let containerOrdinal = containerArgumentPositions(ordinal)
          .find(position)
        if containerOrdinal >= 0:
          # Nested container field (#581): reconstruct the
          # checked container from erased storage; the IH folds
          # each element at the descriptor expected index,
          # validating index eagerly before the method consumes
          # the field.
          let storedSym = genSym(nskLet, "indexedFamilyContainerStored")
          branch.add(newLetStmt(storedSym, fieldValue))
          let containerKind = mapping
            .runtimeIndexedFamilyContainerPayloadKinds[ordinal][
              containerOrdinal]
          let chain = containerPayloadChainOf(mapping, ordinal,
            containerOrdinal)
          let chainOtherKinds = containerPayloadChainOtherKindsOf(
            mapping, ordinal, containerOrdinal)
          let hoTele = containerPayloadHoTeleOf(mapping, ordinal,
            containerOrdinal)
          let hoTeleDomains = containerHoTeleDomainsOf(mapping,
            ordinal, containerOrdinal)
          let hoTeleCarriers = containerHoTeleCarriersOf(mapping,
            ordinal, containerOrdinal).mapIt(
              if hoParameterCarriers.len > 0:
                substIndexedFamilyParameters(it,
                  hoParameterCarriers)
              else: it)
          let otherKind = mapping
            .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
              ordinal][containerOrdinal]
          let effChain = if chain.len > 0: chain
            else: @[containerKind]
          let effOtherKinds = if chain.len > 0: chainOtherKinds
            else: @[otherKind]
          let externalName = externalContainerName(ordinal,
            containerOrdinal)
          if externalName.len > 0:
            # Container of another family (#581): present the
            # checked container at the other family's node
            # type, validating each leaf eagerly at the
            # descriptor element index before the method
            # consumes the field. No induction hypothesis.
            if hoTele.len > 0 or containerChainHasWrapper(chain):
              raise newException(CgUnsupported,
                "runtimeIndexedFamily container-of-other-family " &
                "field `" & externalName & "` has a higher-order " &
                "leaf or wrapper layer, which does not admit yet")
            var famNodeType: NimNode
            for _, candidate in ctx.reps.pairs:
              if candidate.eponymName == externalName and
                  candidate.isRuntimeIndexedFamily and
                  not candidate.isRuntimeIndexedFamilyGroup and
                  candidate.runtimeIndexedFamilyParameterCount == 0:
                famNodeType = copyNimTree(candidate.nimType)
                break
            if famNodeType.isNil:
              raise newException(CgUnsupported,
                "runtimeIndexedFamily container-of-other-family " &
                "target `" & externalName & "` is not declared " &
                "as a standalone unparameterized family")
            var teleSyms: seq[NimNode] = @[]
            var teleIsBool: seq[bool] = @[]
            if chain.len <= 1 and
                containerKind == containerPayloadSigmaSecond:
              teleSyms.add(newTree(nnkBracketExpr,
                copyNimTree(storedSym), newLit(0)))
              teleIsBool.add(otherKind == 1)
            let expectedCode = hoIndexCode(hoNativeBool,
              hoReprProcs, nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadIndices[
                  ordinal][containerOrdinal], position, teleSyms,
              teleIsBool, ordinal)
            if ctx.externalContainerLeafValidatorCode(
                externalName, ident"eponymExternalLeafDummy",
                copyNimTree(expectedCode)).isNil:
              raise newException(CgUnsupported,
                "runtimeIndexedFamily container-of-other-family " &
                "target `" & externalName & "` cannot be " &
                "validated at this fold")
            if effChain[0] in {containerPayloadSigmaSecond,
                containerPayloadSigmaFirst} and
                effOtherKinds[0] < 0:
              let surface = mapping
                .runtimeIndexedFamilyPayloadEponymTypes[ordinal][
                  payloadOrdinal]
              if not surface.isNil and
                  surface.kind in {nnkCall, nnkBracketExpr} and
                  surface.len == 3:
                let memberFirst = effChain[0] ==
                  containerPayloadSigmaFirst
                var otherAst = surface[if memberFirst: 2 else: 1]
                if otherAst.kind == nnkExprColonExpr and
                    otherAst.len == 2:
                  otherAst = otherAst[1]
                let otherCheck = ctx.indexedPayloadScalarCheck(
                  otherAst, newTree(nnkBracketExpr,
                    copyNimTree(storedSym),
                    newLit(if memberFirst: 1 else: 0)))
                if not otherCheck.isNil: branch.add(otherCheck)
            elif effChain[0] in {containerPayloadSigmaSecond,
                containerPayloadSigmaFirst} and
                effOtherKinds[0] >= 0:
              branch.add(newTree(nnkDiscardStmt,
                containerOtherCanonicalCode(effOtherKinds[0],
                  hoNativeBool, newTree(nnkBracketExpr,
                    copyNimTree(storedSym),
                    newLit(if effChain[0] ==
                        containerPayloadSigmaFirst: 1 else: 0)))))
            let chainVecLengths =
              containerPayloadChainVecLengthsOf(mapping, ordinal,
                containerOrdinal)
            let ctxPtr = unsafeAddr ctx
            branch.add(containerPayloadValidateChainCode(
              effChain, effOtherKinds, storedSym, hoNativeBool,
              proc(layer: int): NimNode =
                if layer < chainVecLengths.len:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    chainVecLengths[layer], position, @[], @[],
                    ordinal)
                elif containerKind == containerPayloadVec:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    mapping
                      .runtimeIndexedFamilyContainerPayloadVecLengths[
                        ordinal][containerOrdinal], position, @[],
                    @[], ordinal)
                else: nil,
              proc(elem: NimNode): NimNode =
                ctxPtr[].externalContainerLeafValidatorCode(
                  externalName, elem, copyNimTree(expectedCode)),
              nodeType = famNodeType))
            branch.add(newLetStmt(fieldSym,
              if chain.len > 1:
                containerPayloadReconstructChainCode(effChain,
                  effOtherKinds, storedSym, famNodeType,
                  hoNativeBool)
              else:
                containerPayloadReconstructCode(containerKind,
                  storedSym, famNodeType)))
            methodArgs.add(fieldSym)
            continue
          proc containerExpected(teleSyms: seq[NimNode]): NimNode =
            ## Expected leaf index for one higher-order
            ## invocation (#581): deep chains read the Sigma and
            ## telescope placeholders bound around the call;
            ## one-level leaves read the Sigma other component
            ## and invocation arguments as telescope leaves.
            if chain.len > 1:
              hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                mapping
                  .runtimeIndexedFamilyContainerPayloadIndices[
                    ordinal][containerOrdinal], position, @[], @[],
                ordinal)
            else:
              var syms: seq[NimNode] = @[]
              var kinds: seq[bool] = @[]
              if containerKind == containerPayloadSigmaSecond:
                syms.add(newTree(nnkBracketExpr,
                  copyNimTree(storedSym), newLit(0)))
                kinds.add(otherKind == 1)
              syms.add(teleSyms)
              kinds.add(hoTele)
              hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                mapping
                  .runtimeIndexedFamilyContainerPayloadIndices[
                    ordinal][containerOrdinal], position, syms,
                kinds, ordinal)
          proc containerTeleChecks(
              teleSyms: seq[NimNode]): NimNode =
            ## Invocation-time compound telescope validation
            ## (#581) for a container-of-HO leaf.
            result = newStmtList()
            if hoTeleDomains.allIt(teleDomainIsScalar(it)):
              return result
            for teleIx, desc in hoTeleDomains:
              if teleDomainIsScalar(desc): continue
              var lengthCodes: seq[NimNode] = @[]
              for lengthExpr in desc.vecLengths:
                if lengthExpr.kind == rnieLiteral and lengthExpr.literal < 0:
                  lengthCodes.add(nil)
                elif chain.len > 1:
                  lengthCodes.add(hoIndexCode(hoNativeBool,
                    hoReprProcs, nodeSym, lengthExpr, position,
                    @[], @[], ordinal))
                else:
                  var syms: seq[NimNode] = @[]
                  var kinds: seq[bool] = @[]
                  if containerKind ==
                      containerPayloadSigmaSecond:
                    syms.add(newTree(nnkBracketExpr,
                      copyNimTree(storedSym), newLit(0)))
                    kinds.add(otherKind == 1)
                  syms.add(teleSyms)
                  kinds.add(hoTele)
                  lengthCodes.add(hoIndexCode(hoNativeBool,
                    hoReprProcs, nodeSym, lengthExpr, position,
                    syms, kinds, ordinal))
              result.add(teleDomainCheckCode(desc,
                copyNimTree(teleSyms[teleIx]), hoNativeBool,
                lengthCodes))
          if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
            let chainVecLengths =
              containerPayloadChainVecLengthsOf(mapping, ordinal,
                containerOrdinal)
            let ctxPtr = unsafeAddr ctx
            branch.add(containerPayloadValidateChainCode(effChain,
              effOtherKinds, storedSym, hoNativeBool,
              proc(layer: int): NimNode =
                if layer < chainVecLengths.len:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    chainVecLengths[layer], position, @[], @[],
                    ordinal)
                elif containerKind == containerPayloadVec:
                  hoIndexCode(hoNativeBool, hoReprProcs, nodeSym,
                    mapping
                      .runtimeIndexedFamilyContainerPayloadVecLengths[
                        ordinal][containerOrdinal], position, @[],
                    @[], ordinal)
                else: nil,
              proc(elem: NimNode): NimNode =
                newTree(nnkDiscardStmt, elem),
              hoTele,
              containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                containerOrdinal, unsafeAddr ctx.reps),
              hoNodeType, hoTeleCarriers,
              validateWrapperPayload = proc(info: WrapperLayerInfo,
                  node: NimNode, ctorIndex: int): NimNode =
                wrapperPayloadValidationCode(ctxPtr, info,
                  node, ctorIndex)))
          let ctxPtr = unsafeAddr ctx
          branch.add(newLetStmt(fieldSym,
            if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
              containerPayloadReconstructChainCode(effChain,
                effOtherKinds, storedSym, hoNodeType,
                hoNativeBool, hoTele,
                proc(produced: NimNode,
                    teleSyms: seq[NimNode]): NimNode =
                  let producedSym = genSym(nskLet,
                    "indexedFamilyContainerHoProduced")
                  var body = newStmtList()
                  if chain.len > 1:
                    body.add(containerHoTeleBindings(hoTele,
                      teleSyms, hoNativeBool, hoTeleDomains))
                  body.add(containerTeleChecks(teleSyms))
                  body.add(newLetStmt(producedSym, produced))
                  body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
                    newTree(nnkInfix, ident"or",
                      newCall(ident"isNil", producedSym),
                      newTree(nnkInfix, ident"or",
                        newTree(nnkInfix, ident"!=",
                          newCall(
                            bindSym"runtimeIndexedFamilyFamilyTag",
                            producedSym),
                          newLit(mapping
                            .runtimeIndexedFamilyContainerPayloadFamilies[
                              ordinal][containerOrdinal])),
                        newTree(nnkInfix, ident"!=",
                          newCall(bindSym"runtimeIndexedFamilyIndex",
                            producedSym),
                          containerExpected(teleSyms)))),
                    newStmtList(newTree(nnkRaiseStmt,
                      newCall(bindSym"newException", ident"ValueError",
                        newLit("runtime indexed-family nested " &
                          "container higher-order payload produced " &
                          "a node of the wrong index")))))))
                  body.add(producedSym)
                  body,
                containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                  containerOrdinal, unsafeAddr ctx.reps),
                hoTeleCarriers,
                wrapWrapperHo = proc(info: WrapperLayerInfo,
                    node: NimNode, ctorIndex, fieldIndex: int,
                    field: NimNode): NimNode =
                  wrapperExternalHoPresentCode(ctxPtr, info,
                    node, ctorIndex, fieldIndex, field))
            else:
              containerPayloadReconstructCode(containerKind,
                storedSym, hoNodeType)))
          var teleSyms: seq[NimNode] = @[]
          var teleIsBool: seq[bool] = @[]
          if chain.len <= 1 and
              containerKind == containerPayloadSigmaSecond:
            teleSyms.add(newTree(nnkBracketExpr, copyNimTree(storedSym),
              newLit(0)))
            teleIsBool.add(otherKind == 1)
          let expectedCode = if hoTele.len > 0: newLit(0)
            else: hoIndexCode(hoNativeBool, hoReprProcs,
              nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadIndices[ordinal][
                  containerOrdinal], position, teleSyms, teleIsBool,
                ordinal)
          if chain.len <= 1 and containerKind == containerPayloadVec and
              hoTele.len == 0:
            let lengthCode = hoIndexCode(hoNativeBool, hoReprProcs,
              nodeSym, mapping
                .runtimeIndexedFamilyContainerPayloadVecLengths[
                  ordinal][containerOrdinal], position, @[], @[], ordinal)
            branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
              newTree(nnkInfix, ident"!=",
                newDotExpr(copyNimTree(fieldSym), ident"len"),
                lengthCode),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(bindSym"newException", ident"ValueError",
                  newLit("runtime indexed-family nested container " &
                    "Vec payload length does not match its index")))))))
          let ihSym = genSym(nskLet, "indexedFamilyContainerIh")
          branch.add(newLetStmt(ihSym,
            if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
              containerPayloadIhChainCode(effChain, effOtherKinds,
                fieldSym, hoNodeType, nimReprType(resultRt),
                hoNativeBool,
                proc(elem: NimNode): NimNode =
                  newCall(foldSym, elem, copyNimTree(expectedCode)),
                hoTele,
                proc(elem: NimNode,
                    teleSyms: seq[NimNode]): NimNode =
                  var call = newCall(copyNimTree(elem))
                  for teleSym in teleSyms:
                    call.add(copyNimTree(teleSym))
                  var body = newStmtList()
                  if chain.len > 1:
                    body.add(containerHoTeleBindings(hoTele,
                      teleSyms, hoNativeBool, hoTeleDomains))
                  body.add(containerTeleChecks(teleSyms))
                  body.add(newCall(foldSym, call,
                    containerExpected(teleSyms)))
                  body,
                containerPayloadWrapperInfosTable(unsafeAddr mapping, ordinal,
                  containerOrdinal, unsafeAddr ctx.reps),
                hoTeleCarriers)
            else:
              containerPayloadIhCode(containerKind, fieldSym,
                hoNodeType, nimReprType(resultRt),
                proc(elem: NimNode): NimNode =
                  newCall(foldSym, elem, copyNimTree(expectedCode)))))
          methodArgs.add(fieldSym)
          methodArgs.add(ihSym)
          continue
        branch.add(newLetStmt(fieldSym, fieldValue))
      methodArgs.add(fieldSym)
    var methodBody = methods[ordinal]
    for _ in 0 ..< methodArities[ordinal]:
      methodBody = methodBody.scope.bdy
    var bodyEnv: seq[NimNode] = @[]
    for arg in methodArgs.reversed:
      bodyEnv.add(arg)
    bodyEnv.add(env)
    # The method body is in the motive result's position (#867): a
    # callback motive's lambda compiles through the func-value path
    # under the result descriptor, and data constructions select
    # their shape from it.
    let savedExpected = ctx.expectedRepr
    let savedHasExpected = ctx.hasExpectedRepr
    ctx.expectedRepr = resultRt
    ctx.hasExpectedRepr = true
    let methodCode = if resultRt.kind == repFunc:
        # Force the closure convention: a capture-free base branch
        # would otherwise infer nimcall and clash with a capturing
        # recursive branch in the dispatch case (#867).
        cgReprFuncValue(ctx, methodBody, bodyEnv, resultRt,
          forceClosure = true)
      else:
        cgRepr(ctx, methodBody, bodyEnv)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
    branch.add(methodCode)
    dispatch.add(newTree(nnkOfBranch, newLit(ordinal), branch))
  dispatch.add(newTree(nnkElse, newStmtList(newTree(nnkRaiseStmt,
    newCall(bindSym"newException", ident"ValueError",
      newLit("runtimeIndexedFamily constructor tag is invalid"))))))
  if dependentVectorDataResult or dependentVecResult:
    let foldedResult = genSym(nskLet, "indexedFamilyFoldResult")
    foldBody.add(newLetStmt(foldedResult, dispatch))
    let validateResult = if dependentVectorDataResult:
      newCall(bindSym"validateRuntimeVectorDataLength", foldedResult,
        expectedSym)
    else:
      newCall(bindSym"validateRuntimeVectorLength", foldedResult,
        expectedSym)
    foldBody.add(validateResult)
    foldBody.add(foldedResult)
  elif dependentMotiveResult:
    # Validate this node's result against the expected index (#867):
    # the motive result's de Bruijn context is [value, index], so the
    # check environment binds the node and the expected index (as the
    # canonical Bool carrier's host value for a Bool-indexed family).
    # A callable result gets the invocation adapter, so a forged
    # wrong-length return rejects per call; data positions run the
    # shared boundary walk's shape and indexed-family obligations.
    let foldedResult = genSym(nskLet, "indexedFamilyFoldResult")
    # Annotate with the motive result carrier: a callback motive's
    # base branch may be a capture-free (nimcall) proc literal while
    # a recursive branch captures, and case-branch inference would
    # otherwise fix the nimcall convention (#867).
    foldBody.add(newTree(nnkLetSection,
      newIdentDefs(foldedResult, nimReprType(resultRt), dispatch)))
    let motiveEnv = @[nodeSym,
      if mapping.runtimeIndexedFamilyIndexIsBool:
        ctx.indexToBoolCode(expectedSym)
      else:
        expectedSym]
    let motiveQtys = @[qOmega, qOmega]
    var motiveFailure = ""
    if reprPlanNeedsInvocationAdapter(resultRt):
      let adapted = adaptVecCallbackValue(ctx, resultRt, motiveResult,
        foldedResult, motiveEnv, motiveQtys,
        ctx.motiveTypeVars(motive, env), motiveFailure)
      if adapted.isNil:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily dependent motive result cannot be " &
          "validated: " & motiveFailure)
      let discardedShape = newStmtList()
      let dataChecks = newStmtList()
      appendBoundaryChecks(ctx, resultRt, motiveResult, foldedResult,
        motiveEnv, motiveQtys, false, discardedShape, dataChecks,
        motiveFailure, indexedChecksOnly = true)
      if motiveFailure.len > 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily dependent motive result cannot be " &
          "validated: " & motiveFailure)
      for stmt in dataChecks: foldBody.add(stmt)
      let adaptedSym = genSym(nskLet, "indexedFamilyFoldAdapted")
      foldBody.add(newLetStmt(adaptedSym, adapted))
      foldBody.add(adaptedSym)
    else:
      let shapeChecks = newStmtList()
      let indexedChecks = newStmtList()
      appendBoundaryChecks(ctx, resultRt, motiveResult, foldedResult,
        motiveEnv, motiveQtys, true, shapeChecks, indexedChecks,
        motiveFailure, indexedChecksOnly = true)
      if motiveFailure.len > 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily dependent motive result cannot be " &
          "validated: " & motiveFailure)
      for stmt in shapeChecks: foldBody.add(stmt)
      for stmt in indexedChecks: foldBody.add(stmt)
      foldBody.add(foldedResult)
  else:
    foldBody.add(dispatch)

  var foldProc = newNimNode(nnkProcDef)
  foldProc.add(foldSym)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  var foldNodeType = copyNimTree(mapping.nimType)
  if parameterCount > 0:
    var parameterCarriers: seq[NimNode] = @[]
    for parameterIndex in 0 ..< parameterCount:
      let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
        typeVars = ctx.reprTypeVarsAtEnv(env))
      parameterCarriers.add(nimReprType(parameterRt))
    foldNodeType = substIndexedFamilyParameters(foldNodeType,
      parameterCarriers)
  var foldFormal = newNimNode(nnkFormalParams)
  foldFormal.add(nimReprType(resultRt))
  foldFormal.add(newIdentDefs(nodeSym, foldNodeType, newEmptyNode()))
  foldFormal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
  foldProc.add(foldFormal)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  foldProc.add(foldBody)

  let valueCode = cgRepr(ctx, appArgs[^1], env)
  var expectedIndex: NimNode
  if mapping.runtimeIndexedFamilyHasIndex:
    let indexCode = cgRepr(ctx,
      appArgs[constructorCount + 1 + parameterCount], env)
    expectedIndex = if mapping.runtimeIndexedFamilyIndexIsBool:
        ctx.boolToIndexCode(indexCode)
      else:
        indexCode
  else:
    expectedIndex = newLit(0)
  result = newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    foldProc,
    newLetStmt(valueSym, valueCode),
    newCall(foldSym, valueSym, expectedIndex)))

proc cgReprIndexedNatRecursiveElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode =
  ## Direct fold for the same-index vVar/vData/vMinus representation,
  ## optionally extended with the index-changing vMatVec constructor.
  ## Method arguments follow genElimTy's interleaved convention: a field is
  ## followed immediately by its induction hypothesis when it is recursive.
  let ctorNames = mapping.runtimeConstructorNames
  let hasMatVec = mapping.runtimeIndexedNatRecursiveHasMatVec
  let constructorCount = if hasMatVec: 4 else: 3
  let expectedNargs = if hasMatVec: 7 else: 6
  if r.nParams != 0 or r.nargs != expectedNargs or
      appArgs.len != expectedNargs or
      r.cases.len != constructorCount or ctorNames.len != constructorCount:
    raise newException(CgUnsupported,
      "recursive indexed Nat eliminator requires the mapped constructors, " &
      "their methods, index, and value")
  let motive = appArgs[0]
  if motive.isNil or motive.kind != tLam or motive.scope.bdy.isNil or
      motive.scope.bdy.kind != tLam or motive.scope.bdy.scope.bdy.isNil:
    raise newException(CgUnsupported,
      "recursive indexed Nat motive must have two binders and a mapped result")
  let motiveResult = motive.scope.bdy.scope.bdy
  var dependentVectorDataResult = false
  var dependentVecResult = false
  var resultHead = motiveResult
  var resultArgs: seq[Term] = @[]
  while not resultHead.isNil and resultHead.kind == tApp:
    resultArgs.add(resultHead.arg)
    resultHead = resultHead.fn
  resultArgs.reverse()
  if not resultHead.isNil and resultHead.kind == tR and
      resultHead.refId in ctx.refs and resultHead.refId in ctx.reps:
    if ctx.refs[resultHead.refId].name == "VectorData" and
        resultArgs.len == 1 and not resultArgs[0].isNil and
        resultArgs[0].kind == tV and
        resultArgs[0].idx == 1 and
        ctx.reps[resultHead.refId].isOpaqueIdentityMapping:
      dependentVectorDataResult = true
    elif ctx.reps[resultHead.refId].isRuntimeVector and
        resultArgs.len == 2 and not resultArgs[1].isNil and
        resultArgs[1].kind == tV and
        resultArgs[1].idx == 1:
      dependentVecResult = true
  if not (dependentVectorDataResult or dependentVecResult) and
      motiveResult.kind != tR:
    raise newException(CgUnsupported,
      "recursive indexed Nat motive must return an index-independent mapped " &
      "atomic type, VectorData[index], or Vec A index")
  let resultRt = ctx.reprTypeOf(motiveResult,
    typeVars = ctx.reprTypeVars)
  var ctorOrdinals = @[
    ctorNames.find(mapping.runtimeIndexedNatRecursiveVarName),
    ctorNames.find(mapping.runtimeIndexedNatRecursiveDataName),
    ctorNames.find(mapping.runtimeIndexedNatRecursiveMinusName)]
  if hasMatVec:
    ctorOrdinals.add(ctorNames.find(mapping.runtimeIndexedNatRecursiveMatVecName))
  if ctorOrdinals.anyIt(it < 0) or
      ctorOrdinals.toHashSet.len != constructorCount:
    raise newException(CgUnsupported,
      "recursive indexed Nat constructor order is inconsistent")

  # Confirm that each reduction rule selects the matching method and passes
  # the constructor telescope in source order. Recursive-call shape is also
  # checked below by the generated-family declaration and fixed arities.
  var seen = [false, false, false, false]
  var expectedNames = @[mapping.runtimeIndexedNatRecursiveVarName,
    mapping.runtimeIndexedNatRecursiveDataName,
    mapping.runtimeIndexedNatRecursiveMinusName]
  if hasMatVec:
    expectedNames.add(mapping.runtimeIndexedNatRecursiveMatVecName)
  let expectedArities = @[1, 2, 3] & (if hasMatVec: @[4] else: @[])
  let methodArities = @[1, 2, 5] & (if hasMatVec: @[5] else: @[])
  for ctorId, branch in r.cases.pairs:
    if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
      raise newException(CgUnsupported,
        "recursive indexed Nat eliminator has an unknown constructor")
    let ordinal = expectedNames.find(ctx.refs[ctorId].name)
    if ordinal < 0 or ordinal >= constructorCount or seen[ordinal] or
        branch.ctorArity != expectedArities[ordinal]:
      raise newException(CgUnsupported,
        "recursive indexed Nat eliminator has an unsupported constructor shape")
    let methodSlot = branch.ctorArity + 1 +
      (constructorCount - 1 - ctorOrdinals[ordinal])
    var head = branch.contractum
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tV or head.idx != methodSlot or
        args.len != methodArities[ordinal]:
      raise newException(CgUnsupported,
        "recursive indexed Nat case must apply its method to fields and " &
        "interleaved induction hypotheses")
    let fieldPositions = case ordinal
      of 0: @[0]
      of 1: @[0, 1]
      of 2: @[0, 1, 3]
      else: @[0, 1, 2, 3]
    for j, argPos in fieldPositions:
      if args[argPos].isNil or args[argPos].kind != tV or
          args[argPos].idx != branch.ctorArity - 1 - j:
        raise newException(CgUnsupported,
          "recursive indexed Nat method fields are not in constructor order")
    if ordinal in {2, 3}:
      let ihPositions = if ordinal == 2: @[2, 4] else: @[4]
      let childIndices = if ordinal == 2: @[1, 0] else: @[0]
      for i, ihPos in ihPositions:
        let childIdx = childIndices[i]
        var recHead = args[ihPos]
        var recArgs: seq[Term] = @[]
        while not recHead.isNil and recHead.kind == tApp:
          recArgs.add(recHead.arg)
          recHead = recHead.fn
        recArgs.reverse()
        if recHead.isNil or recHead.kind != tR or
            recHead.refId notin ctx.refs or
            ctx.refs[recHead.refId].kind != cgkElim or
            ctx.refs[recHead.refId].name != r.name or
            recArgs.len != expectedNargs or
            recArgs[^1].isNil or recArgs[^1].kind != tV or
            recArgs[^1].idx != childIdx:
          raise newException(CgUnsupported,
            "recursive indexed Nat induction hypothesis must fold its child")
        for argPos in 0 ..< recArgs.len - 1:
          let expectedVar = if argPos == recArgs.len - 2:
            2
          else: branch.ctorArity + recArgs.len - 2 - argPos
          if recArgs[argPos].isNil or recArgs[argPos].kind != tV or
              recArgs[argPos].idx != expectedVar:
            raise newException(CgUnsupported,
              "recursive indexed Nat induction hypothesis must reuse its " &
              "motive, methods, and index")
    seen[ordinal] = true
  if seen[0 ..< constructorCount].anyIt(not it):
    raise newException(CgUnsupported,
      "recursive indexed Nat eliminator is missing a constructor case")

  var methods: seq[Term] = @[]
  for ordinal in 0 ..< constructorCount:
    methods.add(appArgs[1 + ctorOrdinals[ordinal]])
  for ordinal, methodTerm in methods:
    var lam = methodTerm
    for _ in 0 ..< methodArities[ordinal]:
      if lam.isNil or lam.kind != tLam or lam.qty == q0 or lam.dom.isNil:
        raise newException(CgUnsupported,
          "recursive indexed Nat methods must be computational lambdas " &
          "with the expected field/IH arities")
      discard ctx.reprTypeOf(lam.dom, typeVars = ctx.reprTypeVars)
      lam = lam.scope.bdy

  let expectedIndex = cgRepr(ctx, appArgs[constructorCount + 1], env)
  let scrutinee = cgRepr(ctx, appArgs[constructorCount + 2], env)
  let foldSym = genSym(nskProc, "indexedNatRecursiveFold")
  let nodeSym = genSym(nskParam, "indexedNatRecursiveNode")
  let expectedSym = genSym(nskParam, "indexedNatRecursiveExpected")
  let nodeIndex = newCall(bindSym"runtimeIndexedNatIndex", nodeSym)
  # The wrapper validates the complete input at the external boundary. Each
  # recursive fold step checks only this node; recursing through the complete
  # subtree here would revalidate every descendant once for every ancestor.
  let validate = newCall(bindSym"validateRuntimeIndexedNatValueShallow",
    nodeSym, expectedSym)
  let varMethod = methods[0]
  let dataMethod = methods[1]
  let minusMethod = methods[2]
  let varIndexSym = genSym(nskLet, "indexedNatVarIndex")
  let dataIndexSym = genSym(nskLet, "indexedNatDataIndex")
  let payloadSym = genSym(nskLet, "indexedNatDataPayload")
  let varBody = cgRepr(ctx, varMethod.scope.bdy, @[varIndexSym] & env)
  let dataBody = cgRepr(ctx, dataMethod.scope.bdy.scope.bdy,
    @[payloadSym, dataIndexSym] & env)
  let minusIndexSym = genSym(nskLet, "indexedNatMinusIndex")
  let leftSym = genSym(nskLet, "indexedNatMinusLeft")
  let leftIhSym = genSym(nskLet, "indexedNatMinusLeftIh")
  let rightSym = genSym(nskLet, "indexedNatMinusRight")
  let rightIhSym = genSym(nskLet, "indexedNatMinusRightIh")
  let minusBody = cgRepr(ctx, minusMethod.scope.bdy.scope.bdy.scope.bdy.
    scope.bdy.scope.bdy,
    @[rightIhSym, rightSym, leftIhSym, leftSym, minusIndexSym] & env)
  var extraBranches: seq[NimNode] = @[]
  if hasMatVec:
    let matVecMethod = methods[3]
    let outputIndexSym = genSym(nskLet, "indexedNatMatVecOutputIndex")
    let inputIndexSym = genSym(nskLet, "indexedNatMatVecInputIndex")
    let matrixSym = genSym(nskLet, "indexedNatMatVecMatrix")
    let childSym = genSym(nskLet, "indexedNatMatVecChild")
    let childIhSym = genSym(nskLet, "indexedNatMatVecChildIh")
    let matVecBody = cgRepr(ctx,
      matVecMethod.scope.bdy.scope.bdy.scope.bdy.scope.bdy.scope.bdy,
      @[childIhSym, childSym, matrixSym, inputIndexSym, outputIndexSym] & env)
    let matVecBranch = newTree(nnkStmtList,
      newLetStmt(outputIndexSym, nodeIndex),
      newLetStmt(inputIndexSym,
        newCall(bindSym"runtimeIndexedNatRecursiveInputIndex", nodeSym)),
      newLetStmt(matrixSym,
        newCall(bindSym"runtimeIndexedNatRecursiveMatrix", nodeSym)),
      newLetStmt(childSym,
        newCall(bindSym"runtimeIndexedNatRecursiveLeft", nodeSym)),
      newLetStmt(childIhSym, newCall(foldSym, childSym, inputIndexSym)),
      matVecBody)
    extraBranches.add(newTree(nnkOfBranch,
      newLit(ctorOrdinals[3]), matVecBranch))
  let varBranch = newTree(nnkStmtList,
    newLetStmt(varIndexSym, nodeIndex), varBody)
  let dataBranch = newTree(nnkStmtList,
    newLetStmt(dataIndexSym, nodeIndex),
    newLetStmt(payloadSym,
      newCall(bindSym"runtimeIndexedNatRecursivePayload", nodeSym)),
    dataBody)
  let minusBranch = newTree(nnkStmtList,
    newLetStmt(minusIndexSym, nodeIndex),
    newLetStmt(leftSym,
      newCall(bindSym"runtimeIndexedNatRecursiveLeft", nodeSym)),
    newLetStmt(leftIhSym, newCall(foldSym, leftSym, expectedSym)),
    newLetStmt(rightSym,
      newCall(bindSym"runtimeIndexedNatRecursiveRight", nodeSym)),
    newLetStmt(rightIhSym, newCall(foldSym, rightSym, expectedSym)),
    minusBody)
  var dispatch = newNimNode(nnkCaseStmt)
  dispatch.add(newCall(bindSym"runtimeIndexedNatConstructor", nodeSym))
  dispatch.add(newTree(nnkOfBranch, newLit(ctorOrdinals[0]), varBranch))
  dispatch.add(newTree(nnkOfBranch, newLit(ctorOrdinals[1]), dataBranch))
  dispatch.add(newTree(nnkOfBranch, newLit(ctorOrdinals[2]), minusBranch))
  for branch in extraBranches: dispatch.add(branch)
  dispatch.add(newTree(nnkElse,
    newCall(bindSym"raiseInvalidRuntimeIndexedNat")))
  var foldBody = newStmtList()
  foldBody.add(validate)
  if dependentVectorDataResult or dependentVecResult:
    let foldedResult = genSym(nskLet, "indexedNatRecursiveResult")
    foldBody.add(newLetStmt(foldedResult, dispatch))
    let checkLength = if dependentVectorDataResult:
      newCall(bindSym"validateRuntimeVectorDataLength", foldedResult,
        expectedSym)
    else:
      newCall(bindSym"validateRuntimeVectorLength", foldedResult,
        expectedSym)
    foldBody.add(checkLength)
    foldBody.add(foldedResult)
  else:
    foldBody.add(dispatch)
  var foldProc = newNimNode(nnkProcDef)
  foldProc.add(foldSym)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  var foldFormal = newNimNode(nnkFormalParams)
  foldFormal.add(nimReprType(resultRt))
  foldFormal.add(newIdentDefs(nodeSym,
    newTree(nnkBracketExpr, bindSym"RuntimeIndexedNatRecursiveVariant",
      newLit(mapping.runtimeFamilyKey)), newEmptyNode()))
  foldFormal.add(newIdentDefs(expectedSym, ident"int", newEmptyNode()))
  foldProc.add(foldFormal)
  foldProc.add(newEmptyNode())
  foldProc.add(newEmptyNode())
  foldProc.add(foldBody)

  let expectedRootSym = genSym(nskLet, "indexedNatRecursiveExpected")
  let rootSym = genSym(nskLet, "indexedNatRecursiveRoot")
  result = newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    foldProc,
    newLetStmt(expectedRootSym, expectedIndex),
    newLetStmt(rootSym, scrutinee),
    newCall(foldSym, rootSym, expectedRootSym)))

proc cgReprIndexedNatElim(ctx: var CodegenCtx, r: CgRef,
    appArgs: seq[Term], env: seq[NimNode],
    mapping: HostRuntimeType): NimNode =
  ## The restricted ABI is [motive, methods..., index, value]. Method slots
  ## follow constructor declaration order; derive each slot from the
  ## reduction contractum's De Bruijn index, not from Table iteration order.
  if r.nParams != 0 or r.nargs != 5 or appArgs.len != 5 or
      r.cases.len != 2 or mapping.runtimeConstructorNames.len != 2:
    raise newException(CgUnsupported,
      "runtimeIndexedNat eliminator requires two methods, index, and value")
  let motive = appArgs[0]
  if motive.isNil or motive.kind != tLam or motive.scope.bdy.isNil or
      motive.scope.bdy.kind != tLam:
    raise newException(CgUnsupported,
      "runtimeIndexedNat motive must be a two-argument lambda")
  let motiveResult = motive.scope.bdy.scope.bdy
  if motiveResult.isNil or motiveResult.kind != tR:
    raise newException(CgUnsupported,
      "runtimeIndexedNat motive result must be an index-independent atomic type")
  discard ctx.reprTypeOf(motiveResult, typeVars = ctx.reprTypeVars)
  let dynamicOrdinal = mapping.runtimeConstructorNames.find(
    mapping.runtimeConstructorName)
  let fixedOrdinal = mapping.runtimeConstructorNames.find(
    mapping.runtimeFixedConstructorName)
  if dynamicOrdinal < 0 or fixedOrdinal < 0 or dynamicOrdinal == fixedOrdinal:
    raise newException(CgUnsupported,
      "runtimeIndexedNat constructor order is inconsistent")
  var sawDynamic = false
  var sawFixed = false
  for ctorId, branch in r.cases.pairs:
    if ctorId notin ctx.refs or ctx.refs[ctorId].kind != cgkCtor:
      raise newException(CgUnsupported,
        "runtimeIndexedNat eliminator has an unknown constructor")
    let ctorName = ctx.refs[ctorId].name
    if ctorName == mapping.runtimeConstructorName:
      let dynamicArity = if mapping.runtimeIndexedNatHasVecPayload: 2 else: 1
      if sawDynamic or branch.ctorArity != dynamicArity:
        raise newException(CgUnsupported,
          "runtimeIndexedNat dynamic constructor has an unsupported field shape")
      let methodSlot = branch.ctorArity + 1 +
        (mapping.runtimeConstructorNames.len - 1 - dynamicOrdinal)
      let contractum = branch.contractum
      let validContractum = if mapping.runtimeIndexedNatHasVecPayload:
        not contractum.isNil and contractum.kind == tApp and
        not contractum.fn.isNil and contractum.fn.kind == tApp and
        contractum.fn.fn.kind == tV and contractum.fn.fn.idx == methodSlot and
        contractum.fn.arg.kind == tV and contractum.fn.arg.idx == 1 and
        contractum.arg.kind == tV and contractum.arg.idx == 0
      else:
        not contractum.isNil and contractum.kind == tApp and
        contractum.fn.kind == tV and contractum.fn.idx == methodSlot and
        contractum.arg.kind == tV and contractum.arg.idx == 0
      if not validContractum:
        raise newException(CgUnsupported,
          "runtimeIndexedNat dynamic case must apply its method to its fields")
      sawDynamic = true
    elif ctorName == mapping.runtimeFixedConstructorName:
      if sawFixed or branch.ctorArity != 0:
        raise newException(CgUnsupported,
          "runtimeIndexedNat fixed constructor must be nullary")
      let methodSlot = branch.ctorArity + 1 +
        (mapping.runtimeConstructorNames.len - 1 - fixedOrdinal)
      let contractum = branch.contractum
      if contractum.isNil or contractum.kind != tV or
          contractum.idx != methodSlot:
        raise newException(CgUnsupported,
          "runtimeIndexedNat fixed case must be its method value")
      sawFixed = true
    else:
      raise newException(CgUnsupported,
        "runtimeIndexedNat eliminator constructor does not match its mapping")
  if not sawDynamic or not sawFixed:
    raise newException(CgUnsupported,
      "runtimeIndexedNat eliminator is missing a mapped constructor case")
  let dynamicMethod = appArgs[1 + dynamicOrdinal]
  if dynamicMethod.isNil or dynamicMethod.kind != tLam or
      dynamicMethod.qty == q0 or dynamicMethod.dom.isNil or
      dynamicMethod.dom.kind != tR or dynamicMethod.dom.refId notin ctx.reps or
      not ctx.reps[dynamicMethod.dom.refId].isPlainIntMapping:
    raise newException(CgUnsupported,
      "runtimeIndexedNat dynamic method must be a computational Nat lambda")
  let fixedMethod = appArgs[1 + fixedOrdinal]
  let expectedIndex = cgRepr(ctx, appArgs[3], env)
  let scrutinee = cgRepr(ctx, appArgs[4], env)
  let valueSym = genSym(nskLet, "indexedNatScrutinee")
  let indexSym = genSym(nskLet, "indexedNatIndex")
  let payloadSym = genSym(nskLet, "indexedNatPayload")
  let expectedSym = genSym(nskLet, "indexedNatExpected")
  let storedIndex = newCall(bindSym"runtimeIndexedNatIndex", valueSym)
  let dynamicCode = if mapping.runtimeIndexedNatHasVecPayload:
    if dynamicMethod.scope.bdy.isNil or
        dynamicMethod.scope.bdy.kind != tLam or
        dynamicMethod.scope.bdy.qty == q0:
      raise newException(CgUnsupported,
        "runtimeIndexedNat dynamic method must accept n and Vec payload")
    cgRepr(ctx, dynamicMethod.scope.bdy.scope.bdy,
      @[payloadSym, indexSym] & env)
  else:
    cgRepr(ctx, dynamicMethod.scope.bdy, @[indexSym] & env)
  let dynamicBranch = if mapping.runtimeIndexedNatHasVecPayload:
    newTree(nnkStmtList, newLetStmt(payloadSym,
      newCall(bindSym"runtimeIndexedNatVecPayload", valueSym)), dynamicCode)
  else:
    dynamicCode
  let fixedCode = cgRepr(ctx, fixedMethod, env)
  let dispatch = newTree(nnkCaseStmt,
    newCall(bindSym"runtimeIndexedNatConstructor", valueSym),
    newTree(nnkOfBranch, newLit(0), dynamicBranch),
    newTree(nnkOfBranch, newLit(1), fixedCode),
    newTree(nnkElse, newCall(bindSym"raiseInvalidRuntimeIndexedNat")))
  result = newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
    newLetStmt(expectedSym, expectedIndex),
    newLetStmt(valueSym, scrutinee),
    newCall(bindSym"validateRuntimeIndexedNatValue", valueSym, expectedSym),
    newLetStmt(indexSym, storedIndex),
    dispatch))

proc cgReprElimClosure(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                       env: seq[NimNode]): NimNode =
  ## Eta-expand a partially-applied eliminator in the repr tier (issue
  ## #407, slice 2): generate a typed `{.closure.}` Nim proc whose
  ## parameters are the missing arguments at representation-backend types
  ## and whose body is the saturated eliminator compiled by the existing
  ## match compilers. Provided value arguments are evaluated left-to-right
  ## at the creation site and captured; motive, family-parameter, and
  ## length-index positions are skipped (type-level, never evaluated — as
  ## in the saturated path). Case arguments (the step/cons/some-case
  ## lambdas) are inlined by the match compilers, never passed as values,
  ## so a partial application missing one is honestly rejected with a
  ## named reason instead of silently tiering down.
  ##
  ## Per-eliminator closure schema (positions are argument indices;
  ## application is always a prefix, so the missing arguments are a
  ## suffix):
  ##   natElim:    [motive, z: int, s: double-lambda, n: int]
  ##   boolElim:   [motive, t: Bool repr, f: Bool repr, b: Bool repr]
  ##   optionElim: [A, motive, noneC: int, someC: single-lambda, o: Option[int]]
  ##   listElim:   [A, motive, nilC: seq[int], consC: triple-lambda, xs: seq[int]]
  ##   vecElim:    [A, motive, nilC: seq[int], consC: quad-lambda, n: index, xs: seq[int]]
  var skipIdx: set[uint8]
  var synIdx: set[uint8]
  var paramTypes = initTable[int, NimNode]()
  var motiveIdx = 0
  var minProvided = 0
  var missingCaseName = ""
  let seqIntT = newTree(nnkBracketExpr, ident"seq", ident"int")
  let optIntT = newTree(nnkBracketExpr, ident"Option", ident"int")
  case r.name
  of "natElim":
    skipIdx = {0u8}; synIdx = {2u8}; motiveIdx = 0; minProvided = 3
    missingCaseName = "step case"
    paramTypes[1] = ident"int"; paramTypes[3] = ident"int"
  of "boolElim":
    skipIdx = {0u8}; synIdx = {}; motiveIdx = 0; minProvided = 1
    let boolType = if ctx.hasNativeBoolMapping: ident"bool" else: ident"int"
    paramTypes[1] = boolType; paramTypes[2] = boolType
    paramTypes[3] = boolType
  of "optionElim":
    skipIdx = {0u8, 1u8}; synIdx = {3u8}; motiveIdx = 1; minProvided = 4
    missingCaseName = "some case"
    paramTypes[2] = ident"int"; paramTypes[4] = optIntT
  of "listElim":
    skipIdx = {0u8, 1u8}; synIdx = {3u8}; motiveIdx = 1; minProvided = 4
    missingCaseName = "cons case"
    paramTypes[2] = seqIntT; paramTypes[4] = seqIntT
  of "vecElim":
    skipIdx = {0u8, 1u8, 4u8}; synIdx = {3u8}; motiveIdx = 1; minProvided = 4
    missingCaseName = "cons case"
    paramTypes[2] = seqIntT; paramTypes[5] = seqIntT
  else:
    raise newException(CgUnsupported, "eliminator '" & r.name &
      "' has no representation-tier closure schema (falls back)")
  # The closure result representation comes from the motive's codomain,
  # exactly as checkMotiveKind establishes it for the saturated path.
  # Computed here because the optionElim override below needs it: its
  # noneC parameter is the result value, not the element.
  let resRt =
    try: ctx.reprTypeOf(motiveCodomain(appArgs[motiveIdx]),
      typeVars = ctx.motiveTypeVars(appArgs[motiveIdx], env))
    except CgUnsupported as e:
      raise newException(CgUnsupported, "eliminator '" & r.name &
        "' closure result outside the representation fragment: " & e.msg)
  if r.name in ["optionElim", "listElim", "vecElim"]:
    let elemType = nimReprType(ctx.checkSeqElemArg(appArgs, r.name, env))
    if r.name == "optionElim":
      paramTypes[2] = nimReprType(resRt)
      paramTypes[4] = newTree(nnkBracketExpr, ident"Option", elemType)
    elif r.name == "listElim":
      paramTypes[2] = newTree(nnkBracketExpr, ident"seq", elemType)
      paramTypes[4] = paramTypes[2]
    else:
      paramTypes[2] = newTree(nnkBracketExpr, ident"seq", elemType)
      paramTypes[5] = paramTypes[2]
  if appArgs.len < minProvided:
    raise newException(CgUnsupported, "eliminator '" & r.name &
      "' partially applied without its " & missingCaseName &
      ": representation-tier closures inline case bodies, so a missing " &
      missingCaseName & " is outside the fragment (falls back)")
  # Missing non-skipped positions become proc parameters (arg order);
  # provided value positions are let-bound at creation (arg order).
  var missingPos: seq[int] = @[]
  for i in appArgs.len ..< r.nargs:
    if uint8(i) notin skipIdx: missingPos.add(i)
  var valPos: seq[int] = @[]
  for i in 0 ..< appArgs.len:
    if uint8(i) notin skipIdx and uint8(i) notin synIdx: valPos.add(i)
  let k = missingPos.len
  let v = valPos.len
  var preStmts = newStmtList()
  var letSyms = initTable[int, NimNode]()
  for i in valPos:
    let s = genSym(nskLet, "cgReprElimPart")
    preStmts.add(newLetStmt(s, cgRepr(ctx, appArgs[i], env)))
    letSyms[i] = s
  var paramSyms: seq[NimNode] = @[]
  for pos in missingPos:
    paramSyms.add(genSym(nskParam, "cgReprElimMiss"))
  # env2: innermost-first. Closure parameters are the innermost binders
  # (last missing position innermost), then the creation-site let
  # bindings, then the original environment.
  var env2 = env
  for j in 0 ..< k:
    env2 = @[paramSyms[j]] & env2
  for m in 0 ..< v:
    env2 = @[letSyms[valPos[m]]] & env2
  # fullArgs for the match compiler: provided value positions become
  # references to the creation-site bindings; provided case lambdas are
  # weakened under the new binders; missing positions become parameter
  # references; missing skipped positions get a dummy (never read).
  var fullArgs = newSeq[Term](r.nargs)
  for i in 0 ..< appArgs.len:
    if uint8(i) in skipIdx:
      fullArgs[i] = appArgs[i]
    elif uint8(i) in synIdx:
      fullArgs[i] = shiftN(appArgs[i], k + v)
    else:
      let m = valPos.find(i)
      fullArgs[i] = vv(v - 1 - m)
  for j, pos in missingPos:
    fullArgs[pos] = vv(v + (k - 1 - j))
  for i in appArgs.len ..< r.nargs:
    if uint8(i) in skipIdx:
      fullArgs[i] = tmInt(0)
  let bodyCode =
    case r.name
    of "natElim": cgReprNatElim(ctx, r, fullArgs, env2)
    of "boolElim": cgReprBoolElim(ctx, r, fullArgs, env2)
    of "optionElim": cgReprOptionElim(ctx, r, fullArgs, env2)
    of "listElim": cgReprListElim(ctx, r, fullArgs, env2)
    of "vecElim": cgReprVecElim(ctx, r, fullArgs, env2)
    else: raise newException(CgUnsupported, "unreachable")
  var lam = quote do:
    proc {.closure.} = `bodyCode`
  var formal = newNimNode(nnkFormalParams)
  formal.add(nimReprType(resRt))
  for j, pos in missingPos:
    formal.add(newIdentDefs(paramSyms[j], paramTypes[pos], newEmptyNode()))
  lam[3] = formal
  if preStmts.len == 0:
    return lam
  preStmts.add(lam)
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(preStmts)
  blk

proc cgReprCtor(ctx: var CodegenCtx, r: CgRef, appArgs: seq[Term],
                env: seq[NimNode]): NimNode =
  ## Compile a constructor application in the repr tier.
  ##
  ## Int-mapped families (`Nat`/`Bool`): the canonical constructors get
  ## literal treatment (`zero` = 0, `suc x` = x + 1, `true` = 1,
  ## `false` = 0).
  ##
  ## `Vec`/`List` families: `nil` (applied to the family parameter) is
  ## the empty `seq[int]`; `cons` prepends (`@[x] & xs`). The family
  ## parameter and — for `Vec` — the length index are not evaluated: the
  ## former is a type argument, the latter an index (type-level;
  ## divergent indices are the author's problem, as with motives).
  ##
  ## `Option`: `none` is `none(int)`; `some v` is `some(v)`.
  ##
  ## Constructors of any other family, or non-canonical arities, are
  ## outside the fragment.
  if r.famRefId notin ctx.reps:
    raise newException(CgUnsupported, "constructor '" & r.name &
      "' of a type without a runtime representation mapping")
  let m = ctx.reps[r.famRefId]
  if m.isRuntimeIndexedFamily:
    let ctorIndex = m.runtimeIndexedFamilyConstructorRefIds.find(r.refId)
    if ctorIndex < 0 or ctorIndex >=
        m.runtimeIndexedFamilyArgumentCounts.len:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily constructor is absent from its checked descriptor")
    let parameterCount = m.runtimeIndexedFamilyParameterCount
    let expectedArgs = m.runtimeIndexedFamilyArgumentCounts[ctorIndex]
    if appArgs.len != expectedArgs + parameterCount:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily constructor application has an unsupported arity")
    # Descriptor positions exclude the parameter binders; the
    # checked spine carries them first (#867).
    let spineArgs = appArgs[parameterCount .. ^1]
    var nodeLayout = m.nimType[2]
    var ctorParameterCarriers: seq[NimNode] = @[]
    if parameterCount > 0:
      var parameterCarriers: seq[NimNode] = @[]
      for parameterIndex in 0 ..< parameterCount:
        let parameterRt = ctx.reprTypeOf(appArgs[parameterIndex],
          typeVars = ctx.reprTypeVarsAtEnv(env))
        parameterCarriers.add(nimReprType(parameterRt))
      ctorParameterCarriers = parameterCarriers
      nodeLayout = substIndexedFamilyParameters(nodeLayout,
        parameterCarriers)
    let indexSym = genSym(nskLet, "indexedFamilyIndex")
    let payloadSyms = m.runtimeIndexedFamilyPayloadArgumentPositions[
      ctorIndex].mapIt(genSym(nskLet, "indexedFamilyPayload"))
    let childSyms = m.runtimeIndexedFamilyRecursiveArgumentPositions[
      ctorIndex].mapIt(genSym(nskLet, "indexedFamilyChild"))
    let nativeBool = ctx.hasNativeBoolMapping
    proc indexExprCode(context: var CodegenCtx,
        expr: RuntimeNatIndexExpr): NimNode =
      case expr.kind
      of rnieLiteral:
        newLit(expr.literal)
      of rnieArgument:
        if expr.argumentPosition < 0 or
            expr.argumentPosition >= spineArgs.len:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily index descriptor has an invalid argument")
        let argumentCode = cgRepr(context,
          spineArgs[expr.argumentPosition], env)
        if expr.argumentPosition in
            m.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
          context.boolToIndexCode(argumentCode)
        else:
          newCall(bindSym"natIndexAdd", argumentCode, newLit(0))
      of rniePayloadArgument:
        # Payload leaf (#581): the payload let bound before the
        # index is computed, so the callee reads the same stored
        # carrier the node will hold (no duplicate payload
        # computation).
        let fieldPos = m.runtimeIndexedFamilyPayloadArgumentPositions[
          ctorIndex].find(expr.argumentPosition)
        if fieldPos < 0:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily payload-typed index argument is " &
            "not a stored payload field")
        copyNimTree(payloadSyms[fieldPos])
      of rnieSuc, rnieNot:
        if expr.operand.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily unary descriptor is incomplete")
        if expr.kind == rnieSuc:
          newCall(bindSym"natIndexSucc",
            indexExprCode(context, expr.operand[]))
        else:
          newCall(bindSym"boolIndexNot",
            indexExprCode(context, expr.operand[]))
      of rnieAdd, rnieMul, rnieMin:
        if expr.left.isNil or expr.right.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily arithmetic descriptor is incomplete")
        if expr.kind == rnieAdd:
          newCall(bindSym"natIndexAdd",
            indexExprCode(context, expr.left[]),
            indexExprCode(context, expr.right[]))
        elif expr.kind == rnieMul:
          newCall(bindSym"natIndexMul",
            indexExprCode(context, expr.left[]),
            indexExprCode(context, expr.right[]))
        else:
          newCall(bindSym"natIndexMin",
            indexExprCode(context, expr.left[]),
            indexExprCode(context, expr.right[]))
      of rnieIf:
        if expr.condition.isNil or expr.thenIndex.isNil or
            expr.elseIndex.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily conditional descriptor is incomplete")
        newCall(bindSym"natIndexCond",
          indexExprCode(context, expr.condition[]),
          indexExprCode(context, expr.thenIndex[]),
          indexExprCode(context, expr.elseIndex[]))
      of rnieCall:
        if expr.calleeRefId notin context.reprProcs:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily defined-function index `" &
            expr.calleeName & "` has no compiled representation proc")
        if context.reprProcs[expr.calleeRefId].bodyOnlyGeneric:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily defined-function index `" &
            expr.calleeName & "` has a type parameter mentioned only " &
            "in its body, which an index descriptor cannot instantiate")
        var call = newCall(ident(context.reprProcs[expr.calleeRefId].name))
        for i, arg in expr.callArgs:
          if arg.isNil:
            raise newException(CgUnsupported,
              "runtimeIndexedFamily defined-function descriptor is incomplete")
          call.add(definedIndexCallArgCode(
            nativeBool,
            i < expr.callArgIsBool.len and expr.callArgIsBool[i],
            indexExprCode(context, arg[])))
        definedIndexCallResultCode(nativeBool,
          expr.callResultIsBool, call, expr.callResultIsPayload)
      of rnieConstructor:
        var argCodes: seq[NimNode] = @[]
        for arg in expr.ctorArgs:
          if arg.isNil:
            raise newException(CgUnsupported,
              "runtimeIndexedFamily constructor descriptor is " &
              "incomplete")
          argCodes.add(indexExprCode(context, arg[]))
        let built = descriptorConstructorCode(expr, argCodes,
          nativeBool)
        if built.isNil:
          raise newException(CgUnsupported,
            "runtimeIndexedFamily constructor payload index is " &
            "unsupported")
        built
      of rniePlaceholder:
        ident(expr.placeholderName)
      of rnieElim:
        if expr.elimZero.isNil or
            (expr.elimHead != "eqElim" and
              (expr.elimStep.isNil or expr.elimScrut.isNil)):
          raise newException(CgUnsupported,
            "runtimeIndexedFamily eliminator descriptor is incomplete")
        let zero = indexExprCode(context, expr.elimZero[])
        if expr.elimHead == "eqElim": return zero
        descriptorElimCode(expr, zero,
          indexExprCode(context, expr.elimStep[]),
          indexExprCode(context, expr.elimScrut[]))
    var body = newStmtList()
    let payloadPositions =
      m.runtimeIndexedFamilyPayloadArgumentPositions[ctorIndex]
    for i, position in payloadPositions:
      let payloadCode = cgRepr(ctx, spineArgs[position], env)
      let hoIx = m.runtimeIndexedFamilyHoPayloadFieldIndices[
        ctorIndex].find(i)
      if hoIx >= 0:
        # Higher-order payload (#581): wrap the closure in
        # the flattened telescope ABI the layout spells. A
        # family target erases the produced node type to
        # RootRef; a parameter target spells the parameter
        # placeholder and a scalar target its canonical
        # carrier. Read sites validate the produced value
        # per invocation.
        let rawSym = genSym(nskLet, "indexedFamilyHoRaw")
        body.add(newLetStmt(rawSym, payloadCode))
        var teleSyms: seq[NimNode] = @[]
        var formal = newNimNode(nnkFormalParams)
        let hoTag = m.runtimeIndexedFamilyHoPayloadFamilies[
          ctorIndex][hoIx]
        formal.add(
          if hoTag == hoPayloadTargetParameter:
            let parameterIndex = m
              .runtimeIndexedFamilyParameterNames.find(
                hoPayloadTargetNameOf(unsafeAddr m, ctorIndex,
                  hoIx))
            if parameterIndex < 0 or
                parameterIndex >= ctorParameterCarriers.len:
              raise newException(CgUnsupported,
                "runtimeIndexedFamily parameter higher-order " &
                "payload target is not a family parameter")
            copyNimTree(ctorParameterCarriers[parameterIndex])
          elif hoTag == hoPayloadTargetScalar:
            if hoPayloadTargetNameOf(unsafeAddr m, ctorIndex,
                hoIx) == "Bool" and ctx.hasNativeBoolMapping:
              ident"bool"
            else:
              ident"int"
          else:
            ident"RootRef")
        for teleIx, isBool in
            m.runtimeIndexedFamilyHoPayloadTeleIsBool[
              ctorIndex][hoIx]:
          let teleSym = genSym(nskParam, "indexedFamilyHoArg" & $teleIx)
          teleSyms.add(teleSym)
          formal.add(newIdentDefs(teleSym,
            substIndexedFamilyParameters(
              hoTeleCarrierAt(hoTeleCarriersOf(m, ctorIndex, hoIx),
                m.runtimeIndexedFamilyHoPayloadTeleIsBool[
                  ctorIndex][hoIx], teleIx,
                ctx.hasNativeBoolMapping),
              ctorParameterCarriers), newEmptyNode()))
        var call = newCall(copyNimTree(rawSym))
        for teleSym in teleSyms: call.add(copyNimTree(teleSym))
        if hoTag >= 0 or hoTag == hoPayloadTargetExternal:
          call = newTree(nnkCast, ident"RootRef", call)
        body.add(newLetStmt(payloadSyms[i],
          newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
            newEmptyNode(), formal, newTree(nnkPragma, ident"closure"),
            newEmptyNode(), newStmtList(call))))
      elif m.runtimeIndexedFamilyContainerPayloadFieldIndices[
          ctorIndex].find(i) >= 0:
        # Nested container payload (#581): erase element nodes to
        # RootRef storage. Element index/family validation runs
        # at the boundary and in the fold, like recursive
        # children.
        let containerIx = m.
          runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex].
          find(i)
        let chain = containerPayloadChainOf(m, ctorIndex,
          containerIx)
        let hoTele = containerPayloadHoTeleOf(m, ctorIndex,
          containerIx)
        body.add(newLetStmt(payloadSyms[i],
          if chain.len > 1 or hoTele.len > 0 or
              containerChainHasWrapper(chain):
            containerPayloadExtractChainCode(
              if chain.len > 0: chain
              else: @[m.runtimeIndexedFamilyContainerPayloadKinds[
                ctorIndex][containerIx]],
              if chain.len > 0:
                containerPayloadChainOtherKindsOf(m, ctorIndex,
                  containerIx)
              else: @[m
                .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
                  ctorIndex][containerIx]],
              payloadCode, ctx.hasNativeBoolMapping, hoTele,
              containerPayloadWrapperInfosTable(unsafeAddr m, ctorIndex,
                containerIx, unsafeAddr ctx.reps),
              containerHoTeleCarriersOf(m, ctorIndex,
                containerIx).mapIt(
                  substIndexedFamilyParameters(it,
                    ctorParameterCarriers)))
          else:
            containerPayloadExtractCode(m.
              runtimeIndexedFamilyContainerPayloadKinds[ctorIndex][
                containerIx], payloadCode)))
      else:
        body.add(newLetStmt(payloadSyms[i], payloadCode))
    body.add(newLetStmt(indexSym,
      indexExprCode(ctx, m.runtimeIndexedFamilyResultIndices[ctorIndex])))
    let vectorPositions =
      m.runtimeIndexedFamilyVectorPayloadArguments[ctorIndex]
    for i, position in vectorPositions:
      let fieldPos = payloadPositions.find(position)
      if fieldPos < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily Vec descriptor is inconsistent")
      let length = newDotExpr(payloadSyms[fieldPos], ident"len")
      let expectedVectorIndex = indexExprCode(ctx,
        m.runtimeIndexedFamilyVectorPayloadIndices[ctorIndex][i])
      let mismatch = newTree(nnkInfix, ident"!=", length,
        expectedVectorIndex)
      let message = "runtimeIndexedFamily Vec payload length does not match index"
      body.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch, mismatch, newStmtList(newTree(nnkRaiseStmt,
          newCall(bindSym"newException", ident"ValueError",
            newLit(message)))))))
    for i, position in m.runtimeIndexedFamilyMatrixPayloadArguments[
        ctorIndex]:
      let fieldPos = payloadPositions.find(position)
      if fieldPos < 0:
        raise newException(CgUnsupported,
          "runtimeIndexedFamily Mat descriptor is inconsistent")
      let rows = indexExprCode(ctx,
        m.runtimeIndexedFamilyMatrixPayloadIndices[ctorIndex][i][0])
      let columns = indexExprCode(ctx,
        m.runtimeIndexedFamilyMatrixPayloadIndices[ctorIndex][i][1])
      let matches = newCall(bindSym"runtimeMatrixDimensionsMatch",
        payloadSyms[fieldPos], rows, columns)
      let message = "runtimeIndexedFamily Mat payload dimensions do not match indices"
      body.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch, newTree(nnkPrefix, ident"not", matches),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit(message)))))))
    for i, position in m.runtimeIndexedFamilyRecursiveArgumentPositions[
        ctorIndex]:
      body.add(newLetStmt(childSyms[i],
        cgRepr(ctx, spineArgs[position], env)))

    var tupleExpr = newNimNode(nnkTupleConstr)
    for sym in payloadSyms: tupleExpr.add(sym)
    # The bracket node is [head, key, Layout, maxChildren]; the payload
    # Layout is child 2 because child 0 is the generic type constructor.
    var layoutTypes: seq[NimNode] = @[]
    var layoutType = nodeLayout
    while layoutType.kind == nnkBracketExpr and layoutType.len == 3 and
        layoutType[0].kind in {nnkIdent, nnkSym} and
        $layoutType[0] == "RuntimeEither":
      layoutTypes.add(layoutType)
      layoutType = layoutType[2]
    if ctorIndex >= layoutTypes.len and ctorIndex !=
        m.runtimeIndexedFamilyConstructorRefIds.high:
      raise newException(CgUnsupported,
        "runtimeIndexedFamily generated layout does not match its constructors")
    var payloadExpr = tupleExpr
    if ctorIndex < layoutTypes.len:
      let eitherType = layoutTypes[ctorIndex]
      payloadExpr = newTree(nnkObjConstr, eitherType,
        newTree(nnkExprColonExpr, ident"isA", newLit(true)),
        newTree(nnkExprColonExpr, ident"a", tupleExpr))
    for layer in countdown(ctorIndex - 1, 0):
      let eitherType = layoutTypes[layer]
      payloadExpr = newTree(nnkObjConstr, eitherType,
        newTree(nnkExprColonExpr, ident"isA", newLit(false)),
        newTree(nnkExprColonExpr, ident"b", payloadExpr))
    var initArgs = @[newLit(ctorIndex), indexSym, payloadExpr]
    var natArguments = newNimNode(nnkBracket)
    for position in 0 ..< expectedArgs:
      if position in m.runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
        let argumentCode = cgRepr(ctx, spineArgs[position], env)
        natArguments.add(
          if position in
              m.runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
            ctx.boolToIndexCode(argumentCode)
          else:
            newCall(bindSym"natIndexAdd", argumentCode, newLit(0)))
      else:
        natArguments.add(newLit(-1))
    initArgs.add(newTree(nnkPrefix, ident"@", natArguments))
    var childIndices = newNimNode(nnkBracket)
    for expectedChildIndex in
        m.runtimeIndexedFamilyRecursiveArgumentIndices[ctorIndex]:
      childIndices.add(indexExprCode(ctx, expectedChildIndex))
    initArgs.add(newTree(nnkPrefix, ident"@", childIndices))
    for childSym in childSyms: initArgs.add(childSym)
    let relationInitProc = if m.isRuntimeIndexedFamilyGroup:
      var childFamilyTags = newNimNode(nnkBracket)
      for childFamily in
          m.runtimeIndexedFamilyRecursiveArgumentFamilies[ctorIndex]:
        childFamilyTags.add(newLit(childFamily))
      initArgs.insert(newLit(
        m.runtimeIndexedFamilyConstructorFamilyTags[ctorIndex]), 0)
      initArgs.insert(newTree(nnkPrefix, ident"@", childFamilyTags), 5)
      newTree(nnkBracketExpr, bindSym"initRuntimeIndexedFamilyGroupNode",
        newLit(m.runtimeFamilyKey), nodeLayout,
        newLit(m.runtimeIndexedFamilyMaxChildren))
    else:
      newTree(nnkBracketExpr,
        bindSym"initRuntimeIndexedFamilyWithChildIndices",
        newLit(m.runtimeFamilyKey), nodeLayout,
        newLit(m.runtimeIndexedFamilyMaxChildren))
    body.add(newCall(relationInitProc, initArgs))
    return newTree(nnkBlockExpr, newEmptyNode(), body)
  if m.isRuntimeCExpr:
    if r.name == m.runtimeCExprLogSumConstructorName and appArgs.len == 2:
      let index = cgRepr(ctx, appArgs[0], env)
      let expression = cgRepr(ctx, appArgs[1], env)
      let initProc = newTree(nnkBracketExpr, bindSym"initRuntimeCExprLogSum",
        newLit(m.runtimeFamilyKey))
      return newCall(initProc, newCall(bindSym"natIndexAdd", index, newLit(0)),
        expression)
    if m.runtimeCExprAddConstructorName.len > 0 and
        r.name == m.runtimeCExprAddConstructorName and appArgs.len == 2:
      let left = cgRepr(ctx, appArgs[0], env)
      let right = cgRepr(ctx, appArgs[1], env)
      let initProc = newTree(nnkBracketExpr, bindSym"initRuntimeCExprAdd",
        newLit(m.runtimeFamilyKey))
      return newCall(initProc, left, right)
    if m.runtimeCExprConstantConstructorName.len > 0 and
        r.name == m.runtimeCExprConstantConstructorName and
        appArgs.len == 1:
      let value = cgRepr(ctx, appArgs[0], env)
      let initProc = newTree(nnkBracketExpr,
        bindSym"initRuntimeCExprConstant", newLit(m.runtimeFamilyKey))
      return newCall(initProc, value)
    if m.runtimeCExprScaleConstructorName.len > 0 and
        r.name == m.runtimeCExprScaleConstructorName and appArgs.len == 2:
      let factor = cgRepr(ctx, appArgs[0], env)
      let child = cgRepr(ctx, appArgs[1], env)
      let initProc = newTree(nnkBracketExpr,
        bindSym"initRuntimeCExprScale", newLit(m.runtimeFamilyKey))
      return newCall(initProc, factor, child)
    raise newException(CgUnsupported,
      "runtimeCExpr constructor is outside the mapped vLogSum/cAdd/cConst/" &
      "cScale " &
      "fragment")
  if m.isRuntimeIndexedNat:
    if m.isRuntimeIndexedNatRecursive:
      let initProc = newTree(nnkBracketExpr,
        bindSym"initRuntimeIndexedNatRecursiveVariant",
        newLit(m.runtimeFamilyKey))
      let emptyPayload = newCall(newTree(nnkBracketExpr,
        bindSym"newSeq", ident"float64"), newLit(0))
      let nilNode = newNilLit()
      if r.name == m.runtimeIndexedNatRecursiveVarName and
          appArgs.len == 1:
        let index = cgRepr(ctx, appArgs[0], env)
        return newCall(initProc, newLit(0),
          newCall(bindSym"natIndexAdd", index, newLit(0)),
          emptyPayload, nilNode, nilNode)
      if r.name == m.runtimeIndexedNatRecursiveDataName and
          appArgs.len == 2:
        let index = cgRepr(ctx, appArgs[0], env)
        let payload = cgRepr(ctx, appArgs[1], env)
        return newCall(initProc, newLit(1),
          newCall(bindSym"natIndexAdd", index, newLit(0)),
          payload, nilNode, nilNode)
      if r.name == m.runtimeIndexedNatRecursiveMinusName and
          appArgs.len == 3:
        let index = cgRepr(ctx, appArgs[0], env)
        let left = cgRepr(ctx, appArgs[1], env)
        let right = cgRepr(ctx, appArgs[2], env)
        return newCall(initProc, newLit(2),
          newCall(bindSym"natIndexAdd", index, newLit(0)),
          emptyPayload, left, right)
      if m.runtimeIndexedNatRecursiveHasMatVec and
          r.name == m.runtimeIndexedNatRecursiveMatVecName and
          appArgs.len == 4:
        let outputIndex = cgRepr(ctx, appArgs[0], env)
        let inputIndex = cgRepr(ctx, appArgs[1], env)
        let matrix = cgRepr(ctx, appArgs[2], env)
        let child = cgRepr(ctx, appArgs[3], env)
        return newCall(initProc, newLit(3),
          newCall(bindSym"natIndexAdd", outputIndex, newLit(0)),
          newCall(bindSym"natIndexAdd", inputIndex, newLit(0)),
          emptyPayload, matrix, child, nilNode)
      raise newException(CgUnsupported,
        "runtimeIndexedNatRecursive constructor '" & r.name &
        "' is outside the supported vVar/vData/vMinus/vMatVec slice")
    let initProcSym = if m.runtimeIndexedNatHasVecPayload:
      bindSym"initRuntimeIndexedNatVecVariant"
    else:
      bindSym"initRuntimeIndexedNatVariant"
    let initProc = newTree(nnkBracketExpr, initProcSym,
      newLit(m.runtimeFamilyKey))
    if r.name == m.runtimeConstructorName and
        appArgs.len == (if m.runtimeIndexedNatHasVecPayload: 2 else: 1):
      let index = cgRepr(ctx, appArgs[0], env)
      let checkedIndex = newCall(bindSym"natIndexAdd", index, newLit(0))
      if m.runtimeIndexedNatHasVecPayload:
        let payload = cgRepr(ctx, appArgs[1], env)
        return newCall(initProc, newLit(0), checkedIndex, payload)
      return newCall(initProc, newLit(0), checkedIndex)
    if r.name == m.runtimeFixedConstructorName and appArgs.len == 0:
      if m.runtimeIndexedNatHasVecPayload:
        let emptyPayload = newCall(newTree(nnkBracketExpr,
          bindSym"newSeq", ident"float64"), newLit(0))
        return newCall(initProc, newLit(1), newLit(0), emptyPayload)
      return newCall(initProc, newLit(1), newLit(0))
    raise newException(CgUnsupported,
      "runtimeIndexedNat constructors must be the mapped dynamic or fixed case")
  if m.isPlainIntMapping:
    let famName = m.eponymName
    case famName
    of "Nat":
      case r.name
      of "zero":
        if appArgs.len != 0:
          raise newException(CgUnsupported,
            "zero applied to " & $appArgs.len & " args")
        newLit(0)
      of "suc":
        if appArgs.len != 1:
          raise newException(CgUnsupported,
            "suc applied to " & $appArgs.len & " args, needs 1")
        let a = cgRepr(ctx, appArgs[0], env)
        # Issue #380: Nat is a bounded host int; the successor checks for
        # overflow instead of wrapping silently.
        newCall(bindSym"checkedNatSucc", a)
      else:
        raise newException(CgUnsupported, "Nat constructor '" & r.name &
          "' outside the representation fragment")
    of "Bool":
      case r.name
      of "true":
        if appArgs.len != 0:
          raise newException(CgUnsupported,
            "true applied to " & $appArgs.len & " args")
        newLit(1)
      of "false":
        if appArgs.len != 0:
          raise newException(CgUnsupported,
            "false applied to " & $appArgs.len & " args")
        newLit(0)
      else:
        raise newException(CgUnsupported, "Bool constructor '" & r.name &
          "' outside the representation fragment")
    else:
      raise newException(CgUnsupported, "constructor '" & r.name &
        "' of '" & famName & "' outside the representation fragment")
  elif m.isNativeBoolMapping:
    case r.name
    of "true":
      if appArgs.len != 0:
        raise newException(CgUnsupported, "true applied to arguments")
      newLit(true)
    of "false":
      if appArgs.len != 0:
        raise newException(CgUnsupported, "false applied to arguments")
      newLit(false)
    else:
      raise newException(CgUnsupported, "Bool constructor '" & r.name &
        "' outside the representation fragment")
  elif m.isRuntimeVector or m.isRuntimeList:
    # `Vec` and `List` share the `nil`/`cons` names; the mapping (not the
    # family name) disambiguates the constructor arities.
    case r.name
    of "nil":
      if appArgs.len != 1:
        raise newException(CgUnsupported,
          "nil applied to " & $appArgs.len & " args, needs 1")
      if ctx.hasExpectedRepr and ctx.expectedRepr.kind == repArray and
          ctx.expectedRepr.arrayLen == 0:
        # A non-dependent literal-length Sigma component (or another
        # array-descriptor position) expects `array[0, T]`, not a seq:
        # select the array shape at the construction site.
        let nilSym = genSym(nskLet, "cgVecNilArray")
        var stmts = newStmtList()
        stmts.add(newTree(nnkLetSection,
          newIdentDefs(nilSym, nimReprType(ctx.expectedRepr),
            newNimNode(nnkBracket))))
        stmts.add(nilSym)
        newTree(nnkBlockExpr, newEmptyNode(), stmts)
      else:
        newTree(nnkCall,
          newTree(nnkBracketExpr, ident"newSeq",
            nimReprType(ctx.collectionElemRepr(appArgs[0], m.eponymName,
              ctx.reprTypeVarsAtEnv(env)))))
    of "cons":
      let (xArg, xsArg) =
        if m.isRuntimeVector:
          if appArgs.len != 4:
            raise newException(CgUnsupported,
              "Vec cons applied to " & $appArgs.len & " args, needs 4")
          (appArgs[2], appArgs[3])
        else:
          if appArgs.len != 3:
            raise newException(CgUnsupported,
              "List cons applied to " & $appArgs.len & " args, needs 3")
          (appArgs[1], appArgs[2])
      let elementRt = ctx.collectionElemRepr(appArgs[0], m.eponymName,
        ctx.reprTypeVarsAtEnv(env))
      var prefix = newStmtList()
      var xCode: NimNode
      let savedExpectSeqVec = ctx.expectSeqVec
      let savedExpected = ctx.expectedRepr
      let savedHasExpected = ctx.hasExpectedRepr
      ctx.expectSeqVec = false
      # The element compiles under the descriptor's element type when
      # the enclosing position supplied one (e.g. a Vec of dependent
      # Sigma pairs, or of seq-based Vecs). Without one, no descriptor
      # is invented: the constructor argument's element type alone
      # does not decide array vs seq (a nested literal-length Vec
      # element of an array Vec stays an array).
      if savedHasExpected and savedExpected.kind in {repSeq, repArray} and
          not savedExpected.elem.isNil:
        ctx.rejectExistingArraySeqMismatch(xArg, env, savedExpected.elem[],
          "a collection element")
        ctx.expectedRepr = savedExpected.elem[]
        ctx.hasExpectedRepr = true
      else:
        ctx.hasExpectedRepr = false
      if elementRt.kind == repFunc:
        let closureSym = genSym(nskLet, "cgListClosure")
        prefix.add(newTree(nnkLetSection,
          newIdentDefs(closureSym, nimReprType(elementRt),
            cgReprFuncValue(ctx, xArg, env, elementRt,
              forceClosure = true))))
        xCode = closureSym
      else:
        xCode = cgRepr(ctx, xArg, env)
      ctx.expectSeqVec = savedExpectSeqVec
      # The tail's descriptor is the enclosing one shortened by the
      # head element (array[2] cons expects an array[1] tail, whose
      # own tail is array[0]); a seq descriptor is unchanged.
      var tailExpected = savedExpected
      if savedHasExpected and tailExpected.kind == repArray and
          tailExpected.arrayLen > 0:
        tailExpected.arrayLen -= 1
      ctx.expectedRepr = tailExpected
      ctx.hasExpectedRepr = savedHasExpected
      if savedHasExpected:
        ctx.rejectExistingArraySeqMismatch(xsArg, env, tailExpected,
          "a Vec cons tail")
      let xsCode = cgRepr(ctx, xsArg, env)
      ctx.expectedRepr = savedExpected
      ctx.hasExpectedRepr = savedHasExpected
      if m.isRuntimeVector and appArgs[1].kind == tNatLit and
          not ctx.expectSeqVec and
          not (savedHasExpected and savedExpected.kind == repSeq and
               savedExpected.isVector):
        # A literal index fixes the result length. Bind the tail first so it
        # is evaluated even for k=0, then construct an array from elements;
        # Nim has no array overload for `&`. Indexing works for either seq or
        # array tails, which keeps this robust inside vecElim-generated code.
        let k = appArgs[1].natLitVal
        let tailSym = genSym(nskLet, "cgVecConsTail")
        var elems: seq[NimNode] = @[xCode]
        for i in 0 ..< k:
          elems.add(newTree(nnkBracketExpr, tailSym, newLit(i)))
        var stmts = newStmtList()
        stmts.add(newLetStmt(tailSym, xsCode))
        stmts.add(newNimNode(nnkBracket))
        for elem in elems:
          stmts[^1].add(elem)
        var blk = newNimNode(nnkBlockStmt)
        blk.add(newEmptyNode())
        blk.add(stmts)
        blk
      else:
        let consCode = newTree(nnkInfix, ident"&", bracketOf(@[xCode]),
          xsCode)
        if prefix.len == 0:
          consCode
        else:
          prefix.add(consCode)
          newTree(nnkBlockExpr, newEmptyNode(), prefix)
    else:
      raise newException(CgUnsupported, "constructor '" & r.name &
        "' of '" & m.eponymName & "' outside the representation fragment")
  elif m.isRuntimeOption:
    case r.name
    of "none":
      if appArgs.len != 1:
        raise newException(CgUnsupported,
          "none applied to " & $appArgs.len & " args, needs 1")
      # The descriptor's element type decides the host Option shape
      # when the enclosing position supplied one (Option[array] vs
      # Option[seq] for a literal-length Vec element).
      let noneElemRt =
        if ctx.hasExpectedRepr and ctx.expectedRepr.kind == repOption and
            not ctx.expectedRepr.elem.isNil:
          ctx.expectedRepr.elem[]
        else:
          ctx.collectionElemRepr(appArgs[0], m.eponymName,
            ctx.reprTypeVarsAtEnv(env))
      newCall(ident"none", nimReprType(noneElemRt))
    of "some":
      if appArgs.len != 2:
        raise newException(CgUnsupported,
          "some applied to " & $appArgs.len & " args, needs 2")
      let elementRt = ctx.collectionElemRepr(appArgs[0], m.eponymName,
        ctx.reprTypeVarsAtEnv(env))
      let savedExpected = ctx.expectedRepr
      let savedHasExpected = ctx.hasExpectedRepr
      if savedHasExpected and savedExpected.kind == repOption and
          not savedExpected.elem.isNil:
        ctx.rejectExistingArraySeqMismatch(appArgs[1], env,
          savedExpected.elem[], "an Option element")
        ctx.expectedRepr = savedExpected.elem[]
        ctx.hasExpectedRepr = true
      else:
        ctx.hasExpectedRepr = false
      let someCode =
        if elementRt.kind == repFunc:
          let closureSym = genSym(nskLet, "cgOptionClosure")
          var stmts = newStmtList()
          stmts.add(newTree(nnkLetSection,
            newIdentDefs(closureSym, nimReprType(elementRt),
              cgReprFuncValue(ctx, appArgs[1], env, elementRt,
                forceClosure = true))))
          stmts.add(newCall(ident"some", closureSym))
          newTree(nnkBlockExpr, newEmptyNode(), stmts)
        else:
          newCall(ident"some", cgRepr(ctx, appArgs[1], env))
      ctx.expectedRepr = savedExpected
      ctx.hasExpectedRepr = savedHasExpected
      someCode
    else:
      raise newException(CgUnsupported, "constructor '" & r.name &
        "' of '" & m.eponymName & "' outside the representation fragment")
  else:
    raise newException(CgUnsupported, "constructor '" & r.name &
      "' of '" & m.eponymName & "' outside the representation fragment")

type ChainNotLiftable = object of CatchableError
  ## tryChainLift raises this when a `tLet` spine is not a liftable linear
  ## chain; the caller falls back to ordinary let emission. Distinct from
  ## CgUnsupported so a fragment failure inside a liftable chain still
  ## falls back to the Phase 1 backend.

proc isAliasHead(t: Term): bool =
  ## True when the term (through `fst`/`snd` projections) is a bare
  ## variable: its value aliases an outer buffer rather than being freshly
  ## produced, so taking ownership of it could leak mutation to whoever
  ## retains that buffer.
  var u = t
  while not u.isNil and u.kind in {tFst, tSnd}:
    u = u.sub
  not u.isNil and u.kind == tV

proc varOccursUnderBinder(t: Term): bool =
  ## True when de Bruijn index 0 occurs anywhere under a closure-forming
  ## binder in `t` (a lambda/Pi/Sigma body or pair scope). Such a use is a
  ## capture, not a straight-line consumption: the closure may be invoked
  ## zero or many times, so a single syntactic occurrence is not an
  ## exactly-once runtime use, and the chain lift must not claim it.
  ## `let` scopes propagate the flag unchanged — a let is sequencing, not
  ## capture.
  proc go(u: Term, depth: int, under: bool): bool =
    if u.isNil:
      return false
    case u.kind
    of tV:
      u.idx == depth and under
    of tLam, tSi:
      go(u.scope.bdy, depth + 1, true)
    of tPi:
      go(u.dom, depth, under) or go(u.scope.bdy, depth + 1, true)
    of tApp:
      go(u.fn, depth, under) or go(u.arg, depth, under)
    of tPair:
      go(u.pFst, depth, under) or go(u.pSnd, depth, under) or
        go(u.pScope.bdy, depth + 1, true)
    of tFst, tSnd, tAbsurd:
      go(u.sub, depth, under)
    of tLet:
      go(u.letVal, depth, under) or go(u.letScope.bdy, depth + 1, under)
    else:
      false
  go(t, 0, false)

type ChainMode = enum
  cmSeq  # every binding is a non-vector `seq` repr: move the buffer
  cmInt  # every binding is a plain `int` repr: reassign the accumulator

proc tryChainLift(ctx: var CodegenCtx, t: Term,
                  env: seq[NimNode]): NimNode =
  ## Issue #413: compile a straight-line chain of linear `let` bindings to
  ## a single Nim `var` that each step updates, instead of one fresh
  ## immutable binding per step.
  ##
  ## Two homogeneous modes. `cmSeq`: bindings over `seq[int]` (List)
  ## representations — each step moves the buffer through one `var`
  ## (`move` at the step sites); a `Vec` length index would be falsified
  ## by in-place length changes, so vectors never qualify. `cmInt`:
  ## bindings over plain `int` — one `var acc: int` reassigned per step
  ## (Aaron's 2026-10-22 scope clarification: the same transform at scalar
  ## type, for non-fold chains threaded through separately compiled
  ## definitions). Mixed or other representations fall back to ordinary
  ## lets.
  ##
  ## A binding joins the chain when: its variable is used exactly once in
  ## the remainder of the spine (the quantity-1 guarantee, checked
  ## syntactically with countVarUses — type/index positions count,
  ## conservatively); every non-head step consumes the previous variable
  ## in straight-line position (a use under a closure-forming binder is a
  ## capture, not a consumption — the closure could run any number of
  ## times); and, in `cmSeq` only, the head value is not a bare
  ## variable/projection, i.e. the buffer is freshly produced and uniquely
  ## owned, never an alias of a caller-retained buffer (the
  ## wrapper-boundary ownership rule). In `cmInt` an alias head is a free
  ## value copy and cannot leak a buffer, so it qualifies.
  ##
  ## Emission: `var cv = <head>`; each step `cv = <step with the previous
  ## variable replaced>` — `move(cv)` in `cmSeq`, plain `cv` in `cmInt`
  ## (ints are values; assignment is a register copy). The move is sound
  ## because the old buffer is dead after the step (exactly-once,
  ## straight-line use) and the step's result — a fresh `seq[int]` value
  ## — is immediately rebound. Spines that do not qualify raise
  ## ChainNotLiftable and the caller emits ordinary lets.
  var vals: seq[Term] = @[]
  var tys: seq[Term] = @[]
  var rests: seq[Term] = @[]
  var cur = t
  while not cur.isNil and cur.kind == tLet:
    vals.add(cur.letVal)
    tys.add(cur.letTy)
    rests.add(cur.letScope.bdy)
    cur = cur.letScope.bdy
  if vals.len == 0:
    raise newException(ChainNotLiftable, "not a let spine")
  var mode = cmSeq
  try:
    let rt0 = ctx.reprTypeOf(tys[0], typeVars = ctx.reprTypeVars)
    if rt0.kind == repInt:
      mode = cmInt
    elif not (rt0.kind == repSeq and not rt0.isVector):
      raise newException(ChainNotLiftable,
        "binding 0 is not a liftable repr")
    for i in 1 ..< vals.len:
      let rt = ctx.reprTypeOf(tys[i], typeVars = ctx.reprTypeVars)
      let ok = case mode
        of cmSeq: rt.kind == repSeq and not rt.isVector
        of cmInt: rt.kind == repInt
      if not ok:
        raise newException(ChainNotLiftable,
          "binding " & $i & " changes representation: chain ends")
  except CgUnsupported as e:
    raise newException(ChainNotLiftable,
      "representation outside fragment: " & e.msg)
  var k = 0
  for i in 0 ..< vals.len:
    if i == 0:
      if mode == cmSeq and isAliasHead(vals[0]):
        raise newException(ChainNotLiftable, "chain head aliases a variable")
    elif countVarUses(vals[i]) < 1 or varOccursUnderBinder(vals[i]):
      raise newException(ChainNotLiftable,
        "step " & $i & " does not consume the previous variable " &
        "in straight-line position")
    if countVarUses(rests[i]) != 1:
      raise newException(ChainNotLiftable,
        "binding " & $i & " is not used exactly once")
    inc k
  if k < 1:
    raise newException(ChainNotLiftable, "no liftable binding")
  let cv = genSym(nskVar, "cgChainVar")
  var stmts = newStmtList()
  # Chain bindings are not in the enclosing expected position; the
  # remainder is.
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  ctx.hasExpectedRepr = false
  stmts.add(newVarStmt(cv, cgRepr(ctx, vals[0], env)))
  # In `cmSeq` the step moves the dead buffer; in `cmInt` the previous
  # accumulator is a plain value copy.
  let prevVar = case mode
    of cmSeq: newCall(bindSym"move", cv)
    of cmInt: cv
  for i in 1 ..< k:
    stmts.add(newTree(nnkAsgn, cv, cgRepr(ctx, vals[i], @[prevVar] & env)))
  # The remainder was elaborated under all k chain binders; every one of
  # them denotes the single buffer now (the dead ones, x_0..x_{k-2}, never
  # occur — each was consumed exactly once by its step — so aliasing them
  # to cv is unobservable), and outer indices stay aligned.
  var restEnv = newSeq[NimNode](k)
  for i in 0 ..< k: restEnv[i] = cv
  ctx.expectedRepr = savedExpected
  ctx.hasExpectedRepr = savedHasExpected
  stmts.add(cgRepr(ctx, rests[k-1], restEnv & env))
  ctx.expectedRepr = savedExpected
  ctx.hasExpectedRepr = savedHasExpected
  var blk = newNimNode(nnkBlockStmt)
  blk.add(newEmptyNode())
  blk.add(stmts)
  blk

proc cgRepr(ctx: var CodegenCtx, t: Term, env: seq[NimNode]): NimNode =
  if t.isNil:
    raise newException(CgUnsupported, "nil term")
  case t.kind
  of tV:
    if t.idx < 0 or t.idx >= env.len:
      raise newException(CgUnsupported,
        "de Bruijn index " & $t.idx & " out of range")
    env[t.idx]
  of tR:
    if t.refId notin ctx.refs:
      raise newException(CgUnsupported,
        "reference id " & $t.refId & " not in codegen scope")
    let r = ctx.refs[t.refId]
    if r.kind in {cgkDefn, cgkPostulate} and t.refId in ctx.reprProcs:
      # Issue #401: postulates with an emitted forwarder resolve like
      # compiled definitions; the enclosing `tApp` emits the direct call.
      let rp = ctx.reprProcs[t.refId]
      if rp.arity == 0:
        newCall(ident(rp.name))
      else:
        # Applied at the enclosing tApp, which emits the direct call.
        ident(rp.name)
    elif r.kind == cgkCtor:
      # Bare constructor reference: only nullary int-mapped constructors
      # (`zero`, `true`, `false`) denote ints; anything else (e.g. a bare
      # `suc`, a function value) is outside the fragment.
      cgReprCtor(ctx, r, @[], env)
    elif r.kind == cgkElim:
      # Issue #407 slice 2: a bare eliminator reference. With no arguments
      # at all the motive is absent, so the closure result representation
      # cannot be established — a named diagnostic rather than the generic
      # fallback (the Phase-1 backend eta-expands it instead).
      raise newException(CgUnsupported, "bare eliminator '" & r.name &
        "' outside the representation fragment (no motive: the closure " &
        "result type cannot be established)")
    else:
      raise newException(CgUnsupported,
        "reference '" & r.name & "' outside the representation fragment")
  of tInt:
    newLit(t.intVal)
  of tNatLit:
    # Issue #93: Nat literals are definitionally suc^n(zero); on the int
    # representation they are just int literals.
    newLit(t.natLitVal)
  of tPair:
    # Issue #493: Sigma values over representation-supported components are
    # host tuples. `fst`/`snd` already project those tuples; compile the
    # matching pair constructor so Eponym Vec folds can accumulate tuples.
    # Mapped record construction (#865): the canonical pair chain
    # ending in unit builds the declared host object/tuple, each field
    # under its field descriptor.
    if ctx.hasExpectedRepr and ctx.expectedRepr.recordFields.len > 0:
      let expected = ctx.expectedRepr
      var fieldTerms: seq[Term] = @[]
      var tail = t
      while not tail.isNil and tail.kind == tPair:
        fieldTerms.add(tail.pFst)
        tail = tail.pSnd
      if not tail.isNil and tail.kind == tC and tail.c == cVoid and
          fieldTerms.len == expected.recordFields.len:
        var node: NimNode
        if expected.hostType.kind == nnkTupleTy:
          node = newNimNode(nnkTupleConstr)
          for i, fieldTerm in fieldTerms:
            ctx.expectedRepr = expected.recordFields[i].rt
            ctx.hasExpectedRepr = true
            node.add(cgRepr(ctx, fieldTerm, env))
        else:
          node = newNimNode(nnkObjConstr)
          node.add(copyNimTree(expected.hostType))
          for i, fieldTerm in fieldTerms:
            ctx.expectedRepr = expected.recordFields[i].rt
            ctx.hasExpectedRepr = true
            node.add(newTree(nnkExprColonExpr,
              ident(expected.recordFields[i].name),
              cgRepr(ctx, fieldTerm, env)))
        ctx.hasExpectedRepr = false
        return node
    # Issue #805: each component compiles under its Sigma descriptor.
    # The enclosing descriptor wins when present; otherwise the second
    # component's descriptor comes from the pair's own codomain scope,
    # opened with the Sigma marker exactly as `reprTypeOf` opens a
    # `Sig` type — so `Sig(k: Nat, Vec[T, k])` expects a `seq` second
    # component even when the first component is a literal and the
    # second is a literal-length `cons` chain, while a non-dependent
    # literal-length component keeps its `array` descriptor.
    let savedExpected = ctx.expectedRepr
    let savedHasExpected = ctx.hasExpectedRepr
    var first: NimNode
    if savedHasExpected and savedExpected.kind == repSigma and
        savedExpected.sigmaFields.len == 2:
      ctx.rejectExistingArraySeqMismatch(t.pFst, env,
        savedExpected.sigmaFields[0], "a Sigma first component")
      ctx.expectedRepr = savedExpected.sigmaFields[0]
      ctx.hasExpectedRepr = true
      first = cgRepr(ctx, t.pFst, env)
    else:
      ctx.hasExpectedRepr = false
      first = cgRepr(ctx, t.pFst, env)
    var secondExpected: ReprType
    var haveSecondExpected = false
    if savedHasExpected and savedExpected.kind == repSigma and
        savedExpected.sigmaFields.len == 2:
      secondExpected = savedExpected.sigmaFields[1]
      haveSecondExpected = true
    elif not t.pScope.bdy.isNil:
      try:
        let opened = subst(t.pScope.bdy, 0,
          Term(kind: tR, refId: sigmaMarkerRefId))
        secondExpected = ctx.reprTypeOf(opened, allowArray = true,
          typeVars = newSeq[NimNode](1) & ctx.reprTypeVarsAtEnv(env),
          markerDepth = 1)
        haveSecondExpected = true
      except CgUnsupported:
        haveSecondExpected = false
    var second: NimNode
    if haveSecondExpected:
      ctx.rejectExistingArraySeqMismatch(t.pSnd, env, secondExpected,
        "a Sigma second component")
      ctx.expectedRepr = secondExpected
      ctx.hasExpectedRepr = true
      second = cgRepr(ctx, t.pSnd, env)
    else:
      ctx.hasExpectedRepr = false
      second = cgRepr(ctx, t.pSnd, env)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
    newTree(nnkTupleConstr, first, second)
  of tLet:
    # Issue #413: a straight-line chain of linear lets over seq or int
    # reprs becomes one mutable buffer/accumulator; anything else keeps
    # ordinary lets.
    try:
      return tryChainLift(ctx, t, env)
    except ChainNotLiftable:
      discard
    let vsym = genSym(nskLet, "cgReprLet")
    var letRt: ReprType
    var haveLetRt = false
    if not t.letTy.isNil:
      try:
        letRt = ctx.reprTypeOf(t.letTy,
          typeVars = ctx.reprTypeVarsAtEnv(env))
        haveLetRt = true
        ctx.registerBinderReprType(vsym, letRt)
      except CgUnsupported:
        discard
    # The bound value is not in the enclosing expected position; the
    # body is.
    let savedExpected = ctx.expectedRepr
    let savedHasExpected = ctx.hasExpectedRepr
    ctx.hasExpectedRepr = false
    let vcode =
      if haveLetRt and letRt.kind == repFunc:
        cgReprFuncValue(ctx, t.letVal, env, letRt)
      else:
        cgRepr(ctx, t.letVal, env)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
    let bcode = cgRepr(ctx, t.letScope.bdy, @[vsym] & env)
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
    var blk = newNimNode(nnkBlockStmt)
    blk.add(newEmptyNode())
    var stmts = newStmtList()
    stmts.add(newLetStmt(vsym, vcode))
    stmts.add(bcode)
    blk.add(stmts)
    blk
  of tApp:
    cgReprApp(ctx, t, env)
  of tC:
    # `unitv` is the sole `unitTy` value: the empty tuple (issue #864).
    # Other constants denote types (`unitTy`, `emptyTy`, `Univ`), which
    # have no runtime carrier in this fragment.
    if t.c == cVoid:
      newNimNode(nnkTupleConstr)
    else:
      raise newException(CgUnsupported,
        "constant type outside the representation fragment")
  of tFst:
    # Record field projection (#865): `fst (snd^i v)` over a mapped
    # record is host field access, not tuple indexing.
    var root = t.sub
    var index = 0
    while not root.isNil and root.kind == tSnd:
      root = root.sub
      inc index
    let (found, rootRt) = ctx.existingValueRepr(root, env)
    if found and rootRt.recordFields.len > index:
      return recordFieldAccess(rootRt, cgRepr(ctx, root, env), index)
    # Issue #401: a `Sig` value is the host tuple of its components, so
    # `fst`/`snd` are tuple projections.
    let sub = cgRepr(ctx, t.sub, env)
    newTree(nnkBracketExpr, sub, newLit(0))
  of tSnd:
    var root = t.sub
    while not root.isNil and root.kind == tSnd:
      root = root.sub
    let (found, rootRt) = ctx.existingValueRepr(root, env)
    if found and rootRt.recordFields.len > 0:
      raise newException(CgUnsupported,
        "record tail projection has no host carrier; project a " &
        "named field of the mapped record instead")
    let sub = cgRepr(ctx, t.sub, env)
    newTree(nnkBracketExpr, sub, newLit(1))
  else:
    raise newException(CgUnsupported,
      "term kind outside the representation fragment")

proc collectTVarIndices(t: Term, acc: var Table[int, bool],
    depth = 0) =
  ## Collect every free `tV` de Bruijn index occurring in `t`,
  ## relative to `t`'s own scope: a variable bound inside `t`
  ## (an eliminator step's element/induction hypothesis) is not
  ## a boundary-environment reference.
  if t.isNil: return
  case t.kind
  of tV:
    if t.idx >= depth:
      acc[t.idx - depth] = true
  of tPi, tSi, tLam:
    collectTVarIndices(t.dom, acc, depth)
    collectTVarIndices(t.scope.bdy, acc, depth + 1)
  of tPair:
    collectTVarIndices(t.pFst, acc, depth)
    collectTVarIndices(t.pSnd, acc, depth)
    collectTVarIndices(t.pScope.bdy, acc, depth + 1)
  of tApp:
    collectTVarIndices(t.fn, acc, depth)
    collectTVarIndices(t.arg, acc, depth)
  of tFst, tSnd, tAbsurd:
    collectTVarIndices(t.sub, acc, depth)
  of tLet:
    collectTVarIndices(t.letVal, acc, depth)
    collectTVarIndices(t.letTy, acc, depth)
    collectTVarIndices(t.letScope.bdy, acc, depth + 1)
  of tPrim:
    collectTVarIndices(t.primTy, acc, depth)
  else: discard

proc reprTypeHasLiveVector(rt: ReprType): bool =
  ## Does the representation contain a length-checked `Vec` anywhere?
  ## Composite boundaries preserve the obligation recorded during
  ## recursive plan classification. Hand-built internal descriptors use
  ## the compatibility walk below until they are wrapped in a root plan.
  if rt.planClassified:
    return rcapValidateShape in rt.capabilities
  case rt.kind
  of repSeq:
    rt.isVector or (not rt.elem.isNil and reprTypeHasLiveVector(rt.elem[]))
  of repArray:
    not rt.elem.isNil and reprTypeHasLiveVector(rt.elem[])
  of repOption:
    not rt.elem.isNil and reprTypeHasLiveVector(rt.elem[])
  of repSigma: rt.sigmaFields.anyIt(reprTypeHasLiveVector(it))
  of repOpaque: rt.recordFields.anyIt(reprTypeHasLiveVector(it.rt))
  of repFunc:
    not rt.checkedDependentVecCallback and
      (reprTypeHasLiveVector(rt.funcDom[]) or
        reprTypeHasLiveVector(rt.funcCod[]))
  else: false

proc reprPlanNeedsInvocationAdapter*(rt: ReprType): bool =
  ## The one "does this position contain a callback that cannot cross
  ## unadapted" decision both boundaries consult (#805 adapter
  ## unification). Derived from the plan fields `classifyReprPlan`
  ## recorded, not re-walked from the checked type: a callback needs
  ## the invocation adapter exactly when its signature carries a
  ## validation obligation its host closure type cannot express --
  ## a length-checked `Vec`, a plain-int scalar domain (Nat
  ## nonnegativity, Bool-as-int canonicality), or a dependent Sigma
  ## length -- anywhere in argument, result, or nested inside
  ## containers, Sigma components, or further callbacks. Those are
  ## precisely the obligations aggregated into `rcapValidate`; an
  ## adapting-but-not-validating child (a codec leaf, whose carrier
  ## checked code transports without inspecting) does not set it, so
  ## a callback over codec leaves alone crosses unadapted while one
  ## also mentioning a validating scalar wraps for that scalar.
  ## Without the adapter, a host callback returning a noncanonical
  ## Bool (or receiving one through a checked lambda it was handed)
  ## is only caught if the value flows to the definition's exit;
  ## consumed internally it was silently accepted. The typed
  ## boundary's adapter plan records this same predicate: an identity
  ## typed plan over such a position delegates the wrapping to the
  ## direct entry, it does not decide the obligation away.
  case rt.kind
  of repFunc:
    rt.checkedDependentVecCallback or rcapValidate in rt.capabilities
  of repSeq, repArray, repOption:
    not rt.elem.isNil and reprPlanNeedsInvocationAdapter(rt.elem[])
  of repSigma:
    rt.sigmaFields.anyIt(reprPlanNeedsInvocationAdapter(it))
  of repOpaque:
    rt.recordFields.anyIt(reprPlanNeedsInvocationAdapter(it.rt))
  else: false

proc litNatIndexPlan*(value: int): NatIndexPlan =
  NatIndexPlan(kind: nipLiteral, literal: value)

proc leafNatIndexPlan*(hostExpr: NimNode): NatIndexPlan =
  NatIndexPlan(kind: nipLeaf, hostExpr: hostExpr)

proc lowerNatIndexPlan*(plan: NatIndexPlan): NimNode =
  ## The single lowering of the index language to checked host
  ## arithmetic. Nil plan lowers to nil (the typed analysis's
  ## fail-closed signal).
  if plan.isNil: return nil
  case plan.kind
  of nipLiteral:
    newLit(plan.literal)
  of nipLeaf, nipHost:
    copyNimTree(plan.hostExpr)
  of nipSucc:
    newCall(bindSym"natIndexSucc", lowerNatIndexPlan(plan.operand))
  of nipAdd:
    newCall(bindSym"natIndexAdd", lowerNatIndexPlan(plan.left),
      lowerNatIndexPlan(plan.right))
  of nipMul:
    newCall(bindSym"natIndexMul", lowerNatIndexPlan(plan.left),
      lowerNatIndexPlan(plan.right))
  of nipMin:
    newCall(bindSym"natIndexMin", lowerNatIndexPlan(plan.left),
      lowerNatIndexPlan(plan.right))
  of nipProject:
    newTree(nnkBracketExpr, lowerNatIndexPlan(plan.base),
      newLit(plan.component))
  of nipIf:
    newTree(nnkIfExpr,
      newTree(nnkElifExpr, copyNimTree(plan.condition),
        lowerNatIndexPlan(plan.thenPlan)),
      newTree(nnkElseExpr, lowerNatIndexPlan(plan.elsePlan)))
  of nipCall:
    var call = newCall(ident(plan.callee))
    for arg in plan.args:
      call.add(lowerNatIndexPlan(arg))
    call
  of nipNatElim:
    # Iterative fold over the scrutinee's host value. The step
    # template's predecessor/induction-hypothesis leaves are the
    # placeholder idents the classifiers recorded; substitute the
    # loop variables for them. The scrutinee is validated
    # nonnegative by its own boundary position before this runs;
    # a negative host value folds zero times and mismatches any
    # honest length, so rejection is preserved.
    let acc = genSym(nskVar, "eponymNatElimAcc")
    let kVar = genSym(nskVar, "eponymNatElimK")
    let scrut = genSym(nskVar, "eponymNatElimScrut")
    let kName = if plan.elimPlaceholderNames.len > 0 and
        plan.elimPlaceholderNames[0].len > 0:
        plan.elimPlaceholderNames[0] else: "eponymNatElimK"
    let ihName = if plan.elimPlaceholderNames.len > 1 and
        plan.elimPlaceholderNames[1].len > 0:
        plan.elimPlaceholderNames[1] else: "eponymNatElimIh"
    proc substElimPlaceholders(node: NimNode): NimNode =
      if node.kind == nnkIdent:
        if $node == kName: return copyNimTree(kVar)
        if $node == ihName: return copyNimTree(acc)
        return copyNimTree(node)
      result = copyNimNode(node)
      for child in node:
        result.add(substElimPlaceholders(child))
    let stepCode = substElimPlaceholders(lowerNatIndexPlan(plan.elimStep))
    newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newTree(nnkVarSection, newTree(nnkIdentDefs, acc, newEmptyNode(),
        lowerNatIndexPlan(plan.elimZero))),
      newTree(nnkVarSection, newTree(nnkIdentDefs, scrut,
        newEmptyNode(), lowerNatIndexPlan(plan.elimScrut))),
      newTree(nnkVarSection, newTree(nnkIdentDefs, kVar, newEmptyNode(),
        newLit(0))),
      newTree(nnkWhileStmt,
        newTree(nnkInfix, ident"<", copyNimTree(kVar),
          copyNimTree(scrut)),
        newStmtList(
          newTree(nnkAsgn, copyNimTree(acc), stepCode),
          newTree(nnkAsgn, copyNimTree(kVar),
            newTree(nnkInfix, ident"+", copyNimTree(kVar),
              newLit(1))))),
      copyNimTree(acc)))
  of nipOptionElim:
    # Case over the scrutinee's host Option value; the some
    # branch's element placeholder substitutes the unwrapped
    # element, canonicalized when the element is Bool.
    let scrut = genSym(nskLet, "eponymOptionElimScrut")
    let elem = newTree(nnkDotExpr, copyNimTree(scrut), ident"get")
    let elemCode = if plan.elimElemIsBool:
        newCall(ident"ord", elem)
      else:
        elem
    let xName = if plan.elimPlaceholderNames.len > 0 and
        plan.elimPlaceholderNames[0].len > 0:
        plan.elimPlaceholderNames[0] else: "eponymOptionElimX"
    proc substOptionPlaceholder(node: NimNode): NimNode =
      if node.kind == nnkIdent:
        if $node == xName: return copyNimTree(elemCode)
        return copyNimTree(node)
      result = copyNimNode(node)
      for child in node:
        result.add(substOptionPlaceholder(child))
    let someCode = substOptionPlaceholder(
      lowerNatIndexPlan(plan.elimStep))
    newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newTree(nnkLetSection, newTree(nnkIdentDefs, scrut,
        newEmptyNode(), lowerNatIndexPlan(plan.elimScrut))),
      newTree(nnkIfExpr,
        newTree(nnkElifExpr,
          newTree(nnkDotExpr, copyNimTree(scrut), ident"isSome"),
          someCode),
        newTree(nnkElseExpr, lowerNatIndexPlan(plan.elimZero)))))
  of nipSeqElim:
    # Right fold over the scrutinee's host seq value, iterated
    # back to front so the induction hypothesis is the fold of
    # the tail exactly as `listElim`/`vecElim` recurse. The
    # vecElim tail-length placeholder is the remaining length;
    # the tail value placeholder (#581 Gate 3) substitutes the
    # suffix slice, materializing the tail carrier a payload
    # mention in the step consumes.
    let acc = genSym(nskVar, "eponymSeqElimAcc")
    let scrut = genSym(nskLet, "eponymSeqElimScrut")
    let pos = genSym(nskVar, "eponymSeqElimPos")
    let elem = newTree(nnkBracketExpr, copyNimTree(scrut),
      copyNimTree(pos))
    let elemCode = if plan.elimElemIsBool:
        newCall(ident"ord", elem)
      else:
        elem
    let tailLen = newTree(nnkInfix, ident"-",
      newTree(nnkInfix, ident"-",
        newTree(nnkDotExpr, copyNimTree(scrut), ident"len"),
        copyNimTree(pos)),
      newLit(1))
    let xName = if plan.elimPlaceholderNames.len > 0 and
        plan.elimPlaceholderNames[0].len > 0:
        plan.elimPlaceholderNames[0] else: "eponymSeqElimX"
    let ihName = if plan.elimPlaceholderNames.len > 1 and
        plan.elimPlaceholderNames[1].len > 0:
        plan.elimPlaceholderNames[1] else: "eponymSeqElimIh"
    # Only vecElim records a tail-length placeholder (role I,
    # third name); the tail value placeholder (role Tail) is
    # listElim's third name and vecElim's fourth, and must never
    # substitute the tail length.
    let iName = if plan.elimPlaceholderNames.len > 2 and
        plan.elimPlaceholderNames[2].endsWith("I"):
        plan.elimPlaceholderNames[2] else: "eponymSeqElimI"
    let tailName = if plan.elimPlaceholderNames.len > 3 and
        plan.elimPlaceholderNames[3].endsWith("Tail"):
        plan.elimPlaceholderNames[3]
      elif plan.elimPlaceholderNames.len > 2 and
          plan.elimPlaceholderNames[2].endsWith("Tail"):
        plan.elimPlaceholderNames[2]
      else: "eponymSeqElimTail"
    let tailSlice = newTree(nnkBracketExpr, copyNimTree(scrut),
      newTree(nnkInfix, ident"..^",
        newTree(nnkInfix, ident"+", copyNimTree(pos), newLit(1)),
        newLit(1)))
    proc substSeqPlaceholders(node: NimNode): NimNode =
      if node.kind == nnkIdent:
        if $node == xName: return copyNimTree(elemCode)
        if $node == ihName: return copyNimTree(acc)
        if $node == iName: return copyNimTree(tailLen)
        if $node == tailName: return copyNimTree(tailSlice)
        return copyNimTree(node)
      result = copyNimNode(node)
      for child in node:
        result.add(substSeqPlaceholders(child))
    let stepCode = substSeqPlaceholders(lowerNatIndexPlan(plan.elimStep))
    newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newTree(nnkVarSection, newTree(nnkIdentDefs, acc, newEmptyNode(),
        lowerNatIndexPlan(plan.elimZero))),
      newTree(nnkLetSection, newTree(nnkIdentDefs, scrut,
        newEmptyNode(), lowerNatIndexPlan(plan.elimScrut))),
      newTree(nnkVarSection, newTree(nnkIdentDefs, pos, newEmptyNode(),
        newTree(nnkInfix, ident"-",
          newTree(nnkDotExpr, copyNimTree(scrut), ident"len"),
          newLit(1)))),
      newTree(nnkWhileStmt,
        newTree(nnkInfix, ident">=", copyNimTree(pos), newLit(0)),
        newStmtList(
          newTree(nnkAsgn, copyNimTree(acc), stepCode),
          newTree(nnkAsgn, copyNimTree(pos),
            newTree(nnkInfix, ident"-", copyNimTree(pos),
              newLit(1))))),
      copyNimTree(acc)))

var elimPlanCounter {.compileTime.} = 0

proc freshElimPlaceholderNames*(head: string): seq[string] =
  ## Unique step placeholder names per eliminator node (#581), in
  ## plan role order. Fixed names captured an outer fold's
  ## predecessor/induction-hypothesis/element leaves when a nested
  ## fold's step referenced them, so every classifier (checked
  ## term, plan template, typed surface) mints fresh names here
  ## and records them on the plan for `lowerNatIndexPlan`.
  let id = elimPlanCounter
  inc elimPlanCounter
  proc nm(role: string): string = "eponymElimPlan" & $id & role
  case head
  of "natElim": @[nm("K"), nm("Ih")]
  of "optionElim": @[nm("X")]
  of "listElim": @[nm("X"), nm("Ih"), nm("Tail")]
  of "vecElim": @[nm("X"), nm("Ih"), nm("I"), nm("Tail")]
  else: @[]

proc isElimPlaceholderName*(name: string): bool =
  ## A step placeholder leaf (fresh, descriptor, or legacy fixed
  ## spelling) substituting the canonical carrier.
  name in ["eponymSeqElimX", "eponymOptionElimX",
      "eponymNatElimIh", "eponymNatElimK", "eponymSeqElimIh",
      "eponymSeqElimI", "eponymSeqElimTail"] or
    ((name.startsWith("eponymElimPlan") or
      name.startsWith("eponymDescriptorElim")) and
     (name.endsWith("X") or name.endsWith("Ih") or
      name.endsWith("K") or name.endsWith("I") or
      name.endsWith("Tail")))

proc elimIndexPlan*(head: string, zero, step, scrut: NatIndexPlan,
    elemIsBool: bool,
    placeholderNames: seq[string] = @[]): NatIndexPlan =
  if head == "optionElim":
    NatIndexPlan(kind: nipOptionElim, elimZero: zero,
      elimStep: step, elimScrut: scrut, elimElemIsBool: elemIsBool,
      elimPlaceholderNames: placeholderNames)
  else:
    NatIndexPlan(kind: nipSeqElim, elimZero: zero,
      elimStep: step, elimScrut: scrut, elimElemIsBool: elemIsBool,
      elimPlaceholderNames: placeholderNames)

proc descriptorElimCode*(expr: RuntimeNatIndexExpr,
    zeroCode, stepCode, scrutCode: NimNode): NimNode =
  ## Lower one descriptor eliminator index (#581 Gate 3) through
  ## the shared index plan: each evaluation site (construction,
  ## typed/direct validation, eliminator, Value codec) evaluates
  ## the zero/step/scrutinee subexpressions in its own leaf
  ## environment -- step placeholders as their recorded unique
  ## idents -- and this is the one fold lowering they share with
  ## signature-side eliminator indices. `eqElim` is its base.
  if expr.elimHead == "eqElim":
    return zeroCode
  let zero = leafNatIndexPlan(zeroCode)
  let step = leafNatIndexPlan(stepCode)
  let scrut = leafNatIndexPlan(scrutCode)
  let plan = case expr.elimHead
    of "natElim":
      NatIndexPlan(kind: nipNatElim, elimZero: zero,
        elimStep: step, elimScrut: scrut,
        elimPlaceholderNames: expr.elimPlaceholderNames)
    of "optionElim":
      NatIndexPlan(kind: nipOptionElim, elimZero: zero,
        elimStep: step, elimScrut: scrut,
        elimElemIsBool: expr.elimElemIsBool,
        elimPlaceholderNames: expr.elimPlaceholderNames)
    else:
      NatIndexPlan(kind: nipSeqElim, elimZero: zero,
        elimStep: step, elimScrut: scrut,
        elimElemIsBool: expr.elimElemIsBool,
        elimPlaceholderNames: expr.elimPlaceholderNames)
  lowerNatIndexPlan(plan)

proc classifyTermNatIndex(ctx: var CodegenCtx, indexTerm: Term,
                          env: seq[NimNode]): NatIndexPlan =
  ## Classify a checked Vec length index term into the shared plan
  ## against the boundary-check environment (#805). The arithmetic
  ## index language — literals, denoted binders, `suc`/`add`/`mul`/`natMin`,
  ## and `fst`/`snd` projections of denoted Sigma values — classifies
  ## directly. It must not depend on whether the definition body
  ## happens to call `add` or `mul`: those callees are registered for
  ## compilation from the body closure, so a signature-only `mul(n, m)`
  ## index previously failed closed while the identical typed boundary
  ## admitted it. Any other index shape (a conditional, a defined
  ## function) falls back to compiling the term itself, which succeeds
  ## exactly when its callees are compiled definitions over denoted
  ## binders.
  if indexTerm.isNil:
    raise newException(CgUnsupported, "nil Vec length index")
  case indexTerm.kind
  of tV:
    if indexTerm.idx < 0 or indexTerm.idx >= env.len:
      raise newException(CgUnsupported,
        "Vec length index binder out of range")
    return leafNatIndexPlan(copyNimTree(env[indexTerm.idx]))
  of tNatLit:
    return litNatIndexPlan(indexTerm.natLitVal)
  of tR:
    if indexTerm.refId in ctx.refs and
        ctx.refs[indexTerm.refId].name == "zero":
      return litNatIndexPlan(0)
  of tFst, tSnd:
    return NatIndexPlan(kind: nipProject,
      base: classifyTermNatIndex(ctx, indexTerm.sub, env),
      component: if indexTerm.kind == tFst: 0 else: 1)
  of tApp:
    var head = indexTerm
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if not head.isNil and head.kind == tR and head.refId in ctx.refs:
      let name = ctx.refs[head.refId].name
      if name == "suc" and args.len == 1:
        return NatIndexPlan(kind: nipSucc,
          operand: classifyTermNatIndex(ctx, args[0], env))
      if name in ["add", "mul", "natMin"] and args.len == 2:
        let left = classifyTermNatIndex(ctx, args[0], env)
        let right = classifyTermNatIndex(ctx, args[1], env)
        if name == "add":
          return NatIndexPlan(kind: nipAdd, left: left, right: right)
        if name == "mul":
          return NatIndexPlan(kind: nipMul, left: left, right: right)
        return NatIndexPlan(kind: nipMin, left: left, right: right)
      if name == "boolElim" and args.len == 4:
        # Conditional length: branches classify in the index
        # language; the condition is the denoted Bool scrutinee,
        # compared against zero when it is a canonical-carrier
        # eliminator placeholder (Bool element / induction
        # hypothesis), and compiled as before otherwise.
        let thenPlan = classifyTermNatIndex(ctx, args[1], env)
        let elsePlan = classifyTermNatIndex(ctx, args[2], env)
        var condition: NimNode
        if args[3].kind == tV and args[3].idx >= 0 and
            args[3].idx < env.len and
            env[args[3].idx].kind in {nnkIdent, nnkSym} and
            isElimPlaceholderName($env[args[3].idx]):
          condition = newTree(nnkInfix, ident"!=",
            copyNimTree(env[args[3].idx]), newLit(0))
        else:
          condition = cgRepr(ctx, args[3], env)
          if not ctx.hasNativeBoolMapping:
            condition = newTree(nnkInfix, ident"!=", condition,
              newLit(0))
        return NatIndexPlan(kind: nipIf, condition: condition,
          thenPlan: thenPlan, elsePlan: elsePlan)
      let elim = ctx.natElimIndexParts(indexTerm)
      if elim.resultName in ["Nat", "elim"]:
        # Eliminator-computed length (#581 Gate 3): classify the
        # fold into the shared plan instead of compiling the term,
        # so both boundaries evaluate the same obligation. The
        # step environment prepends ih/k placeholder leaves.
        let names = freshElimPlaceholderNames("natElim")
        let stepEnv = @[ident(names[1]), ident(names[0])] & env
        return NatIndexPlan(kind: nipNatElim,
          elimZero: classifyTermNatIndex(ctx, elim.zero, env),
          elimStep: classifyTermNatIndex(ctx, elim.stepBody, stepEnv),
          elimScrut: classifyTermNatIndex(ctx, elim.scrut, env),
          elimPlaceholderNames: names)
      let otherElim = ctx.elimIndexParts(indexTerm)
      if otherElim.head == "eqElim":
        # Every Eq proof computes to refl: the index is the base.
        return classifyTermNatIndex(ctx, otherElim.zero, env)
      if otherElim.head != "":
        if not ctx.payloadIndexArgTerm(otherElim.scrut):
          raise newException(CgUnsupported,
            otherElim.head & " index scrutinee is not a denoted " &
            "container value or compound payload over denoted " &
            "values the boundary already holds")
        if otherElim.elemIsGeneric and
            elimStepMentionsElem(otherElim):
          raise newException(CgUnsupported,
            otherElim.head & " index step mentions a generic " &
            "element whose host carrier is not known")
        proc scrutPlan(t: Term): NatIndexPlan =
          case t.kind
          of tV:
            if t.idx < 0 or t.idx >= env.len:
              raise newException(CgUnsupported,
                "eliminator index scrutinee binder out of range")
            leafNatIndexPlan(copyNimTree(env[t.idx]))
          of tFst, tSnd:
            NatIndexPlan(kind: nipProject, base: scrutPlan(t.sub),
              component: if t.kind == tFst: 0 else: 1)
          else:
            nil
        var scrutPlanValue = scrutPlan(otherElim.scrut)
        if scrutPlanValue.isNil:
          # Compound scrutinee (#581 Gate 3): compile the
          # constructor/defined-function application over the
          # denoted carriers the boundary holds.
          scrutPlanValue = leafNatIndexPlan(
            cgRepr(ctx, otherElim.scrut, env))
        let names = freshElimPlaceholderNames(otherElim.head)
        let stepEnv = case otherElim.head
          of "optionElim": @[ident(names[0])] & env
          of "listElim": @[ident(names[1]), ident(names[2]),
            ident(names[0])] & env
          else: @[ident(names[1]), ident(names[3]),
            ident(names[0]), ident(names[2])] & env
        return elimIndexPlan(otherElim.head,
          classifyTermNatIndex(ctx, otherElim.zero, env),
          classifyTermNatIndex(ctx, otherElim.stepBody, stepEnv),
          scrutPlanValue, otherElim.elemIsBool, names)
  else:
    discard
  NatIndexPlan(kind: nipHost, hostExpr: cgRepr(ctx, indexTerm, env))

proc sigmaMarkerPlanName*(refId: int): string =
  ## Placeholder leaf name for a Sigma/Pi bound value in a recorded
  ## index-plan template (#805 Gate 1). The adapter registers its
  ## placeholder under this name when it descends into the dependent
  ## component/codomain, so template resolution needs no surface AST.
  "eponymSigmaMarker" & $(-refId)

proc classifyIndexTemplate(ctx: CodegenCtx, indexTerm: Term,
    binderPos: int, binderNames: seq[string],
    binderTypes: seq[Term] = @[]): NatIndexPlan

proc classifyBoolCanonicalTemplate(ctx: CodegenCtx, term: Term,
    binderPos: int, binderNames: seq[string]): NatIndexPlan

proc indexTemplateBinderLeaf(binderPos: int, binderNames: seq[string],
    idx: int): NimNode =
  let binder = binderPos - 1 - idx
  if binder < 0 or binder >= binderNames.len: return nil
  let name = binderNames[binder].strip()
  if name in ["", "_"]: return nil
  ident(name)

proc calleeIndexArgKeep(ctx: CodegenCtx, refId: int,
    argCount: int): seq[bool] =
  ## Which application arguments of an index-helper call are runtime
  ## arguments of its compiled representation proc (#805 Gate 1):
  ## `Univ` type arguments and erased (q0) arguments are not -- a
  ## generic helper in a signature index (`Vec[Bool, twice[Nat](n)]`)
  ## records only its value arguments in the plan template, and the
  ## adapter calls the compiled proc, whose retained generic
  ## parameters Nim infers from those value arguments (a retained
  ## parameter is mentioned in a runtime formal, #866; a phantom one
  ## was dropped from the proc). Unknown callee shapes keep every
  ## argument, exactly as before.
  result = @[]
  for _ in 0 ..< argCount: result.add(true)
  if refId in ctx.inlineGenericDefs:
    var ty = ctx.inlineGenericDefs[refId].tyTm
    var i = 0
    while not ty.isNil and ty.kind == tPi and i < argCount:
      if ctx.isUniverseDomain(ty.dom) or ty.qty == q0:
        result[i] = false
      inc i
      ty = ty.scope.bdy
  elif refId in ctx.refs and ctx.refs[refId].kind == cgkDefn:
    let quantities = ctx.refs[refId].piQuantities
    let typeBinders = ctx.refs[refId].piIsTypeBinder
    for i in 0 ..< min(argCount, quantities.len):
      if quantities[i] == q0 or
          (i < typeBinders.len and typeBinders[i]):
        result[i] = false

proc elimTemplateScrutPlan(ctx: CodegenCtx, t: Term, binderPos: int,
    binderNames: seq[string]): NatIndexPlan =
  ## Denoted container scrutinee template: binder/marker leaf or a
  ## projection chain rooted at one. Nil otherwise.
  if t.isNil: return nil
  case t.kind
  of tV:
    let leaf = indexTemplateBinderLeaf(binderPos, binderNames, t.idx)
    if leaf.isNil: return nil
    leafNatIndexPlan(leaf)
  of tR:
    if t.refId <= sigmaMarkerRefId:
      leafNatIndexPlan(ident(sigmaMarkerPlanName(t.refId)))
    else:
      nil
  of tFst, tSnd:
    let base = elimTemplateScrutPlan(ctx, t.sub, binderPos,
      binderNames)
    if base.isNil: return nil
    NatIndexPlan(kind: nipProject, base: base,
      component: if t.kind == tFst: 0 else: 1)
  of tApp:
    # Compound scrutinee (#581 Gate 3): a built-in container
    # constructor or defined-function application over denoted
    # binders, recorded as a carrier-building host template /
    # recorded call the adapter resolves like a defined index.
    var head = t
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tR or head.refId notin ctx.refs:
      return nil
    let entry = ctx.refs[head.refId]
    if entry.kind == cgkCtor and
        entry.name in ["cons", "nil", "some", "none"] and
        args.len >= 1:
      let elemIsBool = not args[0].isNil and args[0].kind == tR and
        args[0].refId in ctx.refs and
        ctx.refs[args[0].refId].name == "Bool"
      let elemIsNat = not args[0].isNil and args[0].kind == tR and
        args[0].refId in ctx.refs and
        ctx.refs[args[0].refId].name == "Nat"
      proc elemPlan(value: Term): NatIndexPlan =
        if elemIsBool:
          classifyBoolCanonicalTemplate(ctx, value, binderPos,
            binderNames)
        elif elemIsNat:
          classifyIndexTemplate(ctx, value, binderPos, binderNames)
        else:
          elimTemplateScrutPlan(ctx, value, binderPos, binderNames)
      var ctorExpr = RuntimeNatIndexExpr(kind: rnieConstructor,
        ctorName: entry.name, ctorElemIsBool: elemIsBool,
        ctorElemIsPayload: not elemIsNat and not elemIsBool)
      var argCodes: seq[NimNode] = @[]
      case entry.name
      of "cons":
        # List cons A x xs / Vec cons A n x xs.
        let valueOffset = if args.len == 4: 2
          elif args.len == 3: 1 else: -1
        if valueOffset < 0: return nil
        ctorExpr.ctorFamilyName = if valueOffset == 2: "Vec"
          else: "List"
        let elem = elemPlan(args[valueOffset])
        let tail = elimTemplateScrutPlan(ctx, args[valueOffset + 1],
          binderPos, binderNames)
        if elem.isNil or tail.isNil: return nil
        argCodes = @[lowerNatIndexPlan(elem),
          lowerNatIndexPlan(tail)]
      of "nil":
        if args.len != 1: return nil
        ctorExpr.ctorFamilyName = "List"
      of "some":
        if args.len != 2: return nil
        ctorExpr.ctorFamilyName = "Option"
        let elem = elemPlan(args[1])
        if elem.isNil: return nil
        argCodes = @[lowerNatIndexPlan(elem)]
      of "none":
        if args.len != 1 or ctorExpr.ctorElemIsPayload:
          return nil
        ctorExpr.ctorFamilyName = "Option"
      else:
        return nil
      let built = descriptorConstructorCode(ctorExpr, argCodes,
        ctx.hasNativeBoolMapping)
      if built.isNil: return nil
      return leafNatIndexPlan(built)
    if entry.kind == cgkDefn:
      var plan = NatIndexPlan(kind: nipCall, callee: entry.name,
        calleeIsDefName: true)
      let keep = ctx.calleeIndexArgKeep(head.refId, args.len)
      for i, arg in args:
        if not keep[i]: continue
        var argPlan = elimTemplateScrutPlan(ctx, arg, binderPos,
          binderNames)
        if argPlan.isNil:
          argPlan = classifyIndexTemplate(ctx, arg, binderPos,
            binderNames)
        if argPlan.isNil: return nil
        plan.args.add(argPlan)
      return plan
    nil
  else:
    nil

proc elimStepBinderNames(head: string,
    names: seq[string]): seq[string] =
  ## Placeholder binder names a container-eliminator step
  ## classifies under, in binder-introduction order, from the
  ## plan role-order names `freshElimPlaceholderNames` minted.
  case head
  of "optionElim": @[names[0]]
  of "listElim": @[names[0], names[2], names[1]]
  of "vecElim": @[names[2], names[0], names[3], names[1]]
  else: @[]

proc classifyBoolIndexTemplate(ctx: CodegenCtx, term: Term,
    binderPos: int, binderNames: seq[string]): NimNode =
  ## Classify a checked Bool index subterm into a condition template
  ## (#805 Gate 1): a denoted binder/marker, a projection leaf, the
  ## literal constructors, `not`/`and`/`or`, or a nested conditional,
  ## with leaves as binder-name/marker placeholder idents -- the same
  ## condition language the typed surface classifier admitted, so
  ## recording it in the plan changes no admission. Nil outside it
  ## (a defined Bool function condition stays with the bounded
  ## surface fallback, which also rejects it there).
  if term.isNil: return nil
  case term.kind
  of tV:
    let leaf = indexTemplateBinderLeaf(binderPos, binderNames,
      term.idx)
    if leaf.isNil: return nil
    # A container element in condition position is a Bool element:
    # its placeholder substitutes the canonical carrier, so the
    # condition compares against zero.
    if isElimPlaceholderName($leaf):
      return newTree(nnkInfix, ident"!=", leaf, newLit(0))
    return leaf
  of tR:
    if term.refId <= sigmaMarkerRefId:
      return ident(sigmaMarkerPlanName(term.refId))
    if term.refId in ctx.refs and
        ctx.refs[term.refId].name in ["true", "false"] and
        ctx.refs[term.refId].kind == cgkCtor and
        ctx.refs[term.refId].famRefId in ctx.refs and
        ctx.refs[ctx.refs[term.refId].famRefId].name == "Bool":
      return ident(ctx.refs[term.refId].name)
    return nil
  of tFst, tSnd:
    let base = classifyIndexTemplate(ctx, term.sub, binderPos,
      binderNames)
    if base.isNil: return nil
    return newTree(nnkBracketExpr, lowerNatIndexPlan(base),
      newLit(if term.kind == tFst: 0 else: 1))
  of tApp:
    var head = term
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tR or head.refId notin ctx.refs:
      return nil
    let name = ctx.refs[head.refId].name
    if name == "not" and args.len == 1:
      let operand = classifyBoolIndexTemplate(ctx, args[0], binderPos,
        binderNames)
      if operand.isNil: return nil
      return newTree(nnkPrefix, ident"not", operand)
    if name in ["and", "or"] and args.len == 2:
      let left = classifyBoolIndexTemplate(ctx, args[0], binderPos,
        binderNames)
      let right = classifyBoolIndexTemplate(ctx, args[1], binderPos,
        binderNames)
      if left.isNil or right.isNil: return nil
      return newTree(nnkInfix, ident(name), left, right)
    if (name == "boolElim" and args.len == 4) or
        (name == "ifThenElse" and args.len in {3, 4}):
      let parts = if name == "boolElim": @[args[3], args[1], args[2]]
                  else: @[args[^3], args[^2], args[^1]]
      let condition = classifyBoolIndexTemplate(ctx, parts[0],
        binderPos, binderNames)
      let thenValue = classifyBoolIndexTemplate(ctx, parts[1],
        binderPos, binderNames)
      let elseValue = classifyBoolIndexTemplate(ctx, parts[2],
        binderPos, binderNames)
      if condition.isNil or thenValue.isNil or elseValue.isNil:
        return nil
      return newTree(nnkIfExpr,
        newTree(nnkElifExpr, condition, thenValue),
        newTree(nnkElseExpr, elseValue))
    if name in ["optionElim", "listElim", "vecElim", "eqElim"]:
      let elim = ctx.elimIndexParts(term)
      if elim.head == "": return nil
      if elim.head == "eqElim":
        return classifyBoolIndexTemplate(ctx, elim.zero, binderPos,
          binderNames)
      if elim.elemIsGeneric and elimStepMentionsElem(elim):
        return nil
      let scrut = elimTemplateScrutPlan(ctx, elim.scrut, binderPos,
        binderNames)
      let zero = classifyBoolCanonicalTemplate(ctx, elim.zero,
        binderPos, binderNames)
      let names = freshElimPlaceholderNames(elim.head)
      let stepNames = elimStepBinderNames(elim.head, names)
      let step = classifyBoolCanonicalTemplate(ctx, elim.stepBody,
        binderPos + stepNames.len, binderNames & stepNames)
      if scrut.isNil or zero.isNil or step.isNil: return nil
      return newTree(nnkInfix, ident"!=",
        lowerNatIndexPlan(elimIndexPlan(elim.head, zero, step,
          scrut, elim.elemIsBool, names)),
        newLit(0))
    if name == "natElim":
      # Eliminator-computed Bool condition (#581 Gate 3): fold in
      # the canonical carrier through the shared plan.
      let elim = ctx.natElimIndexParts(term)
      if elim.resultName notin ["Bool", "elim"]: return nil
      let zero = classifyBoolCanonicalTemplate(ctx, elim.zero,
        binderPos, binderNames)
      let names = freshElimPlaceholderNames("natElim")
      let step = classifyBoolCanonicalTemplate(ctx, elim.stepBody,
        binderPos + 2, binderNames & names)
      let scrut = classifyIndexTemplate(ctx, elim.scrut, binderPos,
        binderNames)
      if zero.isNil or step.isNil or scrut.isNil: return nil
      return newTree(nnkInfix, ident"!=",
        lowerNatIndexPlan(NatIndexPlan(kind: nipNatElim,
          elimZero: zero, elimStep: step, elimScrut: scrut,
          elimPlaceholderNames: names)),
        newLit(0))
    return nil
  else:
    return nil

proc classifyBoolCanonicalTemplate(ctx: CodegenCtx, term: Term,
    binderPos: int, binderNames: seq[string]): NatIndexPlan =
  ## Classify a checked Bool subterm as a defined-function argument
  ## template in the canonical carrier (#805 Gate 1), mirroring the
  ## surface Bool family-index lowering: binder/marker/projection
  ## leaves through `ord`, `not` and conditionals through the checked
  ## helpers, a defined Bool function as a recorded call. Nil
  ## outside that language.
  if term.isNil: return nil
  case term.kind
  of tV:
    let leaf = indexTemplateBinderLeaf(binderPos, binderNames, term.idx)
    if leaf.isNil: return nil
    return leafNatIndexPlan(newCall(ident"ord", leaf))
  of tR:
    if term.refId <= sigmaMarkerRefId:
      return leafNatIndexPlan(newCall(ident"ord",
        ident(sigmaMarkerPlanName(term.refId))))
    if term.refId in ctx.refs and
        ctx.refs[term.refId].name in ["true", "false"] and
        ctx.refs[term.refId].kind == cgkCtor and
        ctx.refs[term.refId].famRefId in ctx.refs and
        ctx.refs[ctx.refs[term.refId].famRefId].name == "Bool":
      return litNatIndexPlan(
        if ctx.refs[term.refId].name == "true": 1 else: 0)
    return nil
  of tFst, tSnd:
    let base = classifyIndexTemplate(ctx, term.sub, binderPos,
      binderNames)
    if base.isNil: return nil
    return leafNatIndexPlan(newCall(ident"ord",
      newTree(nnkBracketExpr, lowerNatIndexPlan(base),
        newLit(if term.kind == tFst: 0 else: 1))))
  of tApp:
    var head = term
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if head.isNil or head.kind != tR or head.refId notin ctx.refs:
      return nil
    let name = ctx.refs[head.refId].name
    if name == "not" and args.len == 1:
      let operand = classifyBoolCanonicalTemplate(ctx, args[0],
        binderPos, binderNames)
      if operand.isNil: return nil
      return leafNatIndexPlan(newCall(bindSym"boolIndexNot",
        lowerNatIndexPlan(operand)))
    if (name == "boolElim" and args.len == 4) or
        (name == "ifThenElse" and args.len in {3, 4}):
      let parts = if name == "boolElim": @[args[3], args[1], args[2]]
                  else: @[args[^3], args[^2], args[^1]]
      let condition = classifyBoolCanonicalTemplate(ctx, parts[0],
        binderPos, binderNames)
      let thenValue = classifyBoolCanonicalTemplate(ctx, parts[1],
        binderPos, binderNames)
      let elseValue = classifyBoolCanonicalTemplate(ctx, parts[2],
        binderPos, binderNames)
      if condition.isNil or thenValue.isNil or elseValue.isNil:
        return nil
      return leafNatIndexPlan(newCall(bindSym"natIndexCond",
        lowerNatIndexPlan(condition), lowerNatIndexPlan(thenValue),
        lowerNatIndexPlan(elseValue)))
    if name in ["optionElim", "listElim", "vecElim", "eqElim"]:
      let elim = ctx.elimIndexParts(term)
      if elim.head == "": return nil
      if elim.head == "eqElim":
        return classifyBoolCanonicalTemplate(ctx, elim.zero,
          binderPos, binderNames)
      if elim.elemIsGeneric and elimStepMentionsElem(elim):
        return nil
      let scrut = elimTemplateScrutPlan(ctx, elim.scrut, binderPos,
        binderNames)
      let zero = classifyBoolCanonicalTemplate(ctx, elim.zero,
        binderPos, binderNames)
      let names = freshElimPlaceholderNames(elim.head)
      let stepNames = elimStepBinderNames(elim.head, names)
      let step = classifyBoolCanonicalTemplate(ctx, elim.stepBody,
        binderPos + stepNames.len, binderNames & stepNames)
      if scrut.isNil or zero.isNil or step.isNil: return nil
      return elimIndexPlan(elim.head, zero, step, scrut,
        elim.elemIsBool, names)
    if name == "natElim":
      let elim = ctx.natElimIndexParts(term)
      if elim.resultName notin ["Bool", "elim"]: return nil
      let zero = classifyBoolCanonicalTemplate(ctx, elim.zero,
        binderPos, binderNames)
      let names = freshElimPlaceholderNames("natElim")
      let step = classifyBoolCanonicalTemplate(ctx, elim.stepBody,
        binderPos + 2, binderNames & names)
      let scrut = classifyIndexTemplate(ctx, elim.scrut, binderPos,
        binderNames)
      if zero.isNil or step.isNil or scrut.isNil: return nil
      return NatIndexPlan(kind: nipNatElim, elimZero: zero,
        elimStep: step, elimScrut: scrut,
        elimPlaceholderNames: names)
    if ctx.refs[head.refId].kind == cgkDefn and args.len >= 1 and
        name notin ["suc", "add", "mul", "natMin", "not", "and", "or",
                    "boolElim", "ifThenElse", "natElim",
                    "optionElim", "listElim", "vecElim", "eqElim"]:
      var plan = NatIndexPlan(kind: nipCall, callee: name,
        calleeIsDefName: true, resultIsBool: true)
      let keep = ctx.calleeIndexArgKeep(head.refId, args.len)
      for i, arg in args:
        if not keep[i]: continue
        var argPlan = classifyIndexTemplate(ctx, arg, binderPos,
          binderNames)
        if argPlan.isNil:
          argPlan = classifyBoolCanonicalTemplate(ctx, arg, binderPos,
            binderNames)
        if argPlan.isNil: return nil
        plan.args.add(argPlan)
      return plan
    return nil
  else:
    return nil

proc classifyIndexTemplate(ctx: CodegenCtx, indexTerm: Term,
    binderPos: int, binderNames: seq[string],
    binderTypes: seq[Term]): NatIndexPlan =
  ## Classify a checked Vec length index term into a denotation
  ## template against the recorded binder environment (#805 Gate 1):
  ## the arithmetic index language (literals, denoted binders,
  ## `suc`/`add`/`mul`/`natMin`, `fst`/`snd` projections, Sigma/Pi
  ## markers), a `boolElim`/`ifThenElse` conditional over a recorded
  ## Bool condition, and a defined-function call with its callee
  ## definition recorded -- leaves as binder-name/marker placeholder
  ## idents throughout. Nil outside that language: the typed surface
  ## classifier remains the bounded fallback there, exactly the
  ## shapes it already admitted.
  if indexTerm.isNil: return nil
  case indexTerm.kind
  of tV:
    let binder = binderPos - 1 - indexTerm.idx
    if binder < 0 or binder >= binderNames.len: return nil
    let name = binderNames[binder].strip()
    if name in ["", "_"]: return nil
    return leafNatIndexPlan(ident(name))
  of tNatLit:
    return litNatIndexPlan(indexTerm.natLitVal)
  of tR:
    if indexTerm.refId <= sigmaMarkerRefId:
      return leafNatIndexPlan(ident(sigmaMarkerPlanName(indexTerm.refId)))
    if indexTerm.refId in ctx.refs and
        ctx.refs[indexTerm.refId].name == "zero":
      return litNatIndexPlan(0)
    return nil
  of tFst, tSnd:
    let base = classifyIndexTemplate(ctx, indexTerm.sub, binderPos,
      binderNames)
    if base.isNil: return nil
    return NatIndexPlan(kind: nipProject, base: base,
      component: if indexTerm.kind == tFst: 0 else: 1)
  of tApp:
    var head = indexTerm
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    if not head.isNil and head.kind == tV:
      # A runtime function binder may define a Vec length, e.g.
      # `xs: Vec[A, sizeOf n]` where `sizeOf: Nat -> Nat`. Keep the
      # callable in the recorded plan so the typed adapter resolves it
      # through the same binder overrides used for ordinary leaves.
      # Restrict arguments to this Nat-index language; callable indices
      # must be fully applied first-order Nat telescopes and unsupported
      # dependent callable results remain fail-closed.
      let callee = indexTemplateBinderLeaf(binderPos, binderNames,
        head.idx)
      if callee.isNil: return nil
      let binder = binderPos - 1 - head.idx
      if binder < 0 or binder >= binderTypes.len or args.len == 0:
        return nil
      var functionType = binderTypes[binder]
      template isNatType(t: Term): bool =
        not t.isNil and t.kind == tR and t.refId in ctx.refs and
          ctx.refs[t.refId].name == "Nat"
      # Accept a fully applied, first-order Nat telescope. Keep the
      # result and every explicit domain in Nat; callable/dependent
      # payload indices continue to fail closed here.
      if args.len == 0: return nil
      for arg in args:
        if functionType.isNil or functionType.kind != tPi or
            functionType.qty == q0 or not isNatType(functionType.dom):
          return nil
        functionType = functionType.scope.bdy
      if not isNatType(functionType): return nil
      var plan = NatIndexPlan(kind: nipCall, callee: $callee,
        calleeIsDefName: false)
      for arg in args:
        let argPlan = classifyIndexTemplate(ctx, arg, binderPos,
          binderNames, binderTypes)
        if argPlan.isNil: return nil
        plan.args.add(argPlan)
      return plan
    if not head.isNil and head.kind == tR and head.refId in ctx.refs:
      let name = ctx.refs[head.refId].name
      if name == "suc" and args.len == 1:
        let operand = classifyIndexTemplate(ctx, args[0], binderPos,
          binderNames)
        if operand.isNil: return nil
        return NatIndexPlan(kind: nipSucc, operand: operand)
      if name in ["add", "mul", "natMin"] and args.len == 2:
        let left = classifyIndexTemplate(ctx, args[0], binderPos,
          binderNames)
        let right = classifyIndexTemplate(ctx, args[1], binderPos,
          binderNames)
        if left.isNil or right.isNil: return nil
        if name == "add":
          return NatIndexPlan(kind: nipAdd, left: left, right: right)
        if name == "mul":
          return NatIndexPlan(kind: nipMul, left: left, right: right)
        return NatIndexPlan(kind: nipMin, left: left, right: right)
      if (name == "boolElim" and args.len == 4) or
          (name == "ifThenElse" and args.len in {3, 4}):
        # Conditional length (#805 Gate 1): record the Bool
        # condition template and both branch templates; the adapter
        # resolves placeholders instead of classifying the surface
        # conditional spelling.
        let parts = if name == "boolElim": @[args[3], args[1], args[2]]
                    else: @[args[^3], args[^2], args[^1]]
        let condition = classifyBoolIndexTemplate(ctx, parts[0],
          binderPos, binderNames)
        let thenPlan = classifyIndexTemplate(ctx, parts[1], binderPos,
          binderNames)
        let elsePlan = classifyIndexTemplate(ctx, parts[2], binderPos,
          binderNames)
        if condition.isNil or thenPlan.isNil or elsePlan.isNil:
          return nil
        return NatIndexPlan(kind: nipIf, condition: condition,
          thenPlan: thenPlan, elsePlan: elsePlan)
      if name in ["optionElim", "listElim", "vecElim", "eqElim"]:
        let elim = ctx.elimIndexParts(indexTerm)
        if elim.head == "": return nil
        if elim.head == "eqElim":
          return classifyIndexTemplate(ctx, elim.zero, binderPos,
            binderNames)
        if elim.elemIsGeneric and elimStepMentionsElem(elim):
          return nil
        let scrut = elimTemplateScrutPlan(ctx, elim.scrut,
          binderPos, binderNames)
        let zero = classifyIndexTemplate(ctx, elim.zero, binderPos,
          binderNames)
        let names = freshElimPlaceholderNames(elim.head)
        let stepNames = elimStepBinderNames(elim.head, names)
        let step = classifyIndexTemplate(ctx, elim.stepBody,
          binderPos + stepNames.len, binderNames & stepNames)
        if scrut.isNil or zero.isNil or step.isNil: return nil
        return elimIndexPlan(elim.head, zero, step, scrut,
          elim.elemIsBool, names)
      if name == "natElim":
        # Eliminator-computed length template (#581 Gate 3): the
        # step classifies with predecessor/induction-hypothesis
        # placeholder leaves appended to the binder environment.
        let elim = ctx.natElimIndexParts(indexTerm)
        if elim.resultName notin ["Nat", "elim"]: return nil
        let zero = classifyIndexTemplate(ctx, elim.zero, binderPos,
          binderNames)
        let names = freshElimPlaceholderNames("natElim")
        let step = classifyIndexTemplate(ctx, elim.stepBody,
          binderPos + 2, binderNames & names)
        let scrut = classifyIndexTemplate(ctx, elim.scrut, binderPos,
          binderNames)
        if zero.isNil or step.isNil or scrut.isNil: return nil
        return NatIndexPlan(kind: nipNatElim, elimZero: zero,
          elimStep: step, elimScrut: scrut,
          elimPlaceholderNames: names)
      if ctx.refs[head.refId].kind == cgkDefn and args.len >= 1 and
          name notin ["suc", "add", "mul", "natMin", "not", "and",
                      "or", "boolElim", "ifThenElse", "natElim",
                      "optionElim", "listElim", "vecElim",
                      "eqElim"]:
        # Defined-function index (#805 Gate 1): record the callee
        # definition and argument templates; the adapter resolves
        # the callee to its compiled representation proc and
        # converts Bool arguments by their recorded kinds, exactly
        # as the surface classifier did. An argument outside both
        # the Nat and Bool template languages stays with the
        # bounded surface fallback.
        var plan = NatIndexPlan(kind: nipCall, callee: name,
          calleeIsDefName: true)
        let keep = ctx.calleeIndexArgKeep(head.refId, args.len)
        for i, arg in args:
          if not keep[i]: continue
          var argPlan = classifyIndexTemplate(ctx, arg, binderPos,
            binderNames)
          if argPlan.isNil:
            argPlan = classifyBoolCanonicalTemplate(ctx, arg,
              binderPos, binderNames)
          if argPlan.isNil:
            # Payload compound argument (#581 Gate 3):
            # `length Nat (cons Nat 1 xs)`.
            argPlan = elimTemplateScrutPlan(ctx, arg, binderPos,
              binderNames)
          if argPlan.isNil: return nil
          plan.args.add(argPlan)
        return plan
    return nil
  else:
    return nil

proc annotateIndexPlans(ctx: CodegenCtx, rt: var ReprType,
                        binderPos: int, binderNames: seq[string],
                        binderTypes: seq[Term]) =
  ## Record each Vec node's length denotation in the plan (#805
  ## Gate 1), classified from the checked index term against the
  ## signature's recorded binder environment, so the typed adapter
  ## proves denotation from the plan instead of re-classifying the
  ## surface Vec syntax. Nested Sigma/Pi/record dependence rides the
  ## marker leaves; the binder environment is the signature's.
  case rt.kind
  of repSeq:
    if rt.isVector and not rt.index.isNil:
      rt.indexPlan = classifyIndexTemplate(ctx, rt.index, binderPos,
        binderNames, binderTypes)
    if not rt.elem.isNil:
      annotateIndexPlans(ctx, rt.elem[], binderPos, binderNames, binderTypes)
  of repArray:
    if rt.arrayLen < 0 and not rt.arrayLenTerm.isNil:
      rt.indexPlan = classifyIndexTemplate(ctx, rt.arrayLenTerm,
        binderPos, binderNames, binderTypes)
    if not rt.elem.isNil:
      annotateIndexPlans(ctx, rt.elem[], binderPos, binderNames, binderTypes)
  of repOption:
    if not rt.elem.isNil:
      annotateIndexPlans(ctx, rt.elem[], binderPos, binderNames, binderTypes)
  of repSigma:
    for f in rt.sigmaFields.mitems:
      annotateIndexPlans(ctx, f, binderPos, binderNames, binderTypes)
  of repFunc:
    if not rt.funcDom.isNil:
      annotateIndexPlans(ctx, rt.funcDom[], binderPos, binderNames, binderTypes)
    if not rt.funcCod.isNil:
      annotateIndexPlans(ctx, rt.funcCod[], binderPos, binderNames, binderTypes)
  of repOpaque:
    for f in rt.recordFields.mitems:
      annotateIndexPlans(ctx, f.rt, binderPos, binderNames, binderTypes)
  else: discard

proc cgVecIndexExpr(ctx: var CodegenCtx, indexTerm: Term,
                    env: seq[NimNode]): NimNode =
  ## Evaluate a Vec length index against the boundary-check
  ## environment: classify the checked term into the shared
  ## `NatIndexPlan` and lower it with the one lowering both
  ## boundaries use.
  lowerNatIndexPlan(classifyTermNatIndex(ctx, indexTerm, env))

proc reprTypeHasIndexedFamily(rt: ReprType): bool =
  ## Does the representation contain an indexed-family node anywhere?
  ## Such positions carry the index-validation obligation (#867) the
  ## boundary walk discharges per element.
  case rt.kind
  of repIndexedNat: true
  of repSeq, repArray, repOption:
    not rt.elem.isNil and reprTypeHasIndexedFamily(rt.elem[])
  of repSigma: rt.sigmaFields.anyIt(reprTypeHasIndexedFamily(it))
  of repOpaque: rt.recordFields.anyIt(reprTypeHasIndexedFamily(it.rt))
  of repFunc:
    (not rt.funcDom.isNil and reprTypeHasIndexedFamily(rt.funcDom[])) or
      (not rt.funcCod.isNil and reprTypeHasIndexedFamily(rt.funcCod[]))
  else: false

proc indexedFamilyExpectedIndex(ctx: var CodegenCtx, rt: ReprType,
    mapping: HostRuntimeType, value: NimNode, env: seq[NimNode],
    preQtys: seq[Quantity], markers: SigmaMarkerEnv,
    failureReason: var string): NimNode =
  ## The expected stored index for one indexed-family position,
  ## evaluated against the boundary-check environment: Nat indices
  ## through the shared index language, Bool indices as the canonical
  ## carrier (literal constructor or direct binder, validated when
  ## the binder crosses as plain int). An index mentioning an erased
  ## (quantity-0, non-static) binder has no direct-entry denotation --
  ## the binder is not in the direct ABI -- so the expected index is
  ## the node's own stored index: the descriptor walk still checks
  ## tag, result/child descriptor match, and payloads, and the typed
  ## guard (which sees the declared binder) is the authority for the
  ## index match itself, exactly as for a top-level binder-index
  ## position before containers were admitted.
  if mapping.isRuntimeIndexedFamily and
      not mapping.runtimeIndexedFamilyHasIndex:
    return newLit(0)
  let indexTerm = resolveSigmaMarkers(rt.index, markers)
  var idxVars = initTable[int, bool]()
  collectTVarIndices(indexTerm, idxVars)
  for j in idxVars.keys:
    if j < 0 or j >= env.len:
      failureReason = "indexed-family index outside the " &
        "representation fragment"
      return nil
    if j < preQtys.len and preQtys[j] == q0 and
        not (env[j].kind == nnkIdent and ($env[j]).startsWith("eponymN")):
      return newCall(bindSym"runtimeIndexedFamilyIndex", value)
  if mapping.runtimeIndexedFamilyIndexIsBool:
    # Evaluate the Bool index term (#867: literal, direct binder,
    # projection, `not`, conditional) to the canonical carrier with
    # the same checked helpers the descriptor evaluation uses.
    proc boolIndexCode(context: var CodegenCtx, term: Term): NimNode =
      if term.isNil: return nil
      if term.kind == tR and term.refId in context.refs:
        return newLit(if context.refs[term.refId].name == "true": 1
                      else: 0)
      if term.kind == tV:
        if term.idx < 0 or term.idx >= env.len: return nil
        return context.boolToIndexCode(copyNimTree(env[term.idx]))
      if term.kind in {tFst, tSnd}:
        var path: seq[int] = @[]
        var root = term
        while not root.isNil and root.kind in {tFst, tSnd}:
          path.add(if root.kind == tFst: 0 else: 1)
          root = root.sub
        if not root.isNil and root.kind == tV and
            root.idx >= 0 and root.idx < env.len:
          var projected = copyNimTree(env[root.idx])
          for i in countdown(path.high, 0):
            projected = newTree(nnkBracketExpr, projected,
              newLit(path[i]))
          return context.boolToIndexCode(projected)
        return nil
      if term.kind == tApp:
        var head = term
        var args: seq[Term] = @[]
        while not head.isNil and head.kind == tApp:
          args.add(head.arg)
          head = head.fn
        args.reverse()
        if head.isNil or head.kind != tR or head.refId notin context.refs:
          return nil
        case context.refs[head.refId].name
        of "not":
          if args.len != 1: return nil
          let operand = boolIndexCode(context, args[0])
          if operand.isNil: return nil
          return newCall(bindSym"boolIndexNot", operand)
        of "boolElim":
          if args.len != 4: return nil
          let condition = boolIndexCode(context, args[3])
          let thenIndex = boolIndexCode(context, args[1])
          let elseIndex = boolIndexCode(context, args[2])
          if condition.isNil or thenIndex.isNil or elseIndex.isNil:
            return nil
          return newCall(bindSym"natIndexCond", condition, thenIndex,
            elseIndex)
        of "ifThenElse":
          if args.len notin {3, 4}: return nil
          let condition = boolIndexCode(context, args[^3])
          let thenIndex = boolIndexCode(context, args[^2])
          let elseIndex = boolIndexCode(context, args[^1])
          if condition.isNil or thenIndex.isNil or elseIndex.isNil:
            return nil
          return newCall(bindSym"natIndexCond", condition, thenIndex,
            elseIndex)
        of "natElim", "optionElim", "listElim", "vecElim",
            "eqElim":
          # Eliminator-computed Bool index (#581 Gate 3): compile
          # the fold term and canonicalize its Bool carrier. A
          # container scrutinee must be denoted, as in the plan
          # classifiers, so the boundaries admit the same shapes.
          if context.refs[head.refId].name == "natElim":
            let elim = context.natElimIndexParts(term)
            if elim.resultName notin ["Bool", "elim"]: return nil
          else:
            let elim = context.elimIndexParts(term)
            if elim.head == "": return nil
            if elim.head != "eqElim" and
                (not context.payloadIndexArgTerm(elim.scrut) or
                 (elim.elemIsGeneric and
                  elimStepMentionsElem(elim))):
              return nil
          try:
            return context.boolToIndexCode(cgRepr(context, term, env))
          except CgUnsupported:
            return nil
        else:
          # Bool-result defined-function index (#867): evaluate
          # through the callee's compiled representation proc over
          # the denoted binders, enforcing the canonical carrier.
          if head.refId notin context.reprProcs: return nil
          if context.reprProcs[head.refId].bodyOnlyGeneric: return nil
          var call = newCall(ident(context.reprProcs[head.refId].name))
          let keep = context.calleeIndexArgKeep(head.refId, args.len)
          try:
            for i, arg in args:
              if keep[i]:
                call.add(cgRepr(context, arg, env))
          except CgUnsupported:
            return nil
          return definedIndexCallResultCode(
            context.hasNativeBoolMapping, true, call)
      nil
    let evaluated = boolIndexCode(ctx, indexTerm)
    if not evaluated.isNil:
      return evaluated
    failureReason = "indexed-family Bool index outside the " &
      "representation fragment"
    return nil
  try:
    cgVecIndexExpr(ctx, indexTerm, env)
  except CgUnsupported as e:
    failureReason = "indexed-family index outside the " &
      "representation fragment: " & e.msg
    nil

proc indexedFamilyBoundaryCheck(ctx: var CodegenCtx, rt: ReprType,
    value: NimNode, env: seq[NimNode], preQtys: seq[Quantity],
    markers: SigmaMarkerEnv, failureReason: var string): NimNode =
  ## One indexed-family position's direct-entry check (#867), or nil
  ## with `failureReason` set when the position cannot be planned.
  if rt.identityRef notin ctx.reps:
    failureReason = "indexed-family position has no checked " &
      "representation boundary plan"
    return nil
  let mapping = ctx.reps[rt.identityRef]
  if mapping.isRuntimeIndexedNat and not mapping.isRuntimeIndexedFamily:
    # The legacy same-index family: its validator checks the stored
    # index directly. An erased index binder defers to the typed
    # guard, as above; the legacy node types have no uniform stored
    # index accessor to validate the descriptor against.
    let indexTerm = resolveSigmaMarkers(rt.index, markers)
    var idxVars = initTable[int, bool]()
    collectTVarIndices(indexTerm, idxVars)
    for j in idxVars.keys:
      if j >= 0 and j < env.len and j < preQtys.len and
          preQtys[j] == q0 and
          not (env[j].kind == nnkIdent and
            ($env[j]).startsWith("eponymN")):
        return newStmtList()
    let expected = ctx.indexedFamilyExpectedIndex(rt, mapping, value,
      env, preQtys, markers, failureReason)
    if expected.isNil: return nil
    return newCall(bindSym"validateRuntimeIndexedNatValue", value,
      expected)
  if not mapping.isRuntimeIndexedFamily:
    failureReason = "indexed-family position has no checked " &
      "representation boundary plan"
    return nil
  let expected = ctx.indexedFamilyExpectedIndex(rt, mapping, value,
    env, preQtys, markers, failureReason)
  if expected.isNil: return nil
  var parameterSurfaceTypes: seq[NimNode] = @[]
  if mapping.runtimeIndexedFamilyParameterCount > 0 and
      not rt.checkedType.isNil:
    var head = rt.checkedType
    var args: seq[Term] = @[]
    while head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    for parameterIndex in 0 ..<
        min(mapping.runtimeIndexedFamilyParameterCount, args.len):
      parameterSurfaceTypes.add(
        ctx.indexedParameterSurfaceType(args[parameterIndex]))
  result = ctx.indexedFamilyValidatorCall(mapping, value, expected,
    rt.hostType, parameterSurfaceTypes)
  if result.isNil:
    failureReason = "indexed-family descriptor has no checked " &
      "representation boundary plan"

proc adaptVecCallbackValue(ctx: var CodegenCtx, rt: ReprType,
                           eponymType: Term, value: NimNode,
                           env: seq[NimNode], preQtys: seq[Quantity],
                           typeVars: seq[NimNode],
                           failureReason: var string,
                           markers: SigmaMarkerEnv =
                             initTable[int, int]()): NimNode =
  ## Build an expression yielding `value` validated (and, for callbacks
  ## and containers of callbacks, wrapped) against its checked type.
  ## `env`/`preQtys`/`typeVars` are innermost-first for the context
  ## `eponymType` was elaborated in, so Vec length indices evaluate
  ## against the binders they mention: literal lengths, preceding runtime
  ## length binders, static length binders, and earlier callback domains
  ## (the dependent `Pi(n: Nat, Pi(xs: Vec[A,n], ...))` telescope) all
  ## resolve through the same mechanism. Callbacks stay `seq`-based; no
  ## array/sequence coercion is inserted. Returns nil with
  ## `failureReason` set when a length index has no runtime denotation.
  if failureReason.len > 0: return nil
  if not reprTypeHasLiveVector(rt) and
      not reprPlanNeedsInvocationAdapter(rt) and
      not reprTypeHasIndexedFamily(rt):
    return copyNimTree(value)
  case rt.kind
  of repIndexedNat:
    # Indexed-family leaf in a callback signature (#867): validate
    # the stored index per invocation, against the callback's own
    # earlier binders where the index mentions them.
    let check = ctx.indexedFamilyBoundaryCheck(rt, value, env,
      preQtys, markers, failureReason)
    if check.isNil: return nil
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      check, copyNimTree(value)))
  of repFunc:
    if eponymType.isNil or eponymType.kind != tPi:
      failureReason = "Vec length inside a callback without a checked " &
        "Pi boundary plan"
      return nil
    var domTerms: seq[Term] = @[]
    var domQtys: seq[Quantity] = @[]
    var codTerm = eponymType
    while not codTerm.isNil and codTerm.kind == tPi:
      if codTerm.qty == q0:
        failureReason = "quantity-0 callback domain has no host " &
          "representation"
        return nil
      domTerms.add(codTerm.dom)
      domQtys.add(codTerm.qty)
      codTerm = codTerm.scope.bdy
    proc extendedTypeVars(base: seq[NimNode], extra: int): seq[NimNode] =
      for _ in 0 ..< extra: result.add(NimNode(nil))
      for v in base: result.add(v)
    var domRts: seq[ReprType] = @[]
    for i, domTerm in domTerms:
      try:
        domRts.add(ctx.reprTypeOf(domTerm,
          typeVars = extendedTypeVars(typeVars, i)))
      except CgUnsupported as e:
        failureReason = e.msg
        return nil
    var codRt: ReprType
    try:
      codRt = ctx.reprTypeOf(codTerm,
        typeVars = extendedTypeVars(typeVars, domTerms.len))
    except CgUnsupported as e:
      failureReason = e.msg
      return nil
    let callable = genSym(nskLet, "cgVecCallback")
    var argSyms: seq[NimNode] = @[]
    var formal: seq[NimNode] = @[nimReprType(codRt)]
    for i, domRt in domRts:
      let argSym = genSym(nskParam, "cgVecCallbackArg" & $i)
      argSyms.add(argSym)
      formal.add(newIdentDefs(argSym, nimReprType(domRt), newEmptyNode()))
    var body = newStmtList()
    var call = newCall(callable)
    for i, domRt in domRts:
      var argEnv: seq[NimNode] = @[]
      var argQtys: seq[Quantity] = @[]
      for j in countdown(i - 1, 0):
        argEnv.add(argSyms[j])
        argQtys.add(domQtys[j])
      for v in env: argEnv.add(v)
      for q in preQtys: argQtys.add(q)
      let adapted = adaptVecCallbackValue(ctx, domRt, domTerms[i],
        argSyms[i], argEnv, argQtys, extendedTypeVars(typeVars, i),
        failureReason, offsetSigmaMarkers(markers, i))
      if adapted.isNil: return nil
      let adaptedSym = genSym(nskLet, "cgVecCallbackCheckedArg" & $i)
      # Validation-only adaptation returns the argument itself; a
      # plain let would eqcopy a seq argument once per invocation
      # (#581 Gate 4). Borrow it with a cursor let -- the argument
      # owner's lifetime covers the call, and a host callback that
      # retains the buffer copies at retention. A rebuilding
      # adaptation (converted elements, wrapped callbacks) keeps
      # the owning let for its fresh carrier.
      let validationOnly =
        (adapted.kind == nnkSym and adapted.repr == argSyms[i].repr) or
        (adapted.kind == nnkBlockExpr and adapted.len == 2 and
         adapted[1].kind == nnkStmtList and adapted[1].len > 0 and
         adapted[1][^1].kind == nnkSym and
         adapted[1][^1].repr == argSyms[i].repr)
      if validationOnly:
        body.add(newTree(nnkLetSection, newTree(nnkIdentDefs,
          newTree(nnkPragmaExpr, adaptedSym,
            newTree(nnkPragma, ident"cursor")),
          newEmptyNode(), adapted)))
      else:
        body.add(newLetStmt(adaptedSym, adapted))
      appendRuntimeScalarChecks(ctx, domTerms[i], argSyms[i], body)
      call.add(adaptedSym)
    let rawResult = genSym(nskLet, "cgVecCallbackResult")
    body.add(newLetStmt(rawResult, call))
    appendRuntimeScalarChecks(ctx, codTerm, rawResult, body)
    var codEnv: seq[NimNode] = @[]
    var codQtys: seq[Quantity] = @[]
    for j in countdown(argSyms.high, 0):
      codEnv.add(argSyms[j])
      codQtys.add(domQtys[j])
    for v in env: codEnv.add(v)
    for q in preQtys: codQtys.add(q)
    let adaptedResult = adaptVecCallbackValue(ctx, codRt, codTerm,
      rawResult, codEnv, codQtys,
      extendedTypeVars(typeVars, domTerms.len), failureReason,
      offsetSigmaMarkers(markers, domTerms.len))
    if adaptedResult.isNil: return nil
    body.add(newTree(nnkReturnStmt, adaptedResult))
    let closure = newProc(params = formal,
      pragmas = newTree(nnkPragma, ident"closure"), body = body)
    return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newLetStmt(callable, copyNimTree(value)), closure))
  of repSeq, repArray, repOption:
    if rt.elem.isNil:
      failureReason = "nested Vec has no checked representation boundary plan"
      return nil
    var elemTerm: Term = nil
    if not eponymType.isNil and eponymType.kind == tApp:
      var head = eponymType
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg)
        head = head.fn
      args.reverse()
      if args.len > 0: elemTerm = args[0]
    var statements = newStmtList()
    if rt.kind == repSeq and rt.isVector:
      let indexTerm = resolveSigmaMarkers(rt.index, markers)
      var idxVars = initTable[int, bool]()
      collectTVarIndices(indexTerm, idxVars)
      for j in idxVars.keys:
        if j < 0 or j >= env.len or j >= preQtys.len:
          failureReason = "Vec length index outside the representation " &
            "fragment"
          return nil
        if preQtys[j] == q0 and not (env[j].kind == nnkIdent and
            ($env[j]).startsWith("eponymN")):
          # A pure-length binder is quantity-0 in the checked term but
          # still denotes the emitted `static[int]` parameter, which the
          # adapter closure can read; a truly erased binder cannot.
          failureReason = "Vec length index mentions an erased binder; " &
            "denote the length at runtime (compute with the binder in " &
            "the body) or use a literal or static length"
          return nil
      let expected = try:
        cgVecIndexExpr(ctx, indexTerm, env)
      except CgUnsupported as e:
        failureReason = "Vec length index outside the representation " &
          "fragment: " & e.msg
        return nil
      let expectedSym = genSym(nskLet, "cgVecCallbackLen")
      let actualSym = genSym(nskLet, "cgVecCallbackActualLen")
      let message = newTree(nnkInfix, ident"&",
        newTree(nnkInfix, ident"&",
          newLit("repr Vec length mismatch: expected "),
          newCall(ident"$", expectedSym)),
        newTree(nnkInfix, ident"&",
          newLit(", got "), newCall(ident"$", actualSym)))
      statements.add(newLetStmt(expectedSym, expected))
      statements.add(newLetStmt(actualSym,
        newCall(bindSym"len", copyNimTree(value))))
      statements.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch,
          newTree(nnkInfix, ident"!=", actualSym, expectedSym),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(ident"newException", ident"ValueError", message))))))
    if not reprPlanNeedsInvocationAdapter(rt.elem[]) and
        not reprTypeHasLiveVector(rt.elem[]) and
        not reprTypeHasIndexedFamily(rt.elem[]):
      if statements.len == 0: return copyNimTree(value)
      statements.add(copyNimTree(value))
      return newTree(nnkBlockExpr, newEmptyNode(), statements)
    if elemTerm.isNil:
      failureReason = "nested Vec has no checked element boundary plan"
      return nil
    if rt.kind == repOption:
      let item = genSym(nskLet, "cgVecCallbackOptionElement")
      let adapted = adaptVecCallbackValue(ctx, rt.elem[], elemTerm, item,
        env, preQtys, typeVars, failureReason, markers)
      if adapted.isNil: return nil
      let converted = newCall(ident"some", adapted)
      let absent = newCall(ident"none", nimReprType(rt.elem[]))
      statements.add(newTree(nnkIfExpr,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(value), ident"isSome"),
          newStmtList(newLetStmt(item,
            newDotExpr(copyNimTree(value), ident"get")), converted)),
        newTree(nnkElse, newStmtList(absent))))
      return newTree(nnkBlockExpr, newEmptyNode(), statements)
    let index = genSym(nskForVar, "cgVecCallbackIndex")
    let item = genSym(nskForVar, "cgVecCallbackElement")
    # Adapt through a per-element factory call: a callback wrapper
    # closure created directly in the loop body captures the loop
    # variable's single environment slot, so every wrapped element
    # would invoke the last element. The factory parameter gets a
    # fresh environment per element.
    let elemParam = genSym(nskParam, "cgVecCallbackElemParam")
    let adaptedInner = adaptVecCallbackValue(ctx, rt.elem[], elemTerm,
      elemParam, env, preQtys, typeVars, failureReason, markers)
    if adaptedInner.isNil: return nil
    let factory = newProc(
      params = @[nimReprType(rt.elem[]),
        newIdentDefs(elemParam, nimReprType(rt.elem[]), newEmptyNode())],
      pragmas = newTree(nnkPragma, ident"closure"),
      body = newStmtList(newTree(nnkReturnStmt, adaptedInner)))
    let adapted = newCall(factory, item)
    let converted = genSym(nskVar, "cgVecCallbackConverted")
    if rt.kind == repArray:
      statements.add(newTree(nnkVarSection,
        newIdentDefs(converted, nimReprType(rt), newEmptyNode())))
    else:
      let newSeqType = newTree(nnkBracketExpr, ident"newSeq",
        nimReprType(rt.elem[]))
      statements.add(newVarStmt(converted,
        newCall(newSeqType, newCall(bindSym"len", copyNimTree(value)))))
    statements.add(newTree(nnkForStmt, index, item, copyNimTree(value),
      newStmtList(newAssignment(
        newTree(nnkBracketExpr, converted, index), adapted))))
    statements.add(converted)
    return newTree(nnkBlockExpr, newEmptyNode(), statements)
  of repSigma:
    if eponymType.isNil or eponymType.kind != tSi or
        rt.sigmaFields.len != 2:
      failureReason = "nested Vec has no checked Sigma boundary plan"
      return nil
    let marker = Term(kind: tR, refId: rt.sigmaMarker)
    let secondType = subst(eponymType.scope.bdy, 0, marker)
    let first = adaptVecCallbackValue(ctx, rt.sigmaFields[0],
      eponymType.dom,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(0)),
      env, preQtys, typeVars, failureReason, markers)
    if first.isNil: return nil
    # Dependent Sigma (#805): the second component's Vec lengths and
    # callback signatures validate against the first component's value,
    # appended to the check environment under this Sigma's marker.
    var secondMarkers = markers
    secondMarkers[rt.sigmaMarker] = env.len
    let second = adaptVecCallbackValue(ctx, rt.sigmaFields[1], secondType,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(1)),
      env & @[newTree(nnkBracketExpr, copyNimTree(value), newLit(0))],
      preQtys & @[qOmega], typeVars, failureReason, secondMarkers)
    if second.isNil: return nil
    result = newNimNode(nnkTupleConstr)
    result.add(first)
    result.add(second)
    return
  of repOpaque:
    if rt.recordFields.len == 0:
      failureReason = "nested Vec has no checked representation boundary plan"
      return nil
    # Mapped record (#865): validate/adapt fields in declared order,
    # appending each earlier field's host value to the environment
    # under its marker so dependent Vec lengths evaluate against it;
    # rebuild the host object/tuple from the adapted fields.
    var fieldEnv = env
    var fieldQtys = preQtys
    var fieldMarkers = markers
    var adaptedFields: seq[NimNode] = @[]
    for i, f in rt.recordFields:
      let adapted = adaptVecCallbackValue(ctx, f.rt, f.ty,
        recordFieldAccess(rt, value, i), fieldEnv, fieldQtys, typeVars,
        failureReason, fieldMarkers)
      if adapted.isNil: return nil
      adaptedFields.add(adapted)
      fieldMarkers[f.marker] = fieldEnv.len
      fieldEnv.add(recordFieldAccess(rt, value, i))
      fieldQtys.add(qOmega)
    if rt.hostType.kind == nnkTupleTy:
      result = newNimNode(nnkTupleConstr)
      for adapted in adaptedFields: result.add(adapted)
    else:
      result = newNimNode(nnkObjConstr)
      result.add(copyNimTree(rt.hostType))
      for i, adapted in adaptedFields:
        result.add(newTree(nnkExprColonExpr,
          ident(rt.recordFields[i].name), adapted))
    return
  else:
    if reprTypeHasLiveVector(rt) or
        reprPlanNeedsInvocationAdapter(rt):
      failureReason = "nested Vec has no checked representation boundary plan"
      return nil
    return copyNimTree(value)

proc reprTupleFieldCount(n: NimNode): int =
  if n.kind != nnkTupleTy: return -1
  for field in n:
    if field.kind == nnkIdentDefs:
      result += field.len - 2
    else:
      inc result

proc cgReprRecordTuple(ctx: var CodegenCtx, t: Term, env: seq[NimNode],
                       expected: ReprType): NimNode =
  ## Record declarations lower to an iterated Sigma ending in unit, while
  ## an explicit runtimeType mapping may expose the record as a flat Nim
  ## tuple. Flatten only that canonical pair chain at the mapped record
  ## constructor boundary; ordinary Sigma values keep their nested form.
  if expected.kind != repOpaque or expected.hostType.kind != nnkTupleTy or
      t.kind != tPair:
    return nil
  var fields: seq[Term] = @[]
  var tail = t
  while tail.kind == tPair:
    fields.add(tail.pFst)
    tail = tail.pSnd
  if tail.kind != tC or tail.c != cVoid or
      fields.len != reprTupleFieldCount(expected.hostType):
    return nil
  var tupleNode = newNimNode(nnkTupleConstr)
  for field in fields:
    tupleNode.add(cgRepr(ctx, field, env))
  tupleNode

proc cgReprRecordProjection(defName: string, env: seq[NimNode],
                            sig: seq[ReprType]): NimNode =
  ## A named record projection over a flat tuple mapping must use its
  ## declared field position, since the elaborated Sigma projections are
  ## nested while the mapped host tuple is flat.
  if sig.len != 2 or sig[0].kind != repOpaque or
      sig[0].hostType.kind != nnkTupleTy:
    return nil
  let dot = defName.rfind('.')
  if dot <= 0 or dot == defName.high: return nil
  let fieldName = defName[dot + 1 .. ^1]
  var fieldIndex = 0
  for field in sig[0].hostType:
    if field.kind == nnkIdentDefs:
      for i in 0 ..< field.len - 2:
        if $field[i] == fieldName:
          return newTree(nnkBracketExpr, env[0], newLit(fieldIndex + i))
      fieldIndex += field.len - 2
    else:
      if $field == fieldName:
        return newTree(nnkBracketExpr, env[0], newLit(fieldIndex))
      inc fieldIndex
  nil

proc appendBoundaryChecks(ctx: var CodegenCtx, rt: ReprType,
    eponymType: Term, value: NimNode, env: seq[NimNode],
    preQtys: seq[Quantity], shapeObligations: bool,
    shapeChecks, scalarChecks: NimNode,
    failureReason: var string,
    markers: SigmaMarkerEnv = initTable[int, int](),
    dischargeBool = false, indexedChecksOnly = false) =
  ## One recursion over the representation plan emits both phases of
  ## direct-entry validation for a data position (#805): Vec length
  ## (shape) checks into `shapeChecks`, scalar domain checks (Nat
  ## nonnegativity, Bool-as-int canonicality) into `scalarChecks`.
  ## The caller appends every shape check before every scalar check
  ## for the position, preserving the precedence the previous two
  ## walks (appendVecShapeChecks, then appendRuntimeScalarChecks)
  ## had: a malformed shape reports as a length mismatch even when
  ## an earlier element, or an earlier Sigma component, also
  ## violates its scalar domain. Interleaving the phases in the
  ## generated code would change which error a doubly-invalid value
  ## reports, so the phases stay separate statement lists; what is
  ## unified is the traversal and every per-node decision.
  ## `shapeObligations` is false where another mechanism owns the
  ## lengths (the invocation adapter, the postulate forwarder whose
  ## dropped index binders cannot denote a length) or no live Vec
  ## exists: shape checks and their admission failures are skipped,
  ## scalar and indexed-family checks still recurse. Callback
  ## invocation sites keep using appendRuntimeScalarChecks beside
  ## their invocation adapter, which owns the indexed positions.
  ## `indexedChecksOnly` (#867 dependent motives) keeps the shape
  ## phase and indexed-family checks but drops scalar domain checks:
  ## a fold result is built by checked methods at every node, so
  ## re-checking element domains per node would be quadratic; the
  ## obligations a forged method result could violate are the
  ## index-dependent ones.
  if eponymType.isNil: return
  if rt.recordFields.len > 0:
    # Mapped record (#865): validate fields in declared order,
    # appending each earlier field's host value to the check
    # environment under its marker so a dependent field's Vec
    # length index evaluates against it.
    var fieldEnv = env
    var fieldQtys = preQtys
    var fieldMarkers = markers
    for i, f in rt.recordFields:
      appendBoundaryChecks(ctx, f.rt, f.ty,
        recordFieldAccess(rt, value, i), fieldEnv, fieldQtys,
        shapeObligations, shapeChecks, scalarChecks,
        failureReason, fieldMarkers, dischargeBool, indexedChecksOnly)
      if failureReason.len > 0: return
      fieldMarkers[f.marker] = fieldEnv.len
      fieldEnv.add(recordFieldAccess(rt, value, i))
      fieldQtys.add(qOmega)
    return
  if rt.kind == repSigma and eponymType.kind == tSi and
      rt.sigmaFields.len == 2:
    let marker = Term(kind: tR, refId: rt.sigmaMarker)
    let secondType = subst(eponymType.scope.bdy, 0, marker)
    appendBoundaryChecks(ctx, rt.sigmaFields[0], eponymType.dom,
      newTree(nnkBracketExpr, copyNimTree(value), newLit(0)), env,
      preQtys, shapeObligations, shapeChecks, scalarChecks,
      failureReason, markers, dischargeBool, indexedChecksOnly)
    if failureReason.len > 0: return
    # Dependent Sigma (#805): append the first component's host value
    # to the check environment (existing de Bruijn indices unchanged)
    # and record its position under this Sigma's marker, so Vec length
    # indices in the second component evaluate against it.
    var secondMarkers = markers
    secondMarkers[rt.sigmaMarker] = env.len
    appendBoundaryChecks(ctx, rt.sigmaFields[1], secondType,
      newTree(nnkBracketExpr, value, newLit(1)),
      env & @[newTree(nnkBracketExpr, copyNimTree(value), newLit(0))],
      preQtys & @[qOmega], shapeObligations, shapeChecks,
      scalarChecks, failureReason, secondMarkers, dischargeBool,
      indexedChecksOnly)
    return
  if rt.kind == repFunc:
    if shapeObligations and reprTypeHasLiveVector(rt):
      failureReason =
        "Vec length inside an unsupported callback parameter"
    return
  var head = eponymType
  var args: seq[Term] = @[]
  while not head.isNil and head.kind == tApp:
    args.add(head.arg)
    head = head.fn
  args.reverse()
  let mapping = if not head.isNil and head.kind == tR and
      head.refId in ctx.reps: ctx.reps[head.refId]
    else: HostRuntimeType()
  if rt.kind notin {repOption, repSeq, repArray} or rt.elem.isNil:
    # Leaf position, or a plan/type mismatch the plan builder does
    # not produce: the scalar phase is exactly the old scalar walk,
    # and a live Vec the shape phase cannot plan fails closed.
    if shapeObligations and reprTypeHasLiveVector(rt):
      failureReason = if rt.kind == repSeq and rt.isVector:
          "Vec length has no checked runtime descriptor"
        else:
          "nested Vec has no checked representation boundary plan"
      return
    if rt.kind == repIndexedNat:
      # Indexed-family leaf (#867): validate the stored index
      # against the position's index, per element inside
      # containers (the container recursion below reaches here).
      let check = ctx.indexedFamilyBoundaryCheck(rt, value, env,
        preQtys, markers, failureReason)
      if check.isNil: return
      scalarChecks.add(check)
      return
    if not indexedChecksOnly:
      appendRuntimeScalarChecks(ctx, eponymType, value, scalarChecks,
        dischargeBool)
    return
  let elemLive = reprTypeHasLiveVector(rt.elem[])
  # Shape admission for this node, decided before recursing, as the
  # shape walk decided it: container kinds validate the checked
  # family only when a nested Vec needs planning, a Vec validates
  # its own descriptor unconditionally.
  if shapeObligations:
    case rt.kind
    of repOption:
      if elemLive and (head.isNil or head.kind != tR or
          head.refId notin ctx.reps or
          not mapping.isRuntimeOption or args.len != 1):
        failureReason = "nested Vec has no checked Option boundary plan"
        return
    of repSeq:
      if rt.isVector:
        if head.isNil or head.kind != tR or head.refId notin ctx.reps or
            not mapping.isRuntimeVector or args.len != 2:
          failureReason = "Vec length has no checked runtime descriptor"
          return
      elif elemLive and (head.isNil or head.kind != tR or
          head.refId notin ctx.reps or not mapping.isRuntimeList or
          args.len != 1):
        failureReason = "nested Vec has no checked List boundary plan"
        return
    of repArray:
      if elemLive and (head.isNil or head.kind != tR or
          head.refId notin ctx.reps or
          not mapping.isRuntimeVector or args.len != 2):
        failureReason =
          "nested Vec has no checked fixed-array boundary plan"
        return
    else: discard
  # The scalar phase recurses by the checked family's mapping, as
  # the scalar walk did; a family the scalar walk did not recurse
  # into contributes no scalar checks below this node.
  let scalarContainer = (mapping.isRuntimeVector and args.len == 2) or
    (mapping.isRuntimeList and args.len == 1) or
    (mapping.isRuntimeOption and args.len == 1)
  if not scalarContainer and not (shapeObligations and elemLive) and
      not (shapeObligations and rt.kind == repSeq and rt.isVector):
    # No container recursion in either phase; a mismatched checked
    # type still gets exactly the old scalar walk.
    if not indexedChecksOnly:
      appendRuntimeScalarChecks(ctx, eponymType, value, scalarChecks,
        dischargeBool)
    return
  if rt.kind == repSeq and rt.isVector and shapeObligations:
    let indexTerm = resolveSigmaMarkers(rt.index, markers)
    var idxVars = initTable[int, bool]()
    collectTVarIndices(indexTerm, idxVars)
    for j in idxVars.keys:
      if j < 0 or j >= env.len or j >= preQtys.len:
        failureReason =
          "Vec length index outside the representation fragment"
        return
      if preQtys[j] == q0:
        failureReason = "Vec length index mentions an erased binder; " &
          "denote the length at runtime (compute with the binder in " &
          "the body) or use a literal or static length"
        return
    let expected = try:
      cgVecIndexExpr(ctx, indexTerm, env)
    except CgUnsupported as e:
      failureReason = "Vec length index outside the representation " &
        "fragment: " & e.msg
      return
    let expectedSym = genSym(nskLet, "cgVecLen")
    shapeChecks.add(newLetStmt(expectedSym, expected))
    let message = newTree(nnkInfix, ident"&",
      newTree(nnkInfix, ident"&",
        newLit("repr Vec length mismatch: expected "),
        newCall(ident"$", expectedSym)),
      newTree(nnkInfix, ident"&",
        newLit(", got "),
        newCall(ident"$", newCall(bindSym"len", value))))
    shapeChecks.add(newTree(nnkIfStmt,
      newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=", newCall(bindSym"len", value),
          expectedSym),
        newStmtList(newTree(nnkRaiseStmt,
          newCall(ident"newException", ident"ValueError", message))))))
  if args.len == 0: return
  let nestedShape = newStmtList()
  let nestedScalar = newStmtList()
  let item = genSym(nskForVar, "cgBoundaryElement")
  let elemValue = if mapping.isRuntimeOption and args.len == 1:
      newDotExpr(copyNimTree(value), ident"get")
    else: item
  appendBoundaryChecks(ctx, rt.elem[], args[0], elemValue, env,
    preQtys, shapeObligations, nestedShape, nestedScalar,
    failureReason, markers, dischargeBool, indexedChecksOnly)
  if failureReason.len > 0: return
  if nestedShape.len > 0:
    if rt.kind == repOption:
      shapeChecks.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(value), ident"isSome"), nestedShape)))
    else:
      shapeChecks.add(newTree(nnkForStmt, item, copyNimTree(value),
        nestedShape))
  if scalarContainer and nestedScalar.len > 0:
    if mapping.isRuntimeOption:
      scalarChecks.add(newTree(nnkIfStmt,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(value), ident"isSome"), nestedScalar)))
    else:
      scalarChecks.add(newTree(nnkForStmt, item, copyNimTree(value),
        nestedScalar))

proc seqParamNeedsOwnership(param: NimNode,
                            roots: seq[NimNode]): bool =
  ## #581 Gate 4: a quantity-1 `seq` parameter is emitted `sink`
  ## only when the generated body needs ownership of the buffer --
  ## it returns or stores it, passes it to a callee (whose formal
  ## may be `sink`), lifts it into a mutable chain buffer, captures
  ## it in a closure, concatenates onto it, or calls host code that
  ## could retain or mutate a caller-held buffer during the borrow.
  ## A body that only reads the parameter (eliminator folds,
  ## length/index reads, boundary validation scans) borrows it:
  ## the formal stays a plain `seq`, Nim borrow-elides the
  ## wrapper-to-direct pass, and a read-only Vec crossing allocates
  ## nothing instead of copying the buffer once at entry. The
  ## analysis is over the generated Nim AST and is conservative:
  ## any occurrence outside the read positions below, and any call
  ## that is not a known read, a checked definition, or a generated
  ## fold step, keeps `sink`. Let aliases of the parameter (the
  ## fold scrutinee binding) are tracked transitively.
  var tracked: seq[NimNode] = @[param]
  proc isTracked(node: NimNode): bool =
    if node.isNil or node.kind notin {nnkIdent, nnkSym}: return false
    for t in tracked:
      # Symbol identity, not name identity: generated binders reuse
      # base names across nesting levels (`cgVecX` for both an outer
      # fold element and an inner fold element), and `eqIdent`
      # conflates their gensyms. `repr` of a sym carries its unique
      # id. Plain idents (host names) still match by name.
      if node.kind == nnkSym and t.kind == nnkSym:
        if repr(node) == repr(t): return true
      elif eqIdent(node, t): return true
    false
  proc mentionsTracked(node: NimNode): bool =
    if node.isNil: return false
    if isTracked(node): return true
    for child in node:
      if mentionsTracked(child): return true
    false
  proc calleeName(node: NimNode): string =
    var callee = node
    while not callee.isNil and callee.kind == nnkBracketExpr and
        callee.len > 0:
      callee = callee[0]
    if not callee.isNil and
        callee.kind in {nnkClosedSymChoice, nnkOpenSymChoice} and
        callee.len > 0:
      callee = callee[0]
    if callee.isNil or callee.kind notin {nnkIdent, nnkSym}: ""
    else: $callee
  proc walk(node: NimNode, inClosure: bool): bool =
    ## True when ownership is needed.
    if node.isNil or node.len == 0:
      return isTracked(node)
    if isTracked(node): return true
    case node.kind
    of nnkLetSection:
      for defs in node:
        if defs.kind != nnkIdentDefs or defs.len < 3: continue
        let init = defs[^1]
        if isTracked(init):
          let nameNode = if defs[0].kind == nnkPragmaExpr: defs[0][0]
                         else: defs[0]
          if nameNode.kind in {nnkIdent, nnkSym}:
            tracked.add(nameNode)
          else:
            return true
        elif walk(init, inClosure):
          return true
      false
    of nnkVarSection:
      for defs in node:
        if defs.kind != nnkIdentDefs or defs.len < 3: continue
        if isTracked(defs[^1]): return true
        if walk(defs[^1], inClosure): return true
      false
    of nnkCall, nnkCommand:
      let callee = node[0]
      if isTracked(callee): return true
      if callee.kind == nnkDotExpr:
        # A method call on the buffer (`xs.add`, `xs.setLen`) mutates
        # or retains it; on anything else only the arguments matter.
        if mentionsTracked(callee): return true
        for i in 1 ..< node.len:
          if walk(node[i], inClosure): return true
        return false
      let name = calleeName(callee)
      let readCall = name in ["len", "high", "low", "eponymSeqLen",
          "eponymSeqAt", "eponymSeqViewTail",
          "eponymSeqMaterializeTail", "countdown", "items", "pairs",
          "$"] or name.startsWith("validate") or
        name.startsWith("runtime")
      let checkedCall = name.startsWith("eponymCompiledRepr_") or
        name.startsWith("cgListStep") or
        name.startsWith("cgVecCallbackStep") or
        name in ["newSeq", "newException", "inc", "dec",
          "checkedNatSucc", "boolIndexNot", "natIndexAdd",
          "natIndexCond", "natIndexMin", "natIndexMul",
          "natIndexSucc", "min"]
      if not readCall and not checkedCall:
        # Host code (a callback invocation, a bound postulate reached
        # under its host name) could retain or mutate a buffer the
        # caller still holds while the borrow is live. Inside a
        # closure definition the call runs after the borrow ends --
        # unless it captures the parameter, which the closure walk
        # already rejects -- so only direct calls force ownership.
        if not inClosure: return true
        for i in 1 ..< node.len:
          if walk(node[i], inClosure): return true
        return false
      for i in 1 ..< node.len:
        if isTracked(node[i]):
          if not readCall: return true
        elif walk(node[i], inClosure):
          return true
      false
    of nnkInfix:
      let op = if node[0].kind in {nnkIdent, nnkSym}: $node[0] else: ""
      if op in ["==", "!=", "<", "<=", ">", ">=", "in", "notin"]:
        for i in 1 ..< node.len:
          if not isTracked(node[i]) and walk(node[i], inClosure):
            return true
        false
      else:
        # Concatenation and ranges: a bare buffer operand is an
        # ownership position (the chain lift reuses it in place).
        for i in 1 ..< node.len:
          if walk(node[i], inClosure): return true
        false
    of nnkBracketExpr:
      # Indexing and slicing read the buffer; the index expressions
      # still walk (they may contain calls).
      if not isTracked(node[0]) and walk(node[0], inClosure):
        return true
      for i in 1 ..< node.len:
        if walk(node[i], inClosure): return true
      false
    of nnkDotExpr:
      if isTracked(node[0]):
        let field = if node[1].kind in {nnkIdent, nnkSym}: $node[1]
                    else: ""
        return field notin ["len", "high", "low"]
      walk(node[0], inClosure)
    of nnkForStmt:
      # The iterable is read elementwise; the loop variables are
      # fresh element copies.
      let iterable = node[^2]
      if not isTracked(iterable) and walk(iterable, inClosure):
        return true
      walk(node[^1], inClosure)
    of nnkAsgn:
      if mentionsTracked(node[0]): return true
      if isTracked(node[1]): return true
      walk(node[1], inClosure)
    of nnkLambda, nnkProcDef, nnkFuncDef, nnkMethodDef,
       nnkIteratorDef, nnkTemplateDef, nnkMacroDef:
      # Capturing the buffer in a closure retains it past the call.
      for child in node:
        if walk(child, true): return true
      false
    else:
      for child in node:
        if walk(child, inClosure): return true
      false
  for root in roots:
    if walk(root, false): return true
  false

proc inlineCallbackAdapterCalls(callbackAdapters, prologue,
                                bodyCode: var NimNode) =
  ## #581 Gate 4: a callback invocation adapter is a validating
  ## closure, and creating it allocates one closure environment per
  ## boundary crossing -- even when the checked body only ever
  ## invokes the callback and it never escapes. When every use of
  ## the adapted callable in the generated body is a direct call
  ## (or there is no use at all), inline the adapter's validation
  ## at each call site and drop the closure: the same checks run
  ## per invocation, in the same order, but no environment is
  ## allocated. An adapted callable that escapes (returned, stored,
  ## passed on, captured as a value) or is referenced by another
  ## adapter keeps its closure. Call-site count is capped so a
  ## body invoking one callback from many places does not duplicate
  ## the validation code without bound.
  proc isSym(node, sym: NimNode): bool =
    # Symbol identity, not name equality: distinct genSyms share a
    # base name (`cgVecCallbackArg0` for every adapter level), and
    # eqIdent would conflate an inner adapter's parameter with the
    # outer one's. A demoted ident copy falls back to name match.
    if node.isNil or node.kind notin {nnkIdent, nnkSym}: return false
    if node.kind == nnkSym and sym.kind == nnkSym:
      node.repr == sym.repr
    else:
      eqIdent(node, sym)
  proc mentionsSym(node, sym: NimNode): bool =
    if node.isNil: return false
    if isSym(node, sym): return true
    for child in node:
      if mentionsSym(child, sym): return true
    false
  proc classifyUses(node, sym: NimNode, calls: var int,
                    escapes: var bool) =
    if node.isNil or escapes: return
    if node.kind in {nnkCall, nnkCommand} and node.len > 0 and
        isSym(node[0], sym):
      inc calls
      for i in 1 ..< node.len:
        classifyUses(node[i], sym, calls, escapes)
      return
    if isSym(node, sym):
      escapes = true
      return
    for child in node:
      classifyUses(child, sym, calls, escapes)
  proc declaredSyms(node: NimNode,
                    acc: var seq[tuple[sym: NimNode,
                                       kind: NimSymKind]]) =
    if node.isNil: return
    case node.kind
    of nnkLetSection, nnkVarSection, nnkConstSection:
      for defs in node:
        if defs.kind == nnkIdentDefs:
          for i in 0 ..< defs.len - 2:
            var nameNode = defs[i]
            if nameNode.kind == nnkPragmaExpr: nameNode = nameNode[0]
            if nameNode.kind == nnkPostfix: nameNode = nameNode[1]
            if nameNode.kind in {nnkIdent, nnkSym}:
              acc.add((nameNode, if node.kind == nnkVarSection: nskVar
                                 else: nskLet))
    of nnkForStmt:
      for i in 0 ..< node.len - 2:
        if node[i].kind in {nnkIdent, nnkSym}:
          acc.add((node[i], nskForVar))
    of nnkLambda, nnkProcDef, nnkFuncDef, nnkMethodDef,
       nnkIteratorDef:
      if node.len > 3 and node[3].kind == nnkFormalParams:
        for defs in node[3]:
          if defs.kind == nnkIdentDefs:
            for i in 0 ..< defs.len - 2:
              var nameNode = defs[i]
              if nameNode.kind == nnkPragmaExpr: nameNode = nameNode[0]
              if nameNode.kind in {nnkIdent, nnkSym}:
                acc.add((nameNode, nskParam))
    else:
      discard
    for child in node:
      declaredSyms(child, acc)
  proc substitute(node: NimNode,
                  subst: seq[tuple[old, fresh: NimNode]]): NimNode =
    if node.isNil: return nil
    if node.kind in {nnkIdent, nnkSym}:
      for pair in subst:
        if isSym(node, pair.old):
          return copyTreePreservingSymbols(pair.fresh)
      return node
    if node.len == 0:
      return copyTreePreservingSymbols(node)
    result = newNimNode(node.kind)
    result.copyLineInfo(node)
    for child in node:
      result.add(substitute(child, subst))
  var inlined: seq[NimNode] = @[] # checked syms whose let is dropped
  for adapter in callbackAdapters:
    if adapter.kind != nnkLetSection or adapter.len != 1: continue
    let defs = adapter[0]
    if defs.kind != nnkIdentDefs or defs.len != 3: continue
    let checkedSym = defs[0]
    if checkedSym.kind notin {nnkIdent, nnkSym}: continue
    # Recognize the two adapter shapes: a block binding the raw
    # callable then returning the validating proc, or the proc
    # directly (dependent Vec callback, capturing the parameter).
    var procNode: NimNode = nil
    var callableSym: NimNode = nil
    var callableValue: NimNode = nil
    let adapted = defs[2]
    if adapted.kind in {nnkLambda, nnkProcDef}:
      procNode = adapted
    elif adapted.kind == nnkBlockExpr and adapted.len == 2 and
        adapted[1].kind == nnkStmtList and adapted[1].len == 2 and
        adapted[1][0].kind == nnkLetSection and
        adapted[1][1].kind in {nnkLambda, nnkProcDef}:
      let bindDefs = adapted[1][0][0]
      if bindDefs.kind != nnkIdentDefs or bindDefs.len != 3: continue
      callableSym = bindDefs[0]
      callableValue = bindDefs[2]
      procNode = adapted[1][1]
    else:
      continue
    if procNode.len < 7 or procNode[3].kind != nnkFormalParams:
      continue
    let procBody = procNode[6]
    if procBody.kind != nnkStmtList or procBody.len == 0: continue
    if procBody[^1].kind != nnkReturnStmt: continue
    var earlyReturn = false
    for i in 0 ..< procBody.len - 1:
      if procBody[i].kind == nnkReturnStmt: earlyReturn = true
    if earlyReturn: continue
    var paramSyms: seq[NimNode] = @[]
    for paramDefs in procNode[3]:
      if paramDefs.kind == nnkIdentDefs:
        for i in 0 ..< paramDefs.len - 2:
          var nameNode = paramDefs[i]
          if nameNode.kind == nnkPragmaExpr: nameNode = nameNode[0]
          paramSyms.add(nameNode)
    # Another adapter or prologue check referencing the adapted
    # callable (an index environment capture) keeps the closure.
    var referencedElsewhere = false
    for stmt in prologue:
      if stmt == adapter: continue
      if mentionsSym(stmt, checkedSym):
        referencedElsewhere = true
    if referencedElsewhere: continue
    var calls = 0
    var escapes = false
    classifyUses(bodyCode, checkedSym, calls, escapes)
    if escapes or calls > 8: continue
    if calls > 0:
      proc inlineCall(callNode: NimNode): NimNode =
        var subst: seq[tuple[old, fresh: NimNode]] = @[]
        var stmts = newStmtList()
        for i, paramSym in paramSyms:
          let arg = if i + 1 < callNode.len: callNode[i + 1]
                    else: newEmptyNode()
          if arg.kind in {nnkIdent, nnkSym, nnkIntLit, nnkStrLit,
              nnkCharLit, nnkFloatLit, nnkNilLit}:
            subst.add((paramSym, arg))
          else:
            let argSym = genSym(nskLet, "cgInlinedCallbackArg" & $i)
            stmts.add(newLetStmt(argSym, arg))
            subst.add((paramSym, argSym))
        if not callableSym.isNil:
          subst.add((callableSym, callableValue))
        var declared: seq[tuple[sym: NimNode,
                                kind: NimSymKind]] = @[]
        declaredSyms(procBody, declared)
        for entry in declared:
          var already = false
          for pair in subst:
            if isSym(entry.sym, pair.old): already = true
          if not already:
            subst.add((entry.sym, genSym(entry.kind, $entry.sym)))
        for i in 0 ..< procBody.len - 1:
          stmts.add(substitute(procBody[i], subst))
        let resultExpr = if procBody[^1].len > 0 and
            procBody[^1][0].kind != nnkEmpty:
          substitute(procBody[^1][0], subst)
        else:
          newEmptyNode()
        stmts.add(resultExpr)
        newTree(nnkBlockExpr, newEmptyNode(), stmts)
      proc rewrite(node: NimNode): NimNode =
        if node.isNil or node.len == 0: return node
        if node.kind in {nnkCall, nnkCommand} and node.len > 0 and
            isSym(node[0], checkedSym):
          var callNode = newNimNode(node.kind)
          callNode.add(node[0])
          for i in 1 ..< node.len:
            callNode.add(rewrite(node[i]))
          return inlineCall(callNode)
        result = newNimNode(node.kind)
        result.copyLineInfo(node)
        for child in node:
          result.add(rewrite(child))
      bodyCode = rewrite(bodyCode)
    inlined.add(checkedSym)
  if inlined.len > 0:
    proc dropInlined(stmts: NimNode): NimNode =
      result = newStmtList()
      for stmt in stmts:
        var drop = false
        if stmt.kind == nnkLetSection and stmt.len == 1 and
            stmt[0].kind == nnkIdentDefs and stmt[0].len == 3:
          for sym in inlined:
            if isSym(stmt[0][0], sym): drop = true
        if not drop: result.add(stmt)
    callbackAdapters = dropInlined(callbackAdapters)
    prologue = dropInlined(prologue)

proc compileDefProcRepr(d: ElabDef, ctx: var CodegenCtx,
                        locFile: string, locLine: int,
                        failureReason: var string,
                        reprName: string = "",
                        dischargeBoolArgs = false,
                        dischargeCheckedBody = false,
                        reprSymbol: NimNode = nil,
                        failurePath: var string,
                        failureSelfExplaining: var bool,
                        genericArgsOut: ref seq[string] = nil,
                        bodyOnlyGenericOut: ref bool = nil): NimNode =
  ## Compile one definition to
  ## `proc eponymCompiledRepr_<name>(p1: int, ..., pn: seq[int]): ...`.
  ## `reprName` overrides the emitted proc name (issue #522:
  ## block-disambiguated when an earlier block emitted but withheld the
  ## deterministic name); empty keeps `eponymCompiledRepr_<name>`.
  ## `dischargeBoolArgs` (#805) emits a body entry omitting argument
  ## Bool-canonicality checks a typed wrapper's `bool -> 0/1`
  ## conversion already discharged. `dischargeCheckedBody` (#805
  ## Gate 4) emits the checked-body entry: every argument/result
  ## boundary check and callback invocation adapter is omitted,
  ## because the only callers are checked bodies (and a typed wrapper
  ## whose conversion discharged every obligation), where values are
  ## canonical by the checked-code invariant -- boundary entries,
  ## postulate forwarders, and callback invocation adapters validate
  ## on entry, and constructors produce canonical values. The checked
  ## entry remains the one validation authority for host callers;
  ## internal calls must not re-scan (a record projection call
  ## re-validating the whole record measured 2x the Sigma scan).
  ## Returns nil when the definition is outside the representation fragment
  ## (caller keeps the Phase 1 backend). q0 binders have environment
  ## placeholders but no Nim formal parameters.
  ##
  ## Each `Vec A n` parameter gets an entry length check: the interpreter
  ## codec (`seqToVecValue`) raises `ValueError` on `len != n`, and the
  ## repr proc preserves the loud failure (`if xs.len != n: raise`).
  ## A length index mentioning a q0-erased binder has no runtime
  ## denotation: the definition falls back to Phase 1 instead of checking
  ## against a placeholder.
  failurePath = ""
  failureSelfExplaining = false
  if d.tmTm.isNil or d.tyTm.isNil:
    failurePath = "body"
    failureReason = runtimePathDiagnostic(
      "definition has no checked body or type", failurePath)
    return nil
  let reprInfo =
    try: ctx.compiledReprInfo(d)
    except CgUnsupported as e:
      failureReason = e.msg
      failurePath = e.path
      failureSelfExplaining = e.selfExplaining
      return nil
  let sig = reprInfo.sig
  let staticPositions = reprInfo.staticPositions
  let genericTypePositions = reprInfo.genericTypePositions
  let genericTypeNames = reprInfo.genericTypeNames
  var body = reprInfo.erasedBody
  var params: seq[NimNode] = @[]
  var paramTypes: seq[NimNode] = @[]
  var paramEponymTypes: seq[Term] = @[]
  var paramQtys: seq[Quantity] = @[]
  var paramRts: seq[ReprType] = @[]
  var envOuterToInner: seq[NimNode] = @[]
  var callbackAdapters = newStmtList()
  var qtyOuterToInner: seq[Quantity] = @[]
  # (paramSym, representation, checked type, preceding binder quantities
  # innermost-first, preceding binder env innermost-first) for recursive
  # Vec shape checks.
  var vecChecks: seq[tuple[psym: NimNode, repr: ReprType, eponymType: Term,
                           preQtys: seq[Quantity],
                           preEnv: seq[NimNode]]] = @[]
  var reprTypeVars: seq[NimNode] = @[]
  var etaParams: seq[NimNode] = @[]
  var bodyEnvOuterToInner: seq[NimNode] = @[]
  var bodyReprTypeVars: seq[NimNode] = @[]
  var etaExpanded = false
  var etaExpected: ReprType
  var etaResultTy: Term  # result type after eta domains (#867)
  var sigIdx = 0
  var ty = d.tyTm
  var binderPos = 0
  while ty != nil and ty.kind == tPi:
    if body.isNil:
      failurePath = "body"
      failureReason = runtimePathDiagnostic(
        "definition body has no term at a Pi binder", failurePath)
      return nil
    if body.kind != tLam:
      # A checked definition may return a function value without spelling a
      # lambda at the definition boundary (for example, a Pi-motive
      # eliminator). Keep the usual uncurried representation-proc ABI by
      # eta-applying that value to the remaining runtime Pi arguments.
      var returnedFunc: ReprType
      try:
        returnedFunc = ctx.reprTypeOf(ty, typeVars = reprTypeVars)
      except CgUnsupported as e:
        failureReason = "function-valued result outside the representation " &
          "fragment (" & e.msg & ")"
        failurePath = if e.path.len > 0: e.path else: "result"
        failureSelfExplaining = e.selfExplaining
        return nil
      if returnedFunc.kind != repFunc:
        failurePath = "result"
        failureReason = runtimePathDiagnostic(
          "checked lambda structure does not match its Pi type",
          failurePath)
        return nil
      let returned = flattenFuncType(returnedFunc)
      # The signature result may spell a dependent Vec result as a
      # symbolic array (allowArray at the definition boundary) while
      # the returned Pi's codomain is seq-based; both are the same
      # closure carrier once demoted (#868).
      let codMatches = sameReprType(returned.cod, sig[^1]) or
        (returned.cod.kind == repSeq and returned.cod.isVector and
         sig[^1].kind == repArray and
         sameReprType(returned.cod.elem[], sig[^1].elem[])) or
        (returned.cod.kind == repArray and
         sig[^1].kind == repSeq and sig[^1].isVector and
         sameReprType(returned.cod.elem[], sig[^1].elem[]))
      if not codMatches:
        failurePath = "result"
        failureReason = runtimePathDiagnostic(
          "function-valued result representation does not " &
          "match its checked result type", failurePath)
        return nil
      bodyEnvOuterToInner = envOuterToInner
      bodyReprTypeVars = reprTypeVars
      var etaTy = ty
      var etaDomainIdx = 0
      while etaTy != nil and etaTy.kind == tPi:
        if etaTy.qty == q0:
          failurePath = "result.dom"
          failureReason = runtimePathDiagnostic(
            "quantity-0 function domain has no host representation",
            failurePath)
          return nil
        if binderPos < staticPositions.len and staticPositions[binderPos]:
          failurePath = "result.dom"
          failureReason = runtimePathDiagnostic(
            "returned function has a static binder that cannot " &
            "be passed through a runtime closure", failurePath)
          return nil
        if sigIdx >= sig.len - 1 or etaDomainIdx >= returned.doms.len:
          failurePath = "result"
          failureReason = runtimePathDiagnostic(
            "function-valued result has an unsupported Pi telescope",
            failurePath)
          return nil
        let rt = sig[sigIdx]
        if not sameReprType(rt, returned.doms[etaDomainIdx]):
          failurePath = if rt.sourcePath.len > 0: rt.sourcePath
                        else: "arg" & $sigIdx
          failureReason = runtimePathDiagnostic(
            "returned function argument representation differs " &
            "from its compiled Pi domain", failurePath)
          return nil
        inc sigIdx
        let psym = genSym(nskParam, "cgReprEtaArg" & $etaDomainIdx)
        let ptype = nimReprType(rt)
        params.add(psym)
        paramTypes.add(ptype)
        paramEponymTypes.add(etaTy.dom)
        paramQtys.add(etaTy.qty)
        paramRts.add(rt)
        var envSym = psym
        if reprPlanNeedsInvocationAdapter(rt) and
            not dischargeCheckedBody:
          var preQtys: seq[Quantity] = @[]
          var preEnv: seq[NimNode] = @[]
          for i in countdown(qtyOuterToInner.high, 0):
            preQtys.add(qtyOuterToInner[i])
            preEnv.add(envOuterToInner[i])
          let adapted = adaptVecCallbackValue(ctx, rt, etaTy.dom, psym,
            preEnv, preQtys, reprTypeVars, failureReason)
          if adapted.isNil:
            failurePath = if rt.sourcePath.len > 0: rt.sourcePath
                          else: "arg" & $(sigIdx - 1)
            failureReason = runtimePathDiagnostic(failureReason,
              failurePath)
            return nil
          let checkedSym = genSym(nskLet, "cgCheckedVecCallback")
          callbackAdapters.add(newLetStmt(checkedSym, adapted))
          appendRuntimeScalarChecks(ctx, etaTy.dom, psym, callbackAdapters)
          envSym = checkedSym
        elif not dischargeCheckedBody and
            (reprTypeHasLiveVector(rt) or reprTypeHasIndexedFamily(rt)):
          var preQtys: seq[Quantity] = @[]
          var preEnv: seq[NimNode] = @[]
          for i in countdown(qtyOuterToInner.high, 0):
            preQtys.add(qtyOuterToInner[i])
            preEnv.add(envOuterToInner[i])
          vecChecks.add((psym, rt, etaTy.dom, preQtys, preEnv))
        ctx.registerBinderReprType(envSym, rt)
        etaParams.add(envSym)
        envOuterToInner.add(envSym)
        qtyOuterToInner.add(etaTy.qty)
        reprTypeVars = @[NimNode(nil)] & reprTypeVars
        etaTy = etaTy.scope.bdy
        inc binderPos
        inc etaDomainIdx
      if etaDomainIdx != returned.doms.len:
        failurePath = "result"
        failureReason = runtimePathDiagnostic(
          "returned function representation has unmatched Pi domains",
          failurePath)
        return nil
      etaExpanded = true
      etaExpected = returnedFunc
      etaResultTy = etaTy
      break
    if body.qty != ty.qty:
      failurePath = "body"
      failureReason = runtimePathDiagnostic(
        "checked lambda structure does not match its Pi type",
        failurePath)
      return nil
    let isGenericType = binderPos < genericTypePositions.len and
      genericTypePositions[binderPos]
    if ty.qty == q0:
      # A pure-length binder is quantity-0 but denotes the emitted
      # `static[int]` parameter; keep that denotation in the environment
      # so Vec length indices mentioning it (e.g. inside a callback
      # signature) can still be validated. Truly erased binders get the
      # placeholder and fail closed at the check.
      if binderPos < staticPositions.len and staticPositions[binderPos]:
        envOuterToInner.add(ident("eponymN" & $binderPos))
      else:
        envOuterToInner.add(newLit(0))
      qtyOuterToInner.add(q0)
      reprTypeVars = @[if isGenericType: ident(genericTypeNames[binderPos])
        else: nil] & reprTypeVars
    elif isGenericType:
      # `Univ` binders are Nim type parameters. Explicit eliminator type
      # arguments remain available to codegen as metadata, not runtime values.
      let typeName = ident(genericTypeNames[binderPos])
      envOuterToInner.add(typeName)
      qtyOuterToInner.add(ty.qty)
      reprTypeVars = @[typeName] & reprTypeVars
    else:
      let isStatic = binderPos < staticPositions.len and
        staticPositions[binderPos]
      if isStatic:
        let nname = ident("eponymN" & $binderPos)
        envOuterToInner.add(nname)
        qtyOuterToInner.add(ty.qty)
        reprTypeVars = @[NimNode(nil)] & reprTypeVars
        body = body.scope.bdy
        ty = ty.scope.bdy
        inc binderPos
        continue
      if sigIdx >= sig.len - 1:
        failurePath = "arg" & $sigIdx
        failureReason = runtimePathDiagnostic(
          "Phase 2 requires atomic mapped representation domains",
          failurePath)
        return nil
      let rt = sig[sigIdx]
      inc sigIdx
      let psym = genSym(nskParam, "cgReprArg" & $params.len)
      params.add(psym)
      paramTypes.add(nimReprType(rt))
      paramEponymTypes.add(ty.dom)
      paramQtys.add(ty.qty)
      paramRts.add(rt)
      var envSym = psym
      let needsVecCallbackAdapt =
        reprPlanNeedsInvocationAdapter(rt) and
        not rt.checkedDependentVecCallback and
        not dischargeCheckedBody
      if needsVecCallbackAdapt:
        # A callback mentioning a Vec or a plain-int scalar domain in
        # its signature (directly, or nested in a container/Sigma
        # parameter) crosses with obligations its host closure type
        # cannot express (Vec lengths, Nat nonnegativity, Bool-as-int
        # canonicality), so wrap it in an invocation adapter that
        # validates every argument and result on each call. The adapter
        # also performs the parameter's own shape checks, so no separate
        # vecCheck is queued below.
        var preQtys: seq[Quantity] = @[]
        var preEnv: seq[NimNode] = @[]
        for i in countdown(qtyOuterToInner.high, 0):
          preQtys.add(qtyOuterToInner[i])
          preEnv.add(envOuterToInner[i])
        let adapted = adaptVecCallbackValue(ctx, rt, ty.dom, psym, preEnv,
          preQtys, reprTypeVars, failureReason)
        if adapted.isNil:
          failurePath = if rt.sourcePath.len > 0: rt.sourcePath
                        else: "arg" & $(sigIdx - 1)
          failureReason = runtimePathDiagnostic(failureReason,
            failurePath)
          return nil
        let checkedSym = genSym(nskLet, "cgCheckedVecCallback")
        callbackAdapters.add(newLetStmt(checkedSym, adapted))
        appendRuntimeScalarChecks(ctx, ty.dom, psym, callbackAdapters)
        envSym = checkedSym
      elif rt.kind == repFunc and rt.checkedDependentVecCallback and
          not dischargeCheckedBody:
        let nSym = genSym(nskParam, "cgCallbackN")
        let xsSym = genSym(nskParam, "cgCallbackXs")
        let ysSym = genSym(nskLet, "cgCallbackYs")
        let checkedSym = genSym(nskLet, "cgCheckedCallback")
        let intType = ident"int"
        let inputVectorType = nimReprType(rt.funcCod[].funcDom[])
        let outputVectorType = nimReprType(rt.funcCod[].funcCod[])
        # Scalar element domains (e.g. Vec[Bool, n] under Bool-as-int)
        # validate like every other callback position; the dedicated
        # adapter checks lengths, so add the scalar checks beside them.
        var depDomTerms: seq[Term] = @[]
        var depCodTerm = ty.dom
        while not depCodTerm.isNil and depCodTerm.kind == tPi:
          depDomTerms.add(depCodTerm.dom)
          depCodTerm = depCodTerm.scope.bdy
        var callbackBody = newStmtList(
          newTree(nnkIfStmt,
            newTree(nnkElifBranch,
              newTree(nnkInfix, ident"<", nSym, newLit(0)),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(ident"newException", ident"ValueError",
                  newLit("runtime Nat cannot be negative")))))),
          newTree(nnkIfStmt,
            newTree(nnkElifBranch,
              newTree(nnkInfix, ident"!=",
                newCall(bindSym"eponymSeqLen", xsSym), nSym),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(ident"newException", ident"ValueError",
                  newLit("runtime callback Vec input length does not match n")))))),
          newLetStmt(ysSym, newCall(psym, nSym, xsSym)),
          newTree(nnkIfStmt,
            newTree(nnkElifBranch,
              newTree(nnkInfix, ident"!=",
                newCall(bindSym"len", ysSym), nSym),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(ident"newException", ident"ValueError",
                  newLit("runtime callback Vec output length does not match n")))))),
          newTree(nnkReturnStmt, ysSym))
        if depDomTerms.len == 2:
          # Insert the input check before the host call and the output
          # check before the return: rebuild with checks in place.
          let inputChecks = newStmtList()
          appendRuntimeScalarChecks(ctx, depDomTerms[1], xsSym,
            inputChecks)
          let outputChecks = newStmtList()
          appendRuntimeScalarChecks(ctx, depCodTerm, ysSym, outputChecks)
          if inputChecks.len > 0 or outputChecks.len > 0:
            var rebuilt = newStmtList()
            for i, stmt in callbackBody:
              if i == 2:
                for check in inputChecks: rebuilt.add(check)
              if i == callbackBody.len - 1:
                for check in outputChecks: rebuilt.add(check)
              rebuilt.add(stmt)
            callbackBody = rebuilt
        let checkedProc = newProc(
          params = @[copyNimTree(outputVectorType),
            newIdentDefs(nSym, intType, newEmptyNode()),
            newIdentDefs(xsSym, copyNimTree(inputVectorType), newEmptyNode())],
          pragmas = newTree(nnkPragma, ident"closure"),
          body = callbackBody)
        callbackAdapters.add(newLetStmt(checkedSym, checkedProc))
        envSym = checkedSym
      if (reprTypeHasLiveVector(rt) or reprTypeHasIndexedFamily(rt)) and
          not needsVecCallbackAdapt:
        var preQtys: seq[Quantity] = @[]
        var preEnv: seq[NimNode] = @[]
        for i in countdown(qtyOuterToInner.high, 0):
          preQtys.add(qtyOuterToInner[i])
          preEnv.add(envOuterToInner[i])
        vecChecks.add((psym, rt, ty.dom, preQtys, preEnv))
      ctx.registerBinderReprType(envSym, rt)
      envOuterToInner.add(envSym)
      qtyOuterToInner.add(ty.qty)
      reprTypeVars = @[NimNode(nil)] & reprTypeVars
    body = body.scope.bdy
    ty = ty.scope.bdy
    inc binderPos
  if sigIdx != sig.len - 1:
    failurePath = "body"
    failureReason = runtimePathDiagnostic(
      "definition body does not consume its Pi binders", failurePath)
    return nil
  if body.isNil or body.kind == tLam:
    failurePath = "body"
    failureReason = runtimePathDiagnostic(
      "definition body retains a lambda after its Pi binders",
      failurePath)
    return nil
  var env: seq[NimNode] = @[]
  let codegenEnv = if etaExpanded: bodyEnvOuterToInner
                   else: envOuterToInner
  for i in countdown(codegenEnv.high, 0):
    env.add(codegenEnv[i])
  var prologue = newStmtList()
  for adapter in callbackAdapters:
    prologue.add(adapter)
  for i, psym in params:
    if dischargeCheckedBody: break
    if i >= paramEponymTypes.len: continue
    if i >= paramRts.len:
      appendRuntimeScalarChecks(ctx, paramEponymTypes[i], psym, prologue,
        dischargeBoolArgs)
    elif not reprTypeHasLiveVector(paramRts[i]) and
        not reprTypeHasIndexedFamily(paramRts[i]):
      # Scalar-only positions validate before Vec positions, in
      # parameter order within each group -- the order the two walks
      # emitted, preserved by the unified walk's callers.
      let discardedShape = newStmtList()
      appendBoundaryChecks(ctx, paramRts[i], paramEponymTypes[i], psym,
        @[], @[], false, discardedShape, prologue, failureReason,
        dischargeBool = dischargeBoolArgs)
      if failureReason.len > 0:
        failurePath = if paramRts[i].sourcePath.len > 0:
                        paramRts[i].sourcePath
                      else: "arg" & $i
        failureReason = runtimePathDiagnostic(failureReason,
          failurePath)
        return nil
  for check in (if dischargeCheckedBody: @[] else: vecChecks):
    let shapeChecks = newStmtList()
    let scalarChecks = newStmtList()
    appendBoundaryChecks(ctx, check.repr, check.eponymType, check.psym,
      check.preEnv, check.preQtys, true, shapeChecks, scalarChecks,
      failureReason, dischargeBool = dischargeBoolArgs)
    if failureReason.len > 0:
      failurePath = if check.repr.sourcePath.len > 0:
                      check.repr.sourcePath
                    else: "arg"
      failureReason = runtimePathDiagnostic(failureReason, failurePath)
      return nil
    for stmt in shapeChecks: prologue.add(stmt)
    for stmt in scalarChecks: prologue.add(stmt)
  let savedTypeVars = ctx.reprTypeVars
  let savedEnvBaseLen = ctx.reprEnvBaseLen
  ctx.reprTypeVars = if etaExpanded: bodyReprTypeVars else: reprTypeVars
  ctx.reprEnvBaseLen = env.len
  # The body is in the result descriptor's position: a constructor
  # chain selects the result's array/seq shape (a dependent Sigma
  # result's seq second component, a literal-length array result),
  # and an existing value of the other shape fails closed by name.
  let savedExpected = ctx.expectedRepr
  let savedHasExpected = ctx.hasExpectedRepr
  var bodyCode: NimNode
  try:
    try:
      ctx.rejectExistingArraySeqMismatch(body, env, sig[^1],
        "a definition result")
      ctx.expectedRepr = sig[^1]
      ctx.hasExpectedRepr = true
      let recordProjection = cgReprRecordProjection(d.name, env, sig)
      if not recordProjection.isNil:
        bodyCode = recordProjection
      else:
        let recordTuple = cgReprRecordTuple(ctx, body, env, sig[^1])
        bodyCode = if not recordTuple.isNil: recordTuple
                   elif etaExpanded:
                     cgReprFuncValue(ctx, body, env, etaExpected)
                   elif sig[^1].kind == repFunc:
                     cgReprFuncValue(ctx, body, env, sig[^1])
                   else: cgRepr(ctx, body, env)
    except CgUnsupported as e:
      # Operation-lowering failure inside the body (#805 row 8): blame
      # the body unless the raising site knew a signature position
      # (the array/seq mismatch diagnostics do).
      failurePath = if e.path.len > 0: e.path else: "body"
      failureSelfExplaining = e.selfExplaining
      failureReason = runtimePathDiagnostic(e.msg, failurePath)
      return nil
  finally:
    ctx.reprTypeVars = savedTypeVars
    ctx.reprEnvBaseLen = savedEnvBaseLen
    ctx.expectedRepr = savedExpected
    ctx.hasExpectedRepr = savedHasExpected
  if etaExpanded:
    var appliedBody = newCall(bodyCode)
    for etaParam in etaParams:
      appliedBody.add(etaParam)
    bodyCode = appliedBody
  if not dischargeCheckedBody and
      not reprPlanNeedsInvocationAdapter(sig[^1]):
    # A returned callback's adapter closure may capture an adapted
    # parameter through its index environment; that shape keeps
    # every adapter closure (#581 Gate 4 inlining is for the
    # invoke-only case).
    inlineCallbackAdapterCalls(callbackAdapters, prologue, bodyCode)
  var formal = newNimNode(nnkFormalParams)
  formal.add(nimReprType(sig[^1]))
  for i, psym in params:
    # Issue #413: a quantity-1 seq parameter whose body needs
    # ownership of its argument buffer takes it `sink`: the caller
    # moves the buffer in instead of sharing it. `sink` is a move
    # hint only — value semantics are unchanged, and an lvalue
    # argument is still copied by the caller, so the boundary never
    # aliases a caller-retained buffer. A body that only reads the
    # parameter borrows it instead (#581 Gate 4): a plain formal is
    # borrow-elided at the wrapper-to-direct pass, so a read-only
    # Vec crossing copies nothing.
    if paramQtys[i] == q1 and paramRts[i].kind == repSeq and
        seqParamNeedsOwnership(psym,
          @[callbackAdapters, prologue, bodyCode]):
      formal.add(newIdentDefs(psym,
        newTree(nnkCommand, ident"sink", paramTypes[i]), newEmptyNode()))
    else:
      formal.add(newIdentDefs(psym, paramTypes[i], newEmptyNode()))
  var procNode = newNimNode(nnkProcDef)
  let emitName = if reprName.len > 0: reprName else: cgReprName(d.name)
  # A discharged body entry is an implementation detail of the typed
  # wrapper in this module. Exporting it would let importing Nim code call
  # the unchecked fast path directly and skip Bool boundary validation.
  let emittedName = if reprSymbol.isNil: ident(emitName) else: reprSymbol
  procNode.add(if dischargeBoolArgs or dischargeCheckedBody: emittedName
               else: newTree(nnkPostfix, ident"*", emittedName))
  procNode.add(newEmptyNode())
  # Issue #866/#581: a Univ binder whose type appears nowhere in the
  # compiled signature (its only value argument was erased, or it is
  # phantom) cannot be inferred by Nim from a call. When the body does
  # not mention it either, the parameter is dropped from the direct
  # proc (the typed wrapper keeps it; it is part of the checked
  # interface). A binder mentioned only in the body is kept as a
  # generic parameter of the direct proc: the standalone definition
  # admits, and instantiation is explicit (`ghide[int, string](x)`,
  # the typed wrapper passing its own parameters explicitly), exactly
  # Nim's semantics for a body-only generic parameter. Checked call
  # sites still specialize. The one shape that stays fail-closed by
  # name is a body-only parameter alongside a generic parameter the
  # wrapper cannot name explicitly (an anonymous Univ binder, or a
  # pure-length binder that is not a bracket binder): explicit
  # instantiation must list every parameter, and those have no
  # wrapper-scope name to list.
  proc mentionsIdent(node: NimNode, name: string): bool =
    if node.isNil: return false
    if node.kind in {nnkIdent, nnkSym} and $node == name: return true
    for child in node:
      if mentionsIdent(child, name): return true
    false
  var binderNames: seq[string] = @[]
  var binderErased: seq[bool] = @[]
  var binderTy = d.tyTm
  while not binderTy.isNil and binderTy.kind == tPi:
    binderNames.add(binderTy.scope.adv)
    # A bracket binder (`[n: Nat]`) is quantity-0; an ordinary value
    # binder that happens to be pure-length is not, and the wrapper
    # has no static parameter of that name to list explicitly.
    binderErased.add(binderTy.qty == q0)
    binderTy = binderTy.scope.bdy
  var genericParams = newNimNode(nnkGenericParams)
  var genericArgNames: seq[string] = @[]
  var hasBodyOnlyGeneric = false
  var unnameableGeneric = ""
  for i in 0 ..< max(staticPositions.len, genericTypePositions.len):
    if i < genericTypePositions.len and genericTypePositions[i]:
      let typeName = genericTypeNames[i]
      if not mentionsIdent(formal, typeName):
        if mentionsIdent(bodyCode, typeName) or
            mentionsIdent(prologue, typeName) or
            mentionsIdent(callbackAdapters, typeName):
          hasBodyOnlyGeneric = true
          if i >= binderNames.len or
              binderNames[i].strip() in ["", "_"]:
            unnameableGeneric = typeName
        else:
          continue
      genericParams.add(newIdentDefs(ident(typeName),
        newEmptyNode(), newEmptyNode()))
      genericArgNames.add(typeName)
    elif i < staticPositions.len and staticPositions[i]:
      genericParams.add(newIdentDefs(ident("eponymN" & $i),
        newTree(nnkBracketExpr, ident"static", ident"int"), newEmptyNode()))
      if i < binderNames.len and binderErased[i] and
          binderNames[i].strip() notin ["", "_"]:
        genericArgNames.add(binderNames[i])
      else:
        genericArgNames.add("")
        if unnameableGeneric.len == 0:
          unnameableGeneric = "eponymN" & $i
  if hasBodyOnlyGeneric and unnameableGeneric.len > 0:
    failurePath = "body"
    failureSelfExplaining = true
    failureReason = runtimePathDiagnostic(
      "generic type parameter mentioned only in the body of '" &
      d.name & "' needs explicit instantiation, but generic " &
      "parameter '" & unnameableGeneric & "' has no name the typed " &
      "wrapper can list; it keeps call-site specialization for " &
      "checked callers", failurePath)
    return nil
  if not genericArgsOut.isNil: genericArgsOut[] = genericArgNames
  if not bodyOnlyGenericOut.isNil:
    bodyOnlyGenericOut[] = hasBodyOnlyGeneric
  procNode.add(if genericParams.len > 0: genericParams else: newEmptyNode())
  procNode.add(formal)
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  # Source positions (issue #329 acceptance, inherited by #330): runtime
  # errors raised while evaluating compiled code report the definition's
  # source location.
  procNode.setLineInfo(LineInfo(filename: locFile, line: locLine, column: 0))
  var bodyStmts = newStmtList()
  for s in prologue:
    bodyStmts.add(s)
  let checkedResult = genSym(nskLet, "cgReprScalarResult")
  # Result obligations are stated in the result type's context: an
  # eta-expanded result's indices may mention the eta binders, which
  # the body environment does not contain (#867).
  var resultEnv = env
  if etaExpanded:
    resultEnv = @[]
    for i in countdown(etaParams.high, 0):
      resultEnv.add(etaParams[i])
    for v in env: resultEnv.add(v)
  let resultChecks = newStmtList()
  var resultValue = checkedResult
  if dischargeCheckedBody:
    discard  # checked-body caller trusts the canonical result (#805)
  elif reprPlanNeedsInvocationAdapter(sig[^1]):
    # A returned callback (or container of callbacks) mentioning a Vec
    # gets the same invocation adapter as a parameter, so host calls
    # after the definition returns still validate Vec lengths.
    var resultQtys: seq[Quantity] = @[]
    for i in countdown(qtyOuterToInner.high, 0):
      resultQtys.add(qtyOuterToInner[i])
    let adapted = adaptVecCallbackValue(ctx, sig[^1],
      if etaExpanded: etaResultTy else: ty, checkedResult,
      resultEnv, resultQtys, reprTypeVars, failureReason)
    if adapted.isNil:
      failurePath = if sig[^1].sourcePath.len > 0: sig[^1].sourcePath
                    else: "result"
      failureReason = runtimePathDiagnostic(failureReason, failurePath)
      return nil
    let adaptedSym = genSym(nskLet, "cgCheckedVecCallbackResult")
    resultChecks.add(newLetStmt(adaptedSym, adapted))
    resultValue = adaptedSym
    # The adapter owns the lengths; the scalar phase still runs on
    # the data parts of the result position.
    let discardedShape = newStmtList()
    appendBoundaryChecks(ctx, sig[^1],
      if etaExpanded: etaResultTy else: ty, checkedResult, resultEnv,
      resultQtys, false, discardedShape, resultChecks, failureReason)
    if failureReason.len > 0:
      failurePath = if sig[^1].sourcePath.len > 0: sig[^1].sourcePath
                    else: "result"
      failureReason = runtimePathDiagnostic(failureReason, failurePath)
      return nil
  else:
    var resultQtys: seq[Quantity] = @[]
    for i in countdown(qtyOuterToInner.high, 0):
      resultQtys.add(qtyOuterToInner[i])
    let shapeChecks = newStmtList()
    let scalarChecks = newStmtList()
    appendBoundaryChecks(ctx, sig[^1],
      if etaExpanded: etaResultTy else: ty, checkedResult, resultEnv,
      resultQtys, reprTypeHasLiveVector(sig[^1]), shapeChecks,
      scalarChecks, failureReason)
    if failureReason.len > 0:
      failurePath = if sig[^1].sourcePath.len > 0: sig[^1].sourcePath
                    else: "result"
      failureReason = runtimePathDiagnostic(failureReason, failurePath)
      return nil
    for stmt in shapeChecks: resultChecks.add(stmt)
    for stmt in scalarChecks: resultChecks.add(stmt)
  if resultChecks.len == 0:
    bodyStmts.add(bodyCode)
  else:
    bodyStmts.add(newLetStmt(checkedResult, bodyCode))
    for check in resultChecks:
      bodyStmts.add(check)
    bodyStmts.add(resultValue)
  procNode.add(bodyStmts)
  procNode

proc canCompileGenericDefRepr(ctx: CodegenCtx, d: ElabDef,
                              reason: var string,
                              reasonPath: var string,
                              reasonSelfExplaining: var bool): bool =
  ## Probe the same representation emitter used by the runtime closure pass.
  ## Emit a standalone Nim generic whenever the direct representation
  ## backend can lower the checked body with the declared type parameters.
  ## Unsupported operations still keep the established call-site
  ## specialization path.
  var probeCtx = ctx
  try: discard ctx.compiledReprInfo(d)
  except CgUnsupported as e:
    reason = e.msg
    reasonPath = e.path
    reasonSelfExplaining = e.selfExplaining
    return false
  # A phantom Univ binder (#581: `gIsZero (A : Univ) (n : Nat) :
  # Bool`) records no generic type position -- the parameter is
  # dropped from the direct proc -- but the definition still needs
  # a standalone representation proc when a descriptor index
  # evaluates through it and no signature mentions it. The probe
  # below decides, exactly as for relevant parameters.
  # Issue #866: a relevant Univ binder no longer restricts the generic
  # route to List folds. The probe below is the decision: whenever the
  # direct backend lowers the body with the type parameters abstract
  # (transport, projection, pair/container construction, eliminators
  # over containers of the abstract type), one Nim generic proc is
  # emitted and call sites instantiate it. Bodies the probe cannot
  # lower keep call-site specialization, and a standalone definition
  # with no specializing caller fails closed by name under strict
  # compilation -- never silent boxing. Equality elimination over a
  # generic parameter admits for imported helpers exactly as for
  # block-local ones (the erased proof passes the base value through
  # at the abstract carrier); the earlier imported exclusion was a
  # macro-budget workaround, retired by recording this probe's
  # verdict for emission and skipping the dead body entry of an
  # imported inline generic (see `classifyRuntimeClosure` and the
  # checked-entry/body split below).
  # Pure length binders are represented by static Nim parameters and
  # `array[n, T]` in both the generated proc and the typed wrapper. The
  # wrapper performs the same structural signature check as other direct
  # generic procs before calling the emitted implementation.
  let probe = compileDefProcRepr(d, probeCtx, "", 0, reason,
    failurePath = reasonPath,
    failureSelfExplaining = reasonSelfExplaining)
  not probe.isNil

proc compilePostulateProcRepr(postulateName: string, ty: Term,
                              binding: PostulateReprBinding,
                              ctx: var CodegenCtx,
                              globals: Globals,
                              locFile: string, locLine: int,
                              failureReason: var string,
                              failurePath: var string,
                              failureSelfExplaining: var bool): NimNode =
  ## Emit a representation-tier forwarder for a host-bound postulate:
  ## `proc <binding.forwarderName>*(p1: T1, ...): R = hostImpl(p1, ...)`.
  ## The boundary is the identity (issue #401): every formal and the
  ## result are already the host representations, so the host procedure is
  ## called directly with no `Value` allocated and no codec run — except
  ## a literal-length `Vec` parameter, which crosses to the forwarder as
  ## a fixed array and is passed directly to the host procedure. The host
  ## declaration is the contract at this identity boundary.
  ## A `Sig` result is the host tuple the bound procedure returns.
  ## Arguments and result still validate at the forwarder (#867):
  ## scalar domains and indexed-family stored indices (bare, in
  ## containers, dependent on earlier value binders) reject before
  ## the host runs and before a forged result reaches checked code.
  ## Vec lengths and indices mentioning a dropped index binder have
  ## no denotation here -- the binder is not in the host ABI -- so
  ## those defer exactly as an erased binder defers at the direct
  ## entry; the descriptor walk still checks tag and payloads.
  ##
  ## Returns nil when the postulate's type is outside the representation
  ## fragment, or when the representable arity disagrees with the binding's
  ## declared argument count (callers then keep the Phase 1 backend).
  ## Quantity-0 binders have no Nim formal parameters.
  failurePath = ""
  failureSelfExplaining = false
  var fullSig =
    try: ctx.reprSigOfType(ty)
    except CgUnsupported as e:
      failurePath = e.path
      failureSelfExplaining = e.selfExplaining
      failureReason = e.msg
      return nil
  let postStatic = newSeq[bool](piQuantities(ty).len)
  var postBinderPos = 0
  var postSigIdx = 0
  var postTy = ty
  while postTy != nil and postTy.kind == tPi:
    if postTy.qty != q0:
      demoteNonStaticArrays(ctx, fullSig[postSigIdx], postBinderPos, postStatic)
      ctx.classifyReprPlan(fullSig[postSigIdx])
      inc postSigIdx
    inc postBinderPos
    postTy = postTy.scope.bdy
  demoteNonStaticArrays(ctx, fullSig[^1], postBinderPos, postStatic)
  ctx.classifyReprPlan(fullSig[^1])
  let indexPositions = postulateIndexPositions(globals, ty,
    binding.argCount)
  let fullQtys = piQuantities(ty)
  var argEponymTypes: seq[Term] = @[]
  var resultEponymType = ty
  var binderPos = 0
  while not resultEponymType.isNil and resultEponymType.kind == tPi:
    if binderPos < fullQtys.len and fullQtys[binderPos] != q0 and
        (binderPos >= indexPositions.len or not indexPositions[binderPos]):
      argEponymTypes.add(resultEponymType.dom)
    resultEponymType = resultEponymType.scope.bdy
    inc binderPos
  var sig: seq[ReprType] = @[]
  var fullArg = 0
  for rt in fullSig[0 ..< fullSig.len - 1]:
    if fullArg >= indexPositions.len or not indexPositions[fullArg]:
      sig.add(rt)
    inc fullArg
  sig.add(fullSig[^1])
  if sig.len - 1 != binding.argCount:
    failurePath = "arg" & $binding.argCount
    failureReason = runtimePathDiagnostic(
      "postulate '" & postulateName & "' has " &
      $(sig.len - 1) & " representable arguments but its host binding " &
      "declares " & $binding.argCount, failurePath)
    return nil
  var formal = newNimNode(nnkFormalParams)
  formal.add(nimReprType(sig[^1]))
  var argSyms: seq[NimNode] = @[]
  # Issue #413: quantities of the non-erased binders, outermost first,
  # aligned with the sig positions (reprSigOfType drops q0 binders).
  var argQtys: seq[Quantity] = @[]
  for i, qty in fullQtys:
    if qty != q0 and (i >= indexPositions.len or not indexPositions[i]):
      argQtys.add(qty)
  for i, rt in sig[0 ..< sig.len - 1]:
    let psym = genSym(nskParam, "cgReprPostArg" & $argSyms.len)
    let rtNim = nimReprType(rt)
    # A quantity-1 seq parameter takes ownership of its argument buffer.
    let ftype = if i < argQtys.len and argQtys[i] == q1 and
        rt.kind == repSeq:
      newTree(nnkCommand, ident"sink", rtNim)
    else: rtNim
    formal.add(newIdentDefs(psym, ftype, newEmptyNode()))
    argSyms.add(psym)
  var call = newCall(copyNimTree(binding.implementation))
  for s in argSyms:
    call.add(s)
  # Boundary-check environments (#867): every Pi binder in order,
  # innermost-first per position. Representable binders denote their
  # formal; quantity-0 and dropped index binders get a placeholder
  # at quantity 0, which defers index matches mentioning them (the
  # descriptor walk still runs) as at the direct entry.
  var argEnvs: seq[seq[NimNode]] = @[]
  var argEnvQtys: seq[seq[Quantity]] = @[]
  var envOuterToInner: seq[NimNode] = @[]
  var qtyOuterToInner: seq[Quantity] = @[]
  var envTy = ty
  var envBinderPos = 0
  var envArgIdx = 0
  while not envTy.isNil and envTy.kind == tPi:
    let representable = envBinderPos < fullQtys.len and
      fullQtys[envBinderPos] != q0 and
      (envBinderPos >= indexPositions.len or
        not indexPositions[envBinderPos])
    if representable:
      var preEnv: seq[NimNode] = @[]
      var preQtys: seq[Quantity] = @[]
      for i in countdown(envOuterToInner.high, 0):
        preEnv.add(envOuterToInner[i])
        preQtys.add(qtyOuterToInner[i])
      argEnvs.add(preEnv)
      argEnvQtys.add(preQtys)
      if envArgIdx < argSyms.len:
        envOuterToInner.add(argSyms[envArgIdx])
      else:
        envOuterToInner.add(ident("cgReprPostDropped" & $envBinderPos))
      qtyOuterToInner.add(fullQtys[envBinderPos])
      inc envArgIdx
    else:
      envOuterToInner.add(ident("cgReprPostDropped" & $envBinderPos))
      qtyOuterToInner.add(q0)
    envTy = envTy.scope.bdy
    inc envBinderPos
  var resultEnv: seq[NimNode] = @[]
  var resultEnvQtys: seq[Quantity] = @[]
  for i in countdown(envOuterToInner.high, 0):
    resultEnv.add(envOuterToInner[i])
    resultEnvQtys.add(qtyOuterToInner[i])
  var body = newStmtList()
  for i, argSym in argSyms:
    if i >= argEponymTypes.len or i >= sig.len - 1: continue
    let shapeChecks = newStmtList()
    let scalarChecks = newStmtList()
    appendBoundaryChecks(ctx, sig[i], argEponymTypes[i], argSym,
      argEnvs[i], argEnvQtys[i], false, shapeChecks, scalarChecks,
      failureReason)
    if failureReason.len > 0:
      failurePath = if sig[i].sourcePath.len > 0: sig[i].sourcePath
                    else: "arg" & $i
      failureReason = runtimePathDiagnostic(failureReason, failurePath)
      return nil
    for check in shapeChecks: body.add(check)
    for check in scalarChecks: body.add(check)
  let checkedResult = genSym(nskLet, "cgReprPostScalarResult")
  let resultShapeChecks = newStmtList()
  var resultChecks = newStmtList()
  appendBoundaryChecks(ctx, sig[^1], resultEponymType, checkedResult,
    resultEnv, resultEnvQtys, false, resultShapeChecks, resultChecks,
    failureReason)
  if failureReason.len > 0:
    failurePath = if sig[^1].sourcePath.len > 0: sig[^1].sourcePath
                  else: "result"
    failureReason = runtimePathDiagnostic(failureReason, failurePath)
    return nil
  if resultShapeChecks.len > 0:
    let combined = newStmtList()
    for check in resultShapeChecks: combined.add(check)
    for check in resultChecks: combined.add(check)
    resultChecks = combined
  if resultChecks.len == 0:
    body.add(call)
  else:
    body.add(newLetStmt(checkedResult, call))
    for check in resultChecks:
      body.add(check)
    body.add(checkedResult)
  var procNode = newNimNode(nnkProcDef)
  procNode.add(newTree(nnkPostfix, ident"*", ident(binding.forwarderName)))
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  procNode.add(formal)
  procNode.add(newEmptyNode())
  procNode.add(newEmptyNode())
  procNode.setLineInfo(LineInfo(filename: locFile, line: locLine, column: 0))
  procNode.add(body)
  procNode

proc substTypeBinders409(ty: Term, typeArgNames: seq[string],
                         globals: Globals,
                         valueDomains: var seq[Term],
                         isTypeBinder: var seq[bool]): Term =
  ## Issue #409 slice 3: walk a postulate's Pi spine outermost-first,
  ## substituting each type-binder position (domain is a universe) with
  ## the corresponding concrete type from `typeArgNames` (Pi-spine order)
  ## and dropping the binder; value-binder domains are collected fully
  ## substituted. Returns the substituted result type. Raises
  ## CgUnsupported when the spine and the instantiation disagree or a
  ## type name has no global term. `subst` (eponym_init) drops the
  ## substituted binder and shifts the rest, so kept value binders stay
  ## correctly indexed.
  var rest = ty
  var typeIdx = 0
  while not rest.isNil and rest.kind == tPi:
    let isTy = not rest.dom.isNil and rest.dom.kind == tType
    isTypeBinder.add(isTy)
    if isTy:
      if typeIdx >= typeArgNames.len:
        raise newException(CgUnsupported,
          "more type binders than instantiation type arguments")
      let tname = typeArgNames[typeIdx]
      if tname notin globals or globals[tname].tm.isNil:
        raise newException(CgUnsupported,
          "instantiation type '" & tname & "' has no global term")
      rest = subst(rest.scope.bdy, 0, globals[tname].tm)
      inc typeIdx
    else:
      valueDomains.add(rest.dom)
      rest = rest.scope.bdy
  if typeIdx != typeArgNames.len:
    raise newException(CgUnsupported,
      "fewer type binders than instantiation type arguments")
  rest

proc reprArgHasBoolDataLeaf(rt: ReprType): bool =
  ## A Bool-as-int leaf in a data position of an argument descriptor
  ## (#805): the typed wrapper converts it `bool -> 0/1`, so a body
  ## entry can discharge its canonicality check. Callback-internal
  ## Bool leaves do not count: their conversion runs the other way
  ## (or not at all) and the invocation adapter validates them.
  if rt.recordFields.len > 0:
    return rt.recordFields.anyIt(reprArgHasBoolDataLeaf(it.rt))
  case rt.kind
  of repInt:
    rt.identityName == "Bool"
  of repSigma:
    rt.sigmaFields.anyIt(reprArgHasBoolDataLeaf(it))
  of repSeq, repArray, repOption:
    not rt.elem.isNil and reprArgHasBoolDataLeaf(rt.elem[])
  else:
    false

proc reprPositionHasValidationObligation(rt: ReprType): bool =
  ## The checked entry emits a boundary check (scalar domain, Vec
  ## length, indexed-family index, callback invocation adapter) for
  ## this position, so a checked-body entry discharging it saves a
  ## redundant scan at internal call sites (#805 Gate 4).
  rt.checkedDependentVecCallback or
    {rcapValidate, rcapValidateShape} * rt.capabilities != {}

proc reprSigHasValidationObligation(sig: seq[ReprType]): bool =
  sig.anyIt(reprPositionHasValidationObligation(it))

proc reprPositionHasIndexedLeaf*(rt: ReprType): bool =
  ## An indexed-family leaf sits in this position, so the typed
  ## wrapper's guard walk is the obligation's authority there.
  if rt.recordFields.len > 0:
    return rt.recordFields.anyIt(reprPositionHasIndexedLeaf(it.rt))
  case rt.kind
  of repIndexedNat:
    true
  of repSigma:
    rt.sigmaFields.anyIt(reprPositionHasIndexedLeaf(it))
  of repSeq, repArray, repOption:
    not rt.elem.isNil and reprPositionHasIndexedLeaf(rt.elem[])
  of repFunc:
    (not rt.funcDom.isNil and reprPositionHasIndexedLeaf(rt.funcDom[])) or
      (not rt.funcCod.isNil and reprPositionHasIndexedLeaf(rt.funcCod[]))
  else:
    false

proc reprArgObligationsWrapperDischarged(rt: ReprType): bool =
  ## Every validation obligation in this argument position is
  ## discharged by the typed wrapper itself: a Bool-as-int data
  ## leaf it converts `bool -> 0/1`, or an indexed-family leaf its
  ## guard walk validates (descriptor result/child indices, payload
  ## scalar domains, Vec/Mat payload lengths -- the same walk the
  ## direct entry runs, with the binder index the direct entry
  ## cannot see). The wrapper may then select the checked-body
  ## entry instead of paying both walks (Gate 4: four walks per
  ## `passAny` call measured ~130 ns/node after descriptor-table
  ## allocation was removed). Any other obligation (Nat domain,
  ## live Vec length, callback) keeps the wrapper on the checked
  ## entry, the one authority for it. A mapped record keeps the
  ## Bool-only rule: the guard walk does not recurse into record
  ## fields, so it cannot discharge a family field there.
  if rt.recordFields.len > 0:
    return rt.recordFields.allIt(
      not reprPositionHasIndexedLeaf(it.rt) and
        reprArgObligationsWrapperDischarged(it.rt))
  case rt.kind
  of repIndexedNat:
    true
  of repInt:
    rt.identityName in ["Bool", "Int"]
  of repSigma:
    rt.sigmaFields.allIt(reprArgObligationsWrapperDischarged(it))
  of repSeq:
    not rt.isVector and not rt.elem.isNil and
      reprArgObligationsWrapperDischarged(rt.elem[])
  of repArray, repOption:
    not rt.elem.isNil and reprArgObligationsWrapperDischarged(rt.elem[])
  of repFunc:
    false
  else:
    not reprPositionHasValidationObligation(rt)

proc reprResultObligationsWrapperDischarged(rt: ReprType): bool =
  ## Result counterpart: the wrapper's indexed-family guard on the
  ## result discharges the direct entry's result walk. A Bool-as-int
  ## result leaf does not discharge (conversion runs `int -> bool`
  ## and canonicality is the checked entry's to enforce), so it
  ## keeps the checked entry, as before.
  if rt.recordFields.len > 0:
    return not reprPositionHasValidationObligation(rt)
  case rt.kind
  of repIndexedNat:
    true
  of repInt:
    rt.identityName == "Int"
  of repSigma:
    rt.sigmaFields.allIt(reprResultObligationsWrapperDischarged(it))
  of repSeq:
    not rt.isVector and not rt.elem.isNil and
      reprResultObligationsWrapperDischarged(rt.elem[])
  of repArray, repOption:
    not rt.elem.isNil and reprResultObligationsWrapperDischarged(rt.elem[])
  of repFunc:
    false
  else:
    not reprPositionHasValidationObligation(rt)

proc reprSigWrapperCanSelectBodyEntry*(sig: seq[ReprType]): bool =
  ## Typed-wrapper selection of the checked-body entry (#805): sound
  ## only when the wrapper discharged every argument obligation
  ## (Bool conversion or indexed-family guard) and every result
  ## obligation (indexed-family guard, or none). The wrapper side
  ## additionally verifies the guard was actually emitted for each
  ## indexed position before selecting.
  sig.len > 0 and
    sig[0 ..< sig.len - 1].allIt(
      reprArgObligationsWrapperDischarged(it)) and
    reprResultObligationsWrapperDischarged(sig[^1])

proc reprScalarCallbackLeaves(rt: ReprType):
    tuple[ok: bool, doms: seq[ReprType], cod: ReprType,
          hasBoolInt: bool] =
  ## A callback whose flattened telescope leaves are all scalars
  ## with an identity or Bool-as-int surface spelling (`Bool`,
  ## `Nat`, `Int`, native `bool`, unit), at least one of them a
  ## Bool-as-int leaf -- the shape whose typed-wrapper conversion
  ## is a pure scalar expression per leaf, so it can inline at
  ## invoke sites instead of allocating a conversion closure
  ## (#581 Gate 4). A container, Sigma, nested-callback, opaque,
  ## or indexed leaf keeps the conversion closure: its conversion
  ## rebuilds or validates structure the scalar inline cannot.
  if rt.kind != repFunc or rt.recordFields.len > 0:
    return (false, @[], rt, false)
  var doms: seq[ReprType] = @[]
  var cur = rt
  while cur.kind == repFunc:
    if cur.funcDom.isNil or cur.funcCod.isNil or
        cur.recordFields.len > 0:
      return (false, @[], rt, false)
    doms.add(cur.funcDom[])
    cur = cur.funcCod[]
  var hasBoolInt = false
  for leaf in doms & @[cur]:
    if leaf.recordFields.len > 0:
      return (false, @[], rt, false)
    case leaf.kind
    of repUnit, repBool:
      discard
    of repInt:
      if leaf.identityName notin ["Bool", "Nat", "Int"]:
        return (false, @[], rt, false)
      if leaf.identityName == "Bool":
        hasBoolInt = true
    else:
      return (false, @[], rt, false)
  (true, doms, cur, hasBoolInt)

proc reprIsScalarBoolCallback(rt: ReprType): bool =
  # Allocation-free walk: this predicate runs for every
  # definition in a block at macro time, and big blocks sit
  # near the Nim VM iteration limit.
  if rt.kind != repFunc or rt.recordFields.len > 0:
    return false
  var hasBoolInt = false
  var cur = rt
  while cur.kind == repFunc:
    if cur.funcDom.isNil or cur.funcCod.isNil or
        cur.recordFields.len > 0:
      return false
    let leaf = cur.funcDom[]
    if leaf.recordFields.len > 0:
      return false
    case leaf.kind
    of repUnit, repBool:
      discard
    of repInt:
      if leaf.identityName notin ["Bool", "Nat", "Int"]:
        return false
      if leaf.identityName == "Bool":
        hasBoolInt = true
    else:
      return false
    cur = cur.funcCod[]
  if cur.recordFields.len > 0:
    return false
  case cur.kind
  of repUnit, repBool:
    discard
  of repInt:
    if cur.identityName notin ["Bool", "Nat", "Int"]:
      return false
    if cur.identityName == "Bool":
      hasBoolInt = true
  else:
    return false
  hasBoolInt

proc reprSurfaceResultDischarged(rt: ReprType): bool =
  ## Result counterpart for the surface-callback entry: the body
  ## produces canonical values from canonical inputs, and a
  ## surface callback's Bool result converts to a canonical int
  ## while its Nat result validates at the invoke site, so scalar
  ## Bool/Nat/Int result leaves need no checked-entry walk. A
  ## returned callback or live Vec keeps the checked entry, whose
  ## invocation adapter / length walk is the authority there.
  if rt.recordFields.len > 0:
    return reprResultObligationsWrapperDischarged(rt)
  case rt.kind
  of repIndexedNat, repUnit, repBool:
    true
  of repInt:
    rt.identityName in ["Bool", "Nat", "Int"]
  of repSigma:
    rt.sigmaFields.allIt(reprSurfaceResultDischarged(it))
  of repSeq:
    not rt.isVector and not rt.elem.isNil and
      reprSurfaceResultDischarged(rt.elem[])
  of repArray, repOption:
    not rt.elem.isNil and reprSurfaceResultDischarged(rt.elem[])
  of repFunc:
    false
  else:
    not reprPositionHasValidationObligation(rt)

proc reprSigWrapperCanSelectSurfaceEntry*(sig: seq[ReprType]): bool =
  ## Typed-wrapper selection of the surface-callback entry
  ## (#581 Gate 4): at least one argument is a scalar Bool-as-int
  ## callback the entry takes at its surface spelling, every
  ## other argument obligation is wrapper-discharged exactly as
  ## for the body entry, and the result is surface-discharged.
  ## The wrapper side additionally verifies its own adapter plan
  ## for each callback argument is the scalar conversion and
  ## that any indexed-family guard was actually emitted.
  if sig.len == 0:
    return false
  # Cheap pre-scan first: this predicate runs for every
  # definition in a block at macro time, and the discharged
  # walks below recurse whole descriptor types -- evaluating
  # them for definitions with no scalar Bool callback is
  # macro VM work big blocks cannot spare.
  var hasScalarCallback = false
  for rt in sig[0 ..< sig.len - 1]:
    if reprIsScalarBoolCallback(rt):
      hasScalarCallback = true
      break
  if not hasScalarCallback:
    return false
  for rt in sig[0 ..< sig.len - 1]:
    if not reprIsScalarBoolCallback(rt) and
        not reprArgObligationsWrapperDischarged(rt):
      return false
  reprSurfaceResultDischarged(sig[^1])

proc surfaceCallbackEntryNode(procNode: NimNode,
                              sig: seq[ReprType]): NimNode =
  ## Rewrite a discharged body entry into the surface-callback
  ## entry (#581 Gate 4): each scalar Bool-as-int callback
  ## parameter takes its surface proc type (`proc(bool): bool`
  ## where the direct entry takes `proc(int): int`), and every
  ## invoke site inlines the leaf conversions -- Bool arguments
  ## convert canonical int to bool, a Bool result converts back
  ## to a canonical int, a Nat result validates nonnegativity,
  ## exactly the obligations the typed wrapper's conversion
  ## closure plus the direct entry's invocation adapter
  ## discharged between them. The typed wrapper then passes the
  ## host callback through unwrapped, allocating no conversion
  ## closure environment per crossing. Returns nil when a
  ## callback escapes (returned, stored, passed on, aliased,
  ## partially applied) or is invoked from more than eight call
  ## sites: that shape keeps the conversion closure, so
  ## conversion still runs on every host invocation after the
  ## definition returns.
  if procNode.isNil or procNode.kind != nnkProcDef or
      procNode.len < 7 or procNode[3].kind != nnkFormalParams or
      procNode[6].kind != nnkStmtList:
    return nil
  # Freshen every locally declared symbol: the surface entry
  # may be a copy of the body entry, and one genSym cannot be
  # declared by two procs (the callback parameter even carries
  # a different proc type in each). External symbols -- callees,
  # validators, constructors -- keep their identity.
  var declared: seq[tuple[old, fresh: NimNode]] = @[]
  proc collectDeclared(node: NimNode) =
    if node.isNil:
      return
    case node.kind
    of nnkLetSection, nnkVarSection, nnkConstSection:
      for defs in node:
        if defs.kind == nnkIdentDefs:
          for i in 0 ..< defs.len - 2:
            var nameNode = defs[i]
            if nameNode.kind == nnkPragmaExpr:
              nameNode = nameNode[0]
            if nameNode.kind == nnkPostfix:
              nameNode = nameNode[1]
            if nameNode.kind in {nnkIdent, nnkSym}:
              declared.add((nameNode, genSym(
                if node.kind == nnkVarSection: nskVar else: nskLet,
                $nameNode)))
    of nnkFormalParams:
      for defs in node:
        if defs.kind == nnkIdentDefs:
          for i in 0 ..< defs.len - 2:
            var nameNode = defs[i]
            if nameNode.kind == nnkPragmaExpr:
              nameNode = nameNode[0]
            if nameNode.kind in {nnkIdent, nnkSym}:
              declared.add((nameNode,
                genSym(nskParam, $nameNode)))
    of nnkForStmt:
      for i in 0 ..< node.len - 2:
        if node[i].kind in {nnkIdent, nnkSym}:
          declared.add((node[i], genSym(nskForVar, $node[i])))
    else:
      discard
    for child in node:
      collectDeclared(child)
  collectDeclared(procNode[3])
  collectDeclared(procNode[6])
  proc freshen(node: NimNode): NimNode =
    if node.isNil:
      return node
    if node.kind in {nnkIdent, nnkSym}:
      for pair in declared:
        if node.kind == nnkSym and pair.old.kind == nnkSym and
            node.repr == pair.old.repr:
          return copyTreePreservingSymbols(pair.fresh)
      return copyTreePreservingSymbols(node)
    if node.len == 0:
      return copyTreePreservingSymbols(node)
    result = newNimNode(node.kind)
    result.copyLineInfo(node)
    for child in node:
      result.add(freshen(child))
  procNode[3] = freshen(procNode[3])
  procNode[6] = freshen(procNode[6])
  let formal = procNode[3]
  if formal.len - 1 != sig.len - 1:
    return nil
  type SurfaceParam = object
    sym: NimNode
    doms: seq[ReprType]
    cod: ReprType
    calls: int
  var params: seq[SurfaceParam] = @[]
  for i, rt in sig[0 ..< sig.len - 1]:
    if not reprIsScalarBoolCallback(rt):
      continue
    let leaves = reprScalarCallbackLeaves(rt)
    let defs = formal[i + 1]
    if defs.kind != nnkIdentDefs or defs.len != 3:
      return nil
    var sym = defs[0]
    if sym.kind == nnkPragmaExpr:
      sym = sym[0]
    if sym.kind notin {nnkIdent, nnkSym}:
      return nil
    let surfaceType = nimSurfaceType(rt)
    if surfaceType.isNil:
      return nil
    defs[1] = surfaceType
    params.add(SurfaceParam(sym: sym, doms: leaves.doms,
      cod: leaves.cod, calls: 0))
  if params.len == 0:
    return nil
  proc isSym(node, sym: NimNode): bool =
    # Symbol identity, not name equality, as in
    # `inlineCallbackAdapterCalls`: distinct genSyms share a base
    # name across definitions.
    if node.isNil or node.kind notin {nnkIdent, nnkSym}:
      return false
    if node.kind == nnkSym and sym.kind == nnkSym:
      node.repr == sym.repr
    else:
      eqIdent(node, sym)
  proc paramIndex(node: NimNode): int =
    for i, param in params:
      if isSym(node, param.sym):
        return i
    -1
  var escaped = false
  proc convertArg(value: NimNode, leaf: ReprType): NimNode =
    # Repr to surface: a canonical Bool int to bool; every other
    # admitted leaf crosses identically.
    if leaf.kind == repInt and leaf.identityName == "Bool":
      newTree(nnkInfix, ident"!=", value, newLit(0))
    else:
      value
  proc convertResult(call: NimNode, leaf: ReprType): NimNode =
    # Surface to repr: a Bool result to its canonical int; a Nat
    # result validates, as the invocation adapter did -- the
    # host callback is untrusted in that leaf.
    if leaf.kind == repInt and leaf.identityName == "Bool":
      newTree(nnkIfExpr,
        newTree(nnkElifBranch, call, newStmtList(newLit(1))),
        newTree(nnkElse, newStmtList(newLit(0))))
    elif leaf.kind == repInt and leaf.identityName == "Nat":
      let resultSym = genSym(nskLet, "cgSurfaceCallbackResult")
      newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
        newLetStmt(resultSym, call),
        newCall(bindSym"validateRuntimeNatPayload",
          copyTreePreservingSymbols(resultSym)),
        copyTreePreservingSymbols(resultSym)))
    else:
      call
  proc rewrite(node: NimNode): NimNode =
    if escaped or node.isNil:
      return node
    if node.kind in {nnkCall, nnkCommand} and node.len > 0:
      let index = paramIndex(node[0])
      if index >= 0:
        inc params[index].calls
        if params[index].calls > 8 or
            node.len - 1 != params[index].doms.len:
          escaped = true
          return node
        var call = newCall(copyTreePreservingSymbols(node[0]))
        for j, dom in params[index].doms:
          let arg = node[j + 1]
          if arg.kind in {nnkExprEqExpr, nnkExprColonExpr}:
            escaped = true
            return node
          call.add(convertArg(rewrite(arg), dom))
        return convertResult(call, params[index].cod)
    if paramIndex(node) >= 0:
      escaped = true
      return node
    if node.len == 0:
      return copyTreePreservingSymbols(node)
    result = newNimNode(node.kind)
    result.copyLineInfo(node)
    for child in node:
      result.add(rewrite(child))
  procNode[6] = rewrite(procNode[6])
  if escaped:
    return nil
  procNode

proc compileBlockProcs*(defs: seq[ElabDef], globals: Globals,
                        baseDir, src, locFile: string,
                        userLines: Table[string, int],
                        runtimeTypes: seq[HostRuntimeType] = @[],
                        postulateReprs: seq[PostulateReprBinding] = @[],
                        allDefs: seq[ElabDef] = @[],
                        rawValueAdapters: seq[RawValueAdapterSpec] = @[],
                        crossBlockImports:
                          Table[string, CrossBlockExport] =
                          initTable[string, CrossBlockExport](),
                        withheldReprNames: HashSet[string] =
                          initHashSet[string](),
                        genericProbeSuccess: HashSet[string] =
                          initHashSet[string]()):
    tuple[procs: seq[NimNode], compiled: Table[string, string],
          compiledRepr: Table[string, string],
          compiledReprBodySymbol: Table[string, NimNode],
          compiledReprSurfaceSymbol: Table[string, NimNode],
          compiledReprGenericArgs: Table[string, seq[string]],
          reprTypes: Table[string, seq[ReprType]],
          q0Types: Table[string, seq[Q0SlotPlan]],
          report: Table[string, CodegenReportEntry],
          exportInfo: Table[string, CrossBlockExportInfo],
          specializedGenericFallback: HashSet[string]] =
  ## Compile every eligible block-local definition, in dependency order.
  ## Returns the emitted procs, the def-name -> Phase-1 proc-name table for
  ## wrapper rerouting, the def-name -> repr-tier proc-name table, the
  ## def-name -> repr-tier representations (params then result) for the
  ## wrapper identity-boundary check (issue #330 v3, extended by #401),
  ## the per-definition codegen report (emitted tier + why the next
  ## tier was unavailable, issue #386), and the cross-block export info
  ## (issue #408).
  ## Emission order: eliminator forward declarations, Phase-1 definition
  ## bodies, postulate forwarders, repr-tier bodies (callees first, same
  ## order), eliminator bodies.
  ## `runtimeTypes` is the block's codec mapping (issue #330 representation
  ## spec); the emitter consults it to compile bodies against host
  ## representations. Definitions outside any representation keep the
  ## Phase 1 Value backend.
  ## `postulateReprs` (issue #401) are the block's host-bound postulates;
  ## each representable one gets a forwarder calling the host procedure
  ## directly (issue #522: block-disambiguated name when an earlier block
  ## already emitted one for the same postulate), so in-body calls from
  ## repr-tier definitions never touch the interpreter.
  ## `rawValueAdapters` (issue #409) are the statically-known
  ## instantiations of `bindPostulateValue`-bound postulates; each gets a
  ## typed adapter proc called directly by matching Value-tier call sites.
  ## `allDefs` (issue #408) is the full elaborated closure including
  ## imports; `crossBlockImports` is the compile-time registry of procs
  ## emitted by earlier eponymBlock invocations in the same compilation,
  ## keyed by `loc.source & "\x00" & name`. An import-origin definition
  ## with a registry hit is reused via direct calls — no local emission —
  ## and published in `exportInfo` for the macro to register.
  ## `withheldReprNames` (issue #522) are `eponymCompiledRepr_<name>` proc
  ## names an earlier eponymBlock in this compilation emitted but withheld
  ## from the registry (their transitive closure references a postulate
  ## bound in that block, so the compiled code cannot be shared). An
  ## import-origin definition compiled locally here that would reuse one
  ## of those names gets a disambiguated name instead of a Nim
  ## redefinition error.
  var ctx = buildCodegenCtx(globals, baseDir, src, runtimeTypes, allDefs)
  # Issue #408: resolve cross-block reuse before any emission. A registry
  # hit pre-assigns the emitted proc names on the callee's ref, so callers
  # compiled below emit direct calls; the definition itself is marked
  # emitted so the dependency order and both emission loops skip it
  # (re-emitting the deterministically-named procs would be a redefinition
  # error). An emitted proc is self-contained — it bakes its own block's
  # (baseDir, src) literals and refIds — so cross-block calls are sound.
  # The value tier reuses unconditionally (uniform
  # `eponymCompiled_<name>` convention; postulate refs resolve through the
  # *caller's* bindings, exactly like the slow path). The repr tier reuses
  # only on signature agreement with this block's representation mapping.
  var reused = initTable[string, string]()  # def name -> registry key
  var reusedReprNote = initTable[string, string]()  # def name -> repr skip note
  var reusedSig = initTable[string, seq[ReprType]]()  # def name -> agreed sig
  if crossBlockImports.len > 0:
    var defsByName = initTable[string, ElabDef]()
    for d in (if allDefs.len > 0: allDefs else: defs):
      defsByName[d.name] = d
    for refId, r in ctx.refs.pairs:
      if r.kind != cgkDefn or r.name notin defsByName: continue
      let d = defsByName[r.name]
      if d.loc.source.len == 0 or d.loc.source.startsWith("<eponymBlock>"):
        continue  # block-local: always compiled fresh
      let key = d.loc.source & "\x00" & d.name
      if key notin crossBlockImports: continue
      let e = crossBlockImports[key]
      if e.valueProc == "" and e.reprProc == "": continue
      let valueReused = e.valueProc != ""
      if valueReused:
        var rr = ctx.refs[refId]
        rr.compiledProc = e.valueProc
        ctx.refs[refId] = rr
      var reprReused = false
      if e.reprProc != "":
        var sig: seq[ReprType] = @[]
        var sigOk = true
        try: sig = ctx.compiledReprInfo(d).sig
        except CgUnsupported as ex:
          sigOk = false
          reusedReprNote[r.name] = "repr tier not reused: callee type not " &
            "representable in this block (" & ex.msg & ")"
        if sigOk:
          if sameReprSignature(sig, e.reprTypes):
            let info = ctx.compiledReprInfo(d)
            ctx.reprProcs[refId] = (name: e.reprProc, arity: sig.len - 1,
                                    sig: sig, genericParams: newEmptyNode(),
                                    staticPositions: info.staticPositions,
                                    bodyOnlyGeneric: e.reprBodyOnlyGeneric)
            reusedSig[r.name] = sig
            reprReused = true
            if not e.reprBodySymbol.isNil:
              # Issue #805: thread the private body entry through reuse
              # so this block's checked bodies discharge the redundant
              # Bool re-check exactly as the compiling block's did.
              ctx.reprBodySymbols[refId] = e.reprBodySymbol
          else:
            let mismatch = if reprSigSummary(sig) == e.sigSummary:
              "checked type identity mismatch"
            else:
              "signature mismatch (this block " & reprSigSummary(sig) &
                " vs exported " & e.sigSummary & ")"
            reusedReprNote[r.name] = "repr tier not reused: " & mismatch
      # Only a hit that reuses at least one tier suppresses local emission.
      # A hit reusing nothing (e.g. a repr-only entry this block disagrees
      # with) falls through to normal local compilation.
      if valueReused or reprReused:
        reused[r.name] = key
  var bakedIds = initTable[int, string]()
  # Issue #409: emit one typed adapter per statically-known instantiation
  # of a `bindPostulateValue`-bound postulate. The adapter takes the
  # block's runtime bindings plus one `Value` parameter per non-type Pi
  # binder (spine order), and calls the user's
  # `(args: seq[Value], globals: Globals): Value` proc directly with the
  # baked type witnesses followed by the value arguments — no
  # `postulateValue` table lookup, no per-argument application fold. The
  # Value tier needs no codecs: values are already `Value`s. Globals come
  # from the cached `getGlobalsDir`, the same source the wrapper's
  # `bindHostValueNary` call uses.
  #
  # Slice 3 (below): a second adapter per instantiation gets the repr-tier
  # signature (`int -> int` for `debugEcho[Int]`). It encodes each
  # argument with the `intToValue`-family codecs, calls the Value-tier
  # adapter (type witnesses already baked there), and decodes the result —
  # codecs only on the value boundary. Only the int fragment is covered;
  # other representations keep the Value-tier adapter (repr-tier callers
  # fall back to Phase 1 exactly as before).
  var adapterBodies: seq[NimNode] = @[]
  for spec in rawValueAdapters:
    if spec.postulateName notin globals: continue
    let entry = globals[spec.postulateName]
    if entry.tm.isNil or entry.tm.kind != tR: continue
    let refId = entry.tm.refId
    var isTypeBinder: seq[bool] = @[]
    var sig = entry.ty
    while not sig.isNil and sig.kind == tPi:
      isTypeBinder.add(not sig.dom.isNil and sig.dom.kind == tType)
      sig = sig.scope.bdy
    var typeBinderCount = 0
    for isTy in isTypeBinder:
      if isTy: inc typeBinderCount
    if typeBinderCount != spec.typeArgNames.len: continue
    let bndSym = genSym(nskParam, "cgAdapterBindings")
    var witnessCodes: seq[NimNode] = @[]
    var witnessesOk = true
    for tname in spec.typeArgNames:
      if tname notin globals or globals[tname].tm.isNil:
        witnessesOk = false
        break
      try:
        witnessCodes.add(cg(ctx, globals[tname].tm, @[], bndSym))
      except CgUnsupported:
        witnessesOk = false
        break
    if not witnessesOk: continue
    var formal = newNimNode(nnkFormalParams)
    formal.add(bindSym"Value")
    formal.add(newIdentDefs(bndSym, bindSym"RuntimeBindings", newEmptyNode()))
    var boundaryDomains: seq[Term] = @[]
    var boundaryBinders: seq[bool] = @[]
    try:
      discard substTypeBinders409(entry.ty, spec.typeArgNames, globals,
        boundaryDomains, boundaryBinders)
    except CgUnsupported:
      boundaryDomains = @[]
    var valueParams: seq[NimNode] = @[]
    var paramIdx = 0
    for isTy in isTypeBinder:
      if not isTy:
        let psym = ident("cgAdapterArg" & $paramIdx)
        inc paramIdx
        formal.add(newIdentDefs(psym, bindSym"Value", newEmptyNode()))
        valueParams.add(psym)
    var argBracket = newNimNode(nnkBracket)
    for w in witnessCodes: argBracket.add(w)
    for vp in valueParams: argBracket.add(vp)
    let argsSeq = newTree(nnkPrefix, ident"@", argBracket)
    let globalsCall = newCall(bindSym"getGlobalsDir",
      newLit(baseDir), newLit(src))
    var adapterBody = newStmtList()
    var boundaryIndex = 0
    for i, domain in boundaryDomains:
      if i >= valueParams.len: break
      var shape = ""
      var functionExpected = false
      var hostType = ""
      if domain.kind == tPi:
        shape = "Pi"
        functionExpected = true
      elif domain.kind == tR:
        for gname, gentry in globals:
          if not gentry.tm.isNil and gentry.tm.kind == tR and
              gentry.tm.refId == domain.refId:
            shape = gname
            break
        if shape notin ["Int", "Nat", "Bool"]:
          for mapping in runtimeTypes:
            if mapping.eponymName == shape:
              hostType = mapping.nimType.repr
              break
      if shape.len > 0:
        adapterBody.add(newCall(bindSym"validatePostulateValueShape",
          valueParams[boundaryIndex], newLit(spec.postulateName),
          newLit(boundaryIndex), newLit(shape), newLit(functionExpected),
          newLit(hostType)))
      inc boundaryIndex
    adapterBody.add(newCall(copyNimTree(spec.implementation), argsSeq,
      globalsCall))
    var procNode = newNimNode(nnkProcDef)
    procNode.add(newTree(nnkPostfix, ident"*", ident(spec.procName)))
    procNode.add(newEmptyNode())
    procNode.add(newEmptyNode())
    procNode.add(formal)
    procNode.add(newEmptyNode())
    procNode.add(newEmptyNode())
    procNode.add(adapterBody)
    adapterBodies.add(procNode)
    var adapters = ctx.postulateAdapters.getOrDefault(refId, @[])
    adapters.add(PostulateAdapter(key: spec.key,
      typeKey: spec.typeArgNames.join(";"), procName: spec.procName,
      isTypeBinder: isTypeBinder))
    ctx.postulateAdapters[refId] = adapters
    echo "[eponym codegen] issue #409: typed adapter " & spec.procName &
      " for " & spec.postulateName & "[" & spec.typeArgNames.join(", ") & "]"
  # Issue #409 slice 3: one repr-tier adapter per statically-known
  # instantiation whose value binders and result all denote the int
  # representation. The adapter's signature is the representation
  # signature (`int -> int` for `debugEcho[Int]`): it encodes each
  # argument with the `intToValue`-family codecs, calls the Value-tier
  # typed adapter emitted above (type witnesses already baked there),
  # and decodes the result — codecs only on the value boundary, and no
  # `RuntimeValue` anywhere in the adapter's signature. Instantiations
  # outside the int fragment get no repr adapter: repr-tier callers fall
  # back to Phase 1 exactly as before (no behavior change).
  var reprAdapterBodies: seq[NimNode] = @[]
  for spec in rawValueAdapters:
    if spec.postulateName notin globals: continue
    let entry = globals[spec.postulateName]
    if entry.tm.isNil or entry.tm.kind != tR: continue
    let refId = entry.tm.refId
    var valueDomains: seq[Term] = @[]
    var isTypeBinder: seq[bool] = @[]
    var resultTy: Term
    try:
      resultTy = substTypeBinders409(entry.ty, spec.typeArgNames, globals,
        valueDomains, isTypeBinder)
      for d in valueDomains:
        if ctx.reprTypeOf(d).kind != repInt:
          raise newException(CgUnsupported, "non-int value binder")
      if ctx.reprTypeOf(resultTy).kind != repInt:
        raise newException(CgUnsupported, "non-int result type")
    except CgUnsupported as e:
      echo "[eponym codegen] issue #409: no repr adapter for " &
        spec.postulateName & "[" & spec.typeArgNames.join(", ") & "]: " & e.msg
      continue
    var formal = newNimNode(nnkFormalParams)
    formal.add(nimReprType(ReprType(kind: repInt)))
    var argSyms: seq[NimNode] = @[]
    for i in 0 ..< valueDomains.len:
      let vsym = ident("cgReprAdapterArg" & $i)
      formal.add(newIdentDefs(vsym, nimReprType(ReprType(kind: repInt)),
        newEmptyNode()))
      argSyms.add(vsym)
    var inner = newCall(ident(spec.procName),
      newCall(bindSym"initRuntimeBindings"))
    for vsym in argSyms:
      inner.add(newCall(bindSym"intToValue", vsym))
    var reprBody = newStmtList()
    reprBody.add(newCall(bindSym"valueToInt", inner))
    var reprProcNode = newNimNode(nnkProcDef)
    reprProcNode.add(newTree(nnkPostfix, ident"*", ident(spec.reprProcName)))
    reprProcNode.add(newEmptyNode())
    reprProcNode.add(newEmptyNode())
    reprProcNode.add(formal)
    reprProcNode.add(newEmptyNode())
    reprProcNode.add(newEmptyNode())
    reprProcNode.add(reprBody)
    reprAdapterBodies.add(reprProcNode)
    var reprAdapters = ctx.postulateReprAdapters.getOrDefault(refId, @[])
    reprAdapters.add(ReprPostulateAdapter(key: spec.key,
      typeKey: spec.typeArgNames.join(";"), procName: spec.reprProcName,
      isTypeBinder: isTypeBinder))
    ctx.postulateReprAdapters[refId] = reprAdapters
    echo "[eponym codegen] issue #409: repr adapter " & spec.reprProcName &
      " for " & spec.postulateName & "[" & spec.typeArgNames.join(", ") & "]"
  for refId, cgRef in ctx.refs.pairs:
    bakedIds[refId] = cgRef.name
    if cgRef.kind == cgkElim:
      for ctorId in cgRef.cases.keys:
        let ctorName = ctx.refs.getOrDefault(ctorId).name
        bakedIds[ctorId] = ctorName
  validateBakedRefIds(globals, bakedIds)
  result = (procs: @[], compiled: initTable[string, string](),
            compiledRepr: initTable[string, string](),
            compiledReprBodySymbol: initTable[string, NimNode](),
            compiledReprSurfaceSymbol: initTable[string, NimNode](),
            compiledReprGenericArgs: initTable[string, seq[string]](),
            reprTypes: initTable[string, seq[ReprType]](),
            q0Types: initTable[string, seq[Q0SlotPlan]](),
            report: initTable[string, CodegenReportEntry](),
            exportInfo: initTable[string, CrossBlockExportInfo](),
            specializedGenericFallback: initHashSet[string]())
  detectBadElims(ctx)
  var defRefIds = initTable[string, int]()
  for d in defs:
    if d.name in globals and globals[d.name].tm != nil and
        globals[d.name].tm.kind == tR:
      defRefIds[d.name] = globals[d.name].tm.refId
  # Erase first: erasure failures are not compilable.
  var erasedTerms = initTable[string, Term]()
  var phase1Failures = initTable[string, string]()
  var phase1FailurePaths = initTable[string, string]()
  var phase1FailureSelfExplaining = initTable[string, bool]()
  for d in defs:
    if d.tmTm.isNil:
      phase1FailurePaths[d.name] = "body"
      phase1Failures[d.name] = runtimePathDiagnostic(
        "definition has no checked body", "body")
      continue
    try:
      erasedTerms[d.name] = ctx.eraseQ0ForCodegen(d.tmTm)
    except ValueError as e:
      phase1FailurePaths[d.name] = "body"
      phase1Failures[d.name] = runtimePathDiagnostic(
        "quantity erasure failed: " & e.msg, "body")
  # Dependency graph over block-local defs (self-edges excluded).
  # Descriptor defined-function callees (#867/#581) are dependencies
  # of every definition mentioning their family: boundary validation
  # evaluates the descriptor through the callee's representation
  # proc, which must exist before the mentioning definition
  # compiles, even when neither its signature nor body names the
  # callee (`passFlag (b) (v : GFlag b)` validates against a
  # descriptor whose index is `gIsZero Nat n`).
  var familyDescriptorCallees = initTable[int, seq[int]]()
  proc collectDescriptorCalleeIds(expr: RuntimeNatIndexExpr,
      acc: var seq[int]) =
    case expr.kind
    of rnieCall:
      if expr.calleeRefId notin acc: acc.add(expr.calleeRefId)
      for arg in expr.callArgs:
        if not arg.isNil: collectDescriptorCalleeIds(arg[], acc)
    of rnieSuc, rnieNot:
      if not expr.operand.isNil:
        collectDescriptorCalleeIds(expr.operand[], acc)
    of rnieAdd, rnieMul, rnieMin:
      if not expr.left.isNil: collectDescriptorCalleeIds(expr.left[], acc)
      if not expr.right.isNil:
        collectDescriptorCalleeIds(expr.right[], acc)
    of rnieIf:
      if not expr.condition.isNil:
        collectDescriptorCalleeIds(expr.condition[], acc)
      if not expr.thenIndex.isNil:
        collectDescriptorCalleeIds(expr.thenIndex[], acc)
      if not expr.elseIndex.isNil:
        collectDescriptorCalleeIds(expr.elseIndex[], acc)
    of rnieElim:
      if not expr.elimZero.isNil:
        collectDescriptorCalleeIds(expr.elimZero[], acc)
      if not expr.elimStep.isNil:
        collectDescriptorCalleeIds(expr.elimStep[], acc)
      if not expr.elimScrut.isNil:
        collectDescriptorCalleeIds(expr.elimScrut[], acc)
      if not expr.elimLength.isNil:
        collectDescriptorCalleeIds(expr.elimLength[], acc)
    of rnieConstructor:
      for arg in expr.ctorArgs:
        if not arg.isNil: collectDescriptorCalleeIds(arg[], acc)
      if not expr.ctorLength.isNil:
        collectDescriptorCalleeIds(expr.ctorLength[], acc)
    of rnieArgument, rniePayloadArgument, rnieLiteral,
        rniePlaceholder:
      discard
  for familyRefId, mapping in ctx.reps.pairs:
    if not mapping.isRuntimeIndexedFamily: continue
    var callees: seq[int] = @[]
    for expr in mapping.runtimeIndexedFamilyResultIndices:
      collectDescriptorCalleeIds(expr, callees)
    for indices in mapping.runtimeIndexedFamilyRecursiveArgumentIndices:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for indices in mapping.runtimeIndexedFamilyVectorPayloadIndices:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for dims in mapping.runtimeIndexedFamilyMatrixPayloadIndices:
      for indices in dims:
        for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for indices in mapping.runtimeIndexedFamilyExternalPayloadIndices:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for indices in mapping.runtimeIndexedFamilyHoPayloadIndices:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for indices in mapping.runtimeIndexedFamilyContainerPayloadIndices:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for indices in
        mapping.runtimeIndexedFamilyContainerPayloadVecLengths:
      for expr in indices: collectDescriptorCalleeIds(expr, callees)
    for payloads in
        mapping.runtimeIndexedFamilyContainerPayloadChainVecLengths:
      for vecLengths in payloads:
        for expr in vecLengths:
          collectDescriptorCalleeIds(expr, callees)
    if callees.len > 0:
      familyDescriptorCallees[familyRefId] = callees
  var deps = initTable[string, Table[int, bool]]()
  for d in defs:
    if d.name notin erasedTerms: continue
    let selfId = defRefIds.getOrDefault(d.name, -1)
    var acc = initTable[int, bool]()
    var ids = initTable[int, bool]()
    collectRefIds(erasedTerms[d.name], ids)
    # Issue #805: signature references are dependencies too — boundary
    # validation compiles index expressions from the type, so a helper
    # mentioned only there must be registered before its user compiles.
    if not d.tyTm.isNil:
      for id in collectReferencedRefIds(d.tyTm):
        ids[id] = true
    var descriptorIds: seq[int] = @[]
    for id in ids.keys:
      if id in familyDescriptorCallees:
        for calleeId in familyDescriptorCallees[id]:
          descriptorIds.add(calleeId)
    for id in descriptorIds:
      ids[id] = true
    for id in ids.keys:
      if id == selfId: continue
      for _, depId in defRefIds.pairs:
        if depId == id:
          acc[id] = true
          break
    deps[d.name] = acc
  # Body entries are demand-driven (#805 Gate 4): emitting one
  # recompiles the definition body, and doing so for every
  # obligation-carrying definition pushed obligation-heavy blocks
  # (mutual dependent motives) past the Nim VM iteration limit.
  # A body entry is emitted only where a caller can select it:
  # referenced from another (or its own) checked body or signature
  # in this block, wrapper-selectable, or import-origin (checked
  # bodies in later blocks may call it). Other definitions keep
  # only the checked entry; internal callers that appear in later
  # blocks fall back to it, which is correct, just re-validating.
  var internallyCalled = initTable[int, bool]()
  for d in defs:
    if d.name in erasedTerms:
      collectRefIds(erasedTerms[d.name], internallyCalled)
    if not d.tyTm.isNil:
      for id in collectReferencedRefIds(d.tyTm):
        internallyCalled[id] = true
  # Kahn's algorithm, callees first; leftovers are cycles -> interpreter.
  var order: seq[string] = @[]
  var emitted = initTable[string, bool]()
  # Issue #408: reused definitions need no local emission. Marking them
  # emitted up front keeps dependents schedulable and keeps both emission
  # loops (which iterate `order`) from re-emitting their procs.
  for name in reused.keys: emitted[name] = true
  var progress = true
  while progress:
    progress = false
    for d in defs:
      if d.name notin erasedTerms or emitted.getOrDefault(d.name, false):
        continue
      var ready = true
      for refId in deps[d.name].keys:
        var owner = ""
        for name, id in defRefIds.pairs:
          if id == refId: owner = name
        if owner.len > 0 and owner in erasedTerms and
            not emitted.getOrDefault(owner, false):
          ready = false
          break
      if ready:
        order.add(d.name)
        emitted[d.name] = true
        progress = true
  # Compile in dependency order. A callee that fails keeps compiledProc ""
  # so callers use the slow path for it — no cascade needed.
  var defBodies: seq[NimNode] = @[]
  for d in defs:
    if d.name notin erasedTerms and d.name notin phase1Failures:
      phase1FailurePaths[d.name] = "body"
      phase1Failures[d.name] = runtimePathDiagnostic(
        "definition could not be erased for Phase 1", "body")
  for d in defs:
    if d.name in erasedTerms and not emitted.getOrDefault(d.name, false):
      phase1FailurePaths[d.name] = "body"
      phase1Failures[d.name] = runtimePathDiagnostic(
        "recursive dependency cycle prevents Phase 1 compilation",
        "body")
  for name in order:
    var d: ElabDef
    for cand in defs:
      if cand.name == name: d = cand
    let refId = defRefIds.getOrDefault(name, -1)
    if refId in ctx.refs:
      var r = ctx.refs[refId]
      r.compiledProc = cgName(name)  # pre-assign: self-recursion
      ctx.refs[refId] = r
    var failureReason = ""
    var failurePath = ""
    var failureSelfExplaining = false
    let procNode = compileDefProcWithReason(d, ctx, locFile,
      userLines.getOrDefault(name, 1), failureReason, failurePath,
      failureSelfExplaining)
    if procNode.isNil:
      phase1Failures[name] = failureReason
      phase1FailurePaths[name] = failurePath
      phase1FailureSelfExplaining[name] = failureSelfExplaining
      if refId in ctx.refs:
        var r = ctx.refs[refId]
        r.compiledProc = ""
        ctx.refs[refId] = r
    else:
      defBodies.add(procNode)
      result.compiled[name] = cgName(name)
  # Repr tier (issue #330): second pass over the same dependency order, so
  # callees' repr procs exist before callers reference them. A callee that
  # fails the fragment keeps no repr entry, so callers referencing it fall
  # back to the Phase 1 backend — no cascade needed. Pre-assignment is per
  # definition (not all-at-once) so a later failure can never strand an
  # already-emitted caller referencing a missing proc.
  #
  # Issue #401: postulate forwarders come first. A bound postulate whose
  # type is fully within the representation fragment gets a forwarder
  # calling the host procedure directly (issue #522: the name is
  # block-disambiguated when an earlier block already emitted one for the
  # same postulate); in-body calls from repr-tier definitions then avoid
  # the interpreter entirely. Postulates without a representable type (or
  # without a binding) keep the Phase 1 backend.
  var reprBodies: seq[NimNode] = @[]
  var reprFailures = initTable[string, string]()
  var reprFailurePaths = initTable[string, string]()
  var reprFailureSelfExplaining = initTable[string, bool]()
  for binding in postulateReprs:
    if binding.postulateName notin globals: continue
    let entry = globals[binding.postulateName]
    if entry.tm.isNil or entry.tm.kind != tR: continue
    let refId = entry.tm.refId
    if refId notin ctx.refs or ctx.refs[refId].kind != cgkPostulate: continue
    var failureReason = ""
    var failurePath = ""
    var failureSelfExplaining = false
    let procNode = compilePostulateProcRepr(binding.postulateName, entry.ty,
      binding, ctx, globals, locFile, userLines.getOrDefault(binding.postulateName, 1),
      failureReason, failurePath, failureSelfExplaining)
    if procNode.isNil:
      result.report[binding.postulateName] = CodegenReportEntry(
        tier: cgtValue,
        reason: "Phase 2 unavailable: " & failureReason,
        reasonPath: failurePath,
        reasonSelfExplaining: failureSelfExplaining, slowPaths: @[])
    else:
      # Issue #522: the forwarder name is block-disambiguated by the macro
      # when an earlier block already emitted one for this postulate.
      let fwdName = binding.forwarderName
      # The forwarder just succeeded, so the signature is representable.
      let fullSig = ctx.reprSigOfType(entry.ty)
      let indexPositions = postulateIndexPositions(globals, entry.ty,
        binding.argCount)
      var sig: seq[ReprType] = @[]
      for i, rt in fullSig[0 ..< fullSig.len - 1]:
        if i >= indexPositions.len or not indexPositions[i]: sig.add(rt)
      sig.add(fullSig[^1])
      ctx.reprProcs[refId] = (name: fwdName, arity: sig.len - 1, sig: sig,
                              genericParams: newEmptyNode(),
                              staticPositions: newSeq[bool](piQuantities(entry.ty).len),
                              bodyOnlyGeneric: false)
      ctx.reprPostulateQtys[refId] = piQuantities(entry.ty)
      ctx.reprPostulateIndexPositions[refId] = indexPositions
      reprBodies.add(procNode)
      result.report[binding.postulateName] = CodegenReportEntry(
        tier: cgtRepr,
        reason: "Phase 2 representation-tier host forwarder emitted (" &
          reprSigSummary(sig) & ")",
        slowPaths: @[])
  # Issue #522: seed the taken-name set with repr proc names earlier
  # blocks emitted but withheld from the cross-block registry, so local
  # emission below disambiguates instead of colliding on them.
  var takenReprNames = withheldReprNames
  var bodyEntryNames = initHashSet[string]()
    # Body-entry names emitted below (#805): a later definition
    # literally named `<foo>_body` must disambiguate its checked
    # entry instead of colliding with `<foo>`'s body entry.
  for name in order:
    var d: ElabDef
    for cand in defs:
      if cand.name == name: d = cand
    let refId = defRefIds.getOrDefault(name, -1)
    if refId < 0:
      continue
    var genericReason = ""
    var genericPath = ""
    var genericSelfExplaining = false
    if ctx.isInlineGenericDef(d) and name notin genericProbeSuccess and
        not ctx.canCompileGenericDefRepr(d, genericReason, genericPath,
          genericSelfExplaining):
      reprFailures[name] = if genericReason.len > 0: genericReason
        else: "generic definition keeps its established " &
          "call-site/wrapper path"
      reprFailurePaths[name] = genericPath
      reprFailureSelfExplaining[name] = genericSelfExplaining
      continue
    var sig: seq[ReprType]
    var staticPositions: seq[bool]
    var genericTypePositions: seq[bool]
    var genericTypeNames: seq[string]
    var q0SlotTypes: seq[Q0SlotPlan]
    try:
      let info = ctx.compiledReprInfo(d)
      sig = info.sig
      staticPositions = info.staticPositions
      genericTypePositions = info.genericTypePositions
      genericTypeNames = info.genericTypeNames
      q0SlotTypes = info.q0Types
    except CgUnsupported as e:
      reprFailures[name] = e.msg
      reprFailurePaths[name] = e.path
      reprFailureSelfExplaining[name] = e.selfExplaining
      continue
    # Issue #522: an import-origin definition compiled locally here (no
    # registry reuse — reused defs are marked emitted and never reach this
    # loop) must not collide with a same-named repr proc an earlier block
    # emitted but withheld from export. `takenRepr` also guards against
    # colliding with a name this block already emitted above.
    var reprName = cgReprName(name)
    if reprName in bodyEntryNames or
        (d.loc.source.len > 0 and
         not d.loc.source.startsWith("<eponymBlock>") and
         reprName in takenReprNames):
      var n = 2
      while reprName & "_" & $n in takenReprNames: inc n
      reprName = reprName & "_" & $n
    takenReprNames.incl(reprName)
    var genericParams = newNimNode(nnkGenericParams)
    for i in 0 ..< max(staticPositions.len, genericTypePositions.len):
      if i < genericTypePositions.len and genericTypePositions[i]:
        genericParams.add(newIdentDefs(ident(genericTypeNames[i]),
          newEmptyNode(), newEmptyNode()))
      elif i < staticPositions.len and staticPositions[i]:
        genericParams.add(newIdentDefs(ident("eponymN" & $i),
          newTree(nnkBracketExpr, ident"static", ident"int"), newEmptyNode()))
    ctx.reprProcs[refId] = (name: reprName, arity: sig.len - 1,
                             sig: sig,
                             genericParams: if genericParams.len > 0:
                               genericParams else: newEmptyNode(),
                             staticPositions: staticPositions,
                             bodyOnlyGeneric: false)
    # Checked-entry/body split (#805, Gate 4): when the signature
    # carries a validation obligation, also emit a private body
    # entry discharging every boundary check. Checked-body call
    # sites select it -- values inside checked code are canonical
    # (boundary entries, postulate forwarders, and callback
    # invocation adapters validate on entry; constructors produce
    # canonical values), so the callee's re-scan is redundant. This
    # is the one-authority rule of #879 applied to internal calls:
    # a record projection call re-validating the whole record
    # measured 2x the identical Sigma scan, whose `fst` inlines.
    # The checked entry is unchanged for direct callers, and the
    # typed wrapper selects the body entry only when its Bool
    # conversion discharged every obligation
    # (`reprSigWrapperCanSelectBodyEntry`). A body emission failure
    # is not fatal: callers fall back to the checked entry.
    #
    # The body entry is a private module-level proc under a genSym
    # symbol: unnameable by ordinary Nim code in this or any
    # importing module (#917), while generated code references the
    # symbol directly. The symbol is registered before either entry
    # compiles, so self-calls and later checked bodies select it,
    # and it threads through the cross-block export registry.
    var bodyNode: NimNode = nil
    var bodySymbol: NimNode = nil
    let importOrigin = d.loc.source.len > 0 and
      not d.loc.source.startsWith("<eponymBlock>")
    # An imported inline generic's body entry would be dead code:
    # checked call sites beta-reduce (specialize) the helper instead
    # of calling either entry, and no typed wrapper is generated for
    # an imported definition, in this block or a reusing one. The
    # standalone checked entry below is the admission (#581);
    # compiling the dead entry too is what pushed large blocks
    # (logistic_lbfgs) past the macro VM iteration limit.
    if reprSigHasValidationObligation(sig) and
        not (importOrigin and refId in ctx.inlineGenericDefs) and
        (internallyCalled.getOrDefault(refId, false) or importOrigin or
         reprSigWrapperCanSelectBodyEntry(sig)):
      var bodyName = reprName & "_body"
      if bodyName in takenReprNames:
        var n = 2
        while bodyName & "_" & $n in takenReprNames: inc n
        bodyName = bodyName & "_" & $n
      takenReprNames.incl(bodyName)
      bodyEntryNames.incl(bodyName)
      bodySymbol = genSym(nskProc, bodyName)
      ctx.reprBodySymbols[refId] = bodySymbol
      var bodyFailure = ""
      var bodyFailurePath = ""
      var bodyFailureSelfExplaining = false
      bodyNode = compileDefProcRepr(d, ctx, locFile,
        userLines.getOrDefault(name, 1), bodyFailure, bodyName,
        dischargeCheckedBody = true, reprSymbol = bodySymbol,
        failurePath = bodyFailurePath,
        failureSelfExplaining = bodyFailureSelfExplaining)
      if bodyNode.isNil:
        bodySymbol = nil
        ctx.reprBodySymbols.del(refId)
    # Surface-callback entry (#581 Gate 4): when a scalar
    # Bool-as-int callback argument is the typed wrapper's only
    # conversion-closure obligation, also emit a private entry
    # taking that callback at its surface spelling with the leaf
    # conversions inlined at invoke sites, so the wrapper passes
    # the host callback through unwrapped instead of allocating
    # a conversion closure environment per crossing. The entry
    # is a discharged body entry rewritten by
    # `surfaceCallbackEntryNode`; an escaping callback (or a
    # self-call passing it on) makes the rewrite fail and no
    # surface entry exists -- the wrapper keeps its closure.
    # Checked bodies never select it: they hold the callback at
    # the repr spelling and call the body/checked entries. An
    # imported inline generic gets none, for the same dead-entry
    # macro-budget reason as the body entry above.
    var surfaceNode: NimNode = nil
    var surfaceSymbol: NimNode = nil
    if reprSigWrapperCanSelectSurfaceEntry(sig) and
        not (importOrigin and refId in ctx.inlineGenericDefs):
      var surfaceName = reprName & "_surface"
      if surfaceName in takenReprNames:
        var n = 2
        while surfaceName & "_" & $n in takenReprNames: inc n
        surfaceName = surfaceName & "_" & $n
      takenReprNames.incl(surfaceName)
      bodyEntryNames.incl(surfaceName)
      surfaceSymbol = genSym(nskProc, surfaceName)
      var surfaceFailure = ""
      var surfaceFailurePath = ""
      var surfaceFailureSelfExplaining = false
      # Reuse the body entry's emission when it exists: the
      # surface entry is the same discharged body rewritten, and
      # recompiling it costs macro VM iterations big blocks
      # cannot spare. Only a definition with no body entry --
      # the common wrapper-only shape -- compiles the surface
      # body directly.
      let surfaceBody = if not bodyNode.isNil:
          let copied = copyTreePreservingSymbols(bodyNode)
          copied[0] = surfaceSymbol
          copied
        else:
          compileDefProcRepr(d, ctx, locFile,
            userLines.getOrDefault(name, 1), surfaceFailure,
            surfaceName, dischargeCheckedBody = true,
            reprSymbol = surfaceSymbol,
            failurePath = surfaceFailurePath,
            failureSelfExplaining = surfaceFailureSelfExplaining)
      if not surfaceBody.isNil:
        surfaceNode = surfaceCallbackEntryNode(surfaceBody, sig)
      if surfaceNode.isNil:
        surfaceSymbol = nil
    var failureReason = ""
    var failurePath = ""
    var failureSelfExplaining = false
    var genericArgsRef = new(seq[string])
    var bodyOnlyRef = new(bool)
    let procNode = compileDefProcRepr(d, ctx, locFile,
      userLines.getOrDefault(name, 1), failureReason, reprName,
      failurePath = failurePath,
      failureSelfExplaining = failureSelfExplaining,
      genericArgsOut = genericArgsRef, bodyOnlyGenericOut = bodyOnlyRef)
    if procNode.isNil:
      reprFailures[name] = failureReason
      reprFailurePaths[name] = failurePath
      reprFailureSelfExplaining[name] = failureSelfExplaining
      ctx.reprProcs.del(refId)
      ctx.reprBodySymbols.del(refId)
      if importOrigin and refId in ctx.inlineGenericDefs:
        # The classify probe admitted this imported generic helper,
        # but emission in this block's context failed. Checked call
        # sites still specialize it, so strict compilation keeps
        # that fallback instead of rejecting the block (#581); only
        # the standalone direct entry is absent.
        result.specializedGenericFallback.incl(name)
    else:
      if not bodyNode.isNil:
        # Forward declaration first: the body entry's self-calls and
        # the checked entry both reference the symbol before its
        # definition in emission order. Private, like the definition.
        var bodyFwd = copyTreePreservingSymbols(bodyNode)
        bodyFwd[6] = newEmptyNode()
        reprBodies.add(bodyFwd)
        reprBodies.add(bodyNode)
        result.compiledReprBodySymbol[name] = bodySymbol
      reprBodies.add(procNode)
      if not surfaceNode.isNil:
        # After the checked entry: the surface body may call it
        # (a self-call that does not pass the callback on), and
        # only the typed wrapper calls the surface entry, after
        # every repr body in emission order.
        reprBodies.add(surfaceNode)
        result.compiledReprSurfaceSymbol[name] = surfaceSymbol
      result.compiledRepr[name] = reprName
      result.reprTypes[name] = sig
      result.q0Types[name] = q0SlotTypes
      result.compiledReprGenericArgs[name] = genericArgsRef[]
      if bodyOnlyRef[]:
        var regEntry = ctx.reprProcs[refId]
        regEntry.bodyOnlyGeneric = true
        ctx.reprProcs[refId] = regEntry
  # Summarize the best emitted tier and why the next tier was unavailable.
  for d in defs:
    if d.name in reused:
      # Issue #408: no local emission; the report names the reused proc
      # and the origin it was exported from. The def counts as compiled
      # at the reused tiers, so the requireCompiled gate and wrapper
      # rerouting see it as compiled.
      let e = crossBlockImports[reused[d.name]]
      let key = reused[d.name]
      let origin = key[0 ..< key.find("\x00")]
      var entry = CodegenReportEntry(tier: cgtValue, slowPaths: @[])
      var usedProc = e.valueProc
      let reprReused = e.reprProc != "" and
        reusedReprNote.getOrDefault(d.name, "") == ""
      if reprReused:
        entry.tier = cgtRepr
        usedProc = e.reprProc
      entry.reason = "cross-block reuse of '" & usedProc & "' from '" &
        origin & "'"
      let note = reusedReprNote.getOrDefault(d.name, "")
      if note != "": entry.reason &= " (" & note & ")"
      entry.crossBlockFrom = usedProc & " from " & origin
      result.report[d.name] = entry
      if e.valueProc != "": result.compiled[d.name] = e.valueProc
      if reprReused:
        result.compiledRepr[d.name] = e.reprProc
        result.reprTypes[d.name] = reusedSig[d.name]
        result.q0Types[d.name] = e.q0Types
        if not e.reprBodySymbol.isNil:
          result.compiledReprBodySymbol[d.name] = e.reprBodySymbol
        if not e.reprSurfaceSymbol.isNil:
          result.compiledReprSurfaceSymbol[d.name] = e.reprSurfaceSymbol
        result.compiledReprGenericArgs[d.name] = e.reprGenericArgs
      continue
    var entry = CodegenReportEntry(tier: cgtInterpreter,
      reason: "Phase 1 unavailable: " &
        phase1Failures.getOrDefault(d.name, "definition was not compiled"),
      reasonPath: phase1FailurePaths.getOrDefault(d.name, ""),
      reasonSelfExplaining:
        phase1FailureSelfExplaining.getOrDefault(d.name, false),
      slowPaths: @[])
    if d.name in result.compiled:
      entry.tier = cgtValue
      entry.reason = "Phase 2 unavailable: " &
        reprFailures.getOrDefault(d.name, "definition was not considered")
      entry.reasonPath = reprFailurePaths.getOrDefault(d.name, "")
      entry.reasonSelfExplaining =
        reprFailureSelfExplaining.getOrDefault(d.name, false)
    if d.name in result.compiledRepr:
      entry.tier = cgtRepr
      entry.reason = "Phase 2 representation code emitted (" &
        reprSigSummary(result.reprTypes[d.name]) & ")"
    if d.name in erasedTerms:
      # Issue #401: slow paths are runtime calls to uncompiled definitions;
      # references from type positions (binder domains, `let` types) are
      # never evaluated, so only runtime references count.
      # Issue #408: a repr-compiled caller reaches its callees through
      # ctx.reprProcs (cross-block reused procs included), so for such a
      # caller only a callee without a repr proc is a slow path; a
      # value-tier caller still needs compiledProc.
      var ids = initTable[int, bool]()
      collectRuntimeRefIds(erasedTerms[d.name], ids, ctx.refs)
      var seenSlowPaths = initTable[string, bool]()
      for refId in ids.keys:
        if refId notin ctx.refs or ctx.refs[refId].kind != cgkDefn:
          continue
        if refId in ctx.inlineGenericDefs:
          continue  # direct call sites beta-reduce this helper into repr code
        if refId in ctx.recordPlans:
          continue  # mapped record type definition (#865): type-level
                    # only (eliminator type arguments), never a call
        let calleeSlow =
          if entry.tier == cgtRepr: refId notin ctx.reprProcs
          else: ctx.refs[refId].compiledProc.len == 0
        if calleeSlow:
          let slowName = ctx.refs[refId].name
          if not seenSlowPaths.getOrDefault(slowName, false):
            entry.slowPaths.add(slowName)
            seenSlowPaths[slowName] = true
      entry.slowPaths.sort()
    result.report[d.name] = entry
  # Issue #408: publish cross-block export info for import-origin defs
  # this block compiled (locally or by reuse — re-exporting a reused def
  # republishes the same proc names under the same key, so it is
  # idempotent). `postulatesUsed` is the transitive runtime closure's
  # postulate references, following cgkDefn refs through their erased
  # terms; the macro drops the repr tier when it intersects the block's
  # bound postulates, since a reusing block must not silently inherit
  # this block's host implementations.
  var refIdToDefName = initTable[int, string]()
  for name, refId in defRefIds.pairs:
    refIdToDefName[refId] = name
  for d in defs:
    if d.loc.source.len == 0 or d.loc.source.startsWith("<eponymBlock>"):
      continue
    let valueProc = result.compiled.getOrDefault(d.name, "")
    let reprProc = result.compiledRepr.getOrDefault(d.name, "")
    if valueProc == "" and reprProc == "": continue
    var postulatesUsed: seq[string] = @[]
    var seenPost = initHashSet[string]()
    var visited = initHashSet[string]()
    var stack = @[d.name]
    while stack.len > 0:
      let nm = stack.pop()
      if nm in visited: continue
      visited.incl(nm)
      if nm notin erasedTerms: continue
      var ids = initTable[int, bool]()
      collectRuntimeRefIds(erasedTerms[nm], ids, ctx.refs)
      for refId in ids.keys:
        if refId notin ctx.refs: continue
        let r = ctx.refs[refId]
        if r.kind == cgkPostulate:
          if r.name notin seenPost:
            seenPost.incl(r.name)
            postulatesUsed.add(r.name)
        elif r.kind == cgkDefn:
          let callee = refIdToDefName.getOrDefault(refId, "")
          if callee != "" and callee notin visited:
            stack.add(callee)
    postulatesUsed.sort()
    result.exportInfo[d.name] = CrossBlockExportInfo(
      origin: d.loc.source, valueProc: valueProc, reprProc: reprProc,
      sigSummary: if reprProc != "" and d.name in result.reprTypes:
                    reprSigSummary(result.reprTypes[d.name])
                  else: "",
      reprTypes: if reprProc != "" and d.name in result.reprTypes:
                   result.reprTypes[d.name]
                 else: @[],
      q0Types: if reprProc != "" and d.name in result.q0Types:
                 result.q0Types[d.name]
               else: @[],
      reprBodySymbol: if reprProc != "":
                        result.compiledReprBodySymbol.getOrDefault(d.name)
                      else: nil,
      reprSurfaceSymbol: if reprProc != "":
                           result.compiledReprSurfaceSymbol.getOrDefault(
                             d.name)
                         else: nil,
      reprGenericArgs: if reprProc != "":
                         result.compiledReprGenericArgs.getOrDefault(d.name)
                       else: @[],
      reprBodyOnlyGeneric: reprProc != "" and
        d.name in defRefIds and
        defRefIds[d.name] in ctx.reprProcs and
        ctx.reprProcs[defRefIds[d.name]].bodyOnlyGeneric,
      postulatesUsed: postulatesUsed)
  # Emit eliminator procs for every used eliminator. The fixpoint handles
  # templates that reference further eliminators; detectBadElims already
  # guaranteed templates compile.
  var elimBodies: seq[NimNode] = @[]
  var doneElims = initTable[int, bool]()
  while true:
    var pending: seq[int] = @[]
    for e in ctx.usedElims.keys:
      if not doneElims.getOrDefault(e, false): pending.add(e)
    if pending.len == 0: break
    for e in pending:
      doneElims[e] = true
      elimBodies.add(compileElimProc(ctx, e))
  var elimFwds: seq[NimNode] = @[]
  for e in doneElims.keys:
    var fwd = newNimNode(nnkProcDef)
    fwd.add(newTree(nnkPostfix, ident"*", ident(elimProcName(ctx, ctx.refs[e].name))))
    fwd.add(newEmptyNode())
    fwd.add(newEmptyNode())
    var fwdFormal = newNimNode(nnkFormalParams)
    fwdFormal.add(bindSym"Value")
    fwdFormal.add(newIdentDefs(ident"cgProcArgs",
      newTree(nnkBracketExpr, ident"seq", bindSym"Value"), newEmptyNode()))
    fwdFormal.add(newIdentDefs(ident"cgProcBindings",
      bindSym"RuntimeBindings", newEmptyNode()))
    fwd.add(fwdFormal)
    fwd.add(newEmptyNode())
    fwd.add(newEmptyNode())
    fwd.add(newEmptyNode())  # forward declaration: empty body
    elimFwds.add(fwd)
  result.procs = elimFwds & adapterBodies & reprAdapterBodies & defBodies &
    reprBodies & elimBodies
