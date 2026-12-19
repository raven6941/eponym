# eponym_embed.nim — Embedding dependently-typed sections in Nim programs
#
# The `eponym`/`eponymBlock` macros elaborate at compile time (type checking). This module
# provides the runtime support for *calling* elaborated definitions from
# Nim code.
#
# Design: the macro generates typed wrappers for primitive Int/Nat and
# explicitly mapped opaque postulated types. The lower-level call API accepts
# and returns ETT Values, so host adapters are not limited to primitive Int.
#
# Compile-time Nim AST/VM objects cannot be retained as runtime Term values;
# the evaluator also needs runtime closures for checked definitions. The
# embedded source is therefore checked again on the first runtime call and
# the resulting terms and globals are cached by source and base directory.
# Subsequent calls use the cache rather than re-elaborating.

import tables
import sequtils
import algorithm
import strutils
import options
import macros  # NimNode fields of HostRuntimeType
import erasure # Runtime evaluation uses QTT-erased checked terms
import elab
import eponym_init
import preterm  # Quantity constants for validating supported adapter shapes

type
  ## Public aliases for runtime values in generated wrapper signatures. Users
  ## can call raw-value wrappers by importing eponym_embed alone.
  RuntimeValue* = Value
  RuntimeGlobals* = Globals
  RuntimeValueResult* = tuple[value: RuntimeValue, globals: RuntimeGlobals]

type
  RuntimeNatIndexExprKind* = enum
    rnieArgument, rniePayloadArgument, rnieLiteral, rnieSuc, rnieAdd,
    rnieMul, rnieNot, rnieMin, rnieIf, rnieCall, rnieElim,
    rniePlaceholder, rnieConstructor

  RuntimeNatIndexExpr* = object
    ## Small checked descriptor expression. Argument positions refer to the
    ## constructor's explicit telescope. Computed forms (#867):
    ## `rnieNot` is Bool negation over the canonical 0/1 carrier,
    ## `rnieMin` is `natMin`, and `rnieIf` is a `boolElim`/`ifThenElse`
    ## conditional whose condition leaf is a Bool constructor argument
    ## (stored canonical) and whose branches are index expressions of
    ## the family's index type. `rnieCall` is a defined Nat function
    ## (`dbl n`): the descriptor records the callee and argument
    ## subexpressions, and every evaluation site calls the callee's
    ## compiled representation proc -- the same host computation the
    ## signature-side index lowering uses for `Vec[Nat, dbl(n)]`
    ## (#861) -- so recursive index functions work and no second
    ## arithmetic language is interpreted at the boundary. The
    ## callee's binders and result may each be Nat or Bool (`negB b`,
    ## `isZero n`, `toNat b`); the descriptor records each kind so
    ## argument subexpressions classify in their own language and a
    ## Bool result is enforced canonical at evaluation. A callee
    ## argument may also be payload-typed (`length Nat xs`, #581):
    ## `rniePayloadArgument` names the constructor payload field
    ## whose stored carrier feeds the callee at every evaluation
    ## site, and a compound payload argument
    ## (`length Nat (append Nat xs xs)`) is a nested `rnieCall`
    ## whose result is payload-typed (`callResultIsPayload`): its
    ## carrier feeds the outer callee unchanged, with no scalar
    ## conversion, at every evaluation site. `rnieElim` is an
    ## eliminator fold computing the index
    ## (#581 Gate 3): `natElim` over a Nat descriptor expression,
    ## `optionElim`/`listElim`/`vecElim` over a direct constructor
    ## payload field, or `eqElim` (whose value is its base branch;
    ## only the base is recorded). The motive is never evaluated.
    ## Step branches classify in this same language with the
    ## predecessor/element/tail-length/induction-hypothesis binders
    ## as `rniePlaceholder` leaves carrying unique placeholder
    ## names, so every evaluation site lowers the fold through the
    ## shared index plan (`lowerNatIndexPlan`) exactly as a
    ## signature-side eliminator index does. A step mentioning the
    ## tail value, a non-direct container scrutinee, and postulate
    ## heads fail closed by name at the declaration.
    case kind*: RuntimeNatIndexExprKind
    of rnieArgument, rniePayloadArgument:
      argumentPosition*: int
    of rnieLiteral:
      literal*: int
    of rnieSuc, rnieNot:
      operand*: ref RuntimeNatIndexExpr
    of rnieAdd, rnieMul, rnieMin:
      left*: ref RuntimeNatIndexExpr
      right*: ref RuntimeNatIndexExpr
    of rnieIf:
      condition*: ref RuntimeNatIndexExpr
      thenIndex*: ref RuntimeNatIndexExpr
      elseIndex*: ref RuntimeNatIndexExpr
    of rnieCall:
      calleeName*: string
      calleeRefId*: int
      callArgs*: seq[ref RuntimeNatIndexExpr]
      ## Per-argument and result Nat/Bool kinds (#867): a Bool
      ## argument subexpression classifies in the Bool language and
      ## a Bool result must evaluate to the canonical 0/1 carrier.
      callArgIsBool*: seq[bool]
      ## Per-argument payload kind (#581): a payload argument is
      ## an `rniePayloadArgument` leaf, passed to the callee as
      ## its stored carrier without scalar conversion.
      callArgIsPayload*: seq[bool]
      callResultIsBool*: bool
      ## Payload-typed result (#581): a compound payload argument
      ## built by a defined function over constructor payload
      ## fields; the result carrier passes to the outer callee
      ## without the Nat/Bool index conversion.
      callResultIsPayload*: bool
    of rnieElim:
      elimHead*: string
      elimZero*: ref RuntimeNatIndexExpr
      elimStep*: ref RuntimeNatIndexExpr
      elimScrut*: ref RuntimeNatIndexExpr
      ## `vecElim` length argument, recorded for referenced-scalar
      ## retention and eliminator-term matching; evaluation folds
      ## over the stored seq, whose length the Vec payload
      ## descriptor already validates.
      elimLength*: ref RuntimeNatIndexExpr
      elimElemIsBool*: bool
      ## Placeholder names in plan role order: natElim [k, ih],
      ## optionElim [x], listElim/vecElim [x, ih, i] (i empty for
      ## listElim). Unique per eliminator node so a nested fold's
      ## step can still reference an outer fold's placeholders.
      elimPlaceholderNames*: seq[string]
    of rniePlaceholder:
      placeholderName*: string
      placeholderIsBool*: bool
    of rnieConstructor:
      ## A constructor application as a payload argument or
      ## compound container scrutinee (#581 Gate 3):
      ## `length Nat (cons Nat 1 xs)`, `listElim ... (cons Nat 1
      ## xs)`. Only the built-in container constructors admit
      ## (`cons`/`nil` List, `cons`/`nil` Vec, `some`/`none`
      ## Option, distinguished by spine arity and the recorded
      ## family name); evaluation builds the host carrier
      ## (`@[elem] & tail`, `some(elem)`, typed empty) over the
      ## argument subexpressions at every site. Arguments are
      ## the value arguments only (type/length spine arguments
      ## drop out, the Vec length is recorded for matching);
      ## each is scalar Nat, scalar Bool, or payload.
      ctorFamilyName*: string
      ctorName*: string
      ctorArgs*: seq[ref RuntimeNatIndexExpr]
      ctorArgIsBool*: seq[bool]
      ctorArgIsPayload*: seq[bool]
      ctorElemIsBool*: bool
      ctorElemIsPayload*: bool
      ctorLength*: ref RuntimeNatIndexExpr

  TeleDomainDesc* = object
    ## One higher-order telescope binder domain (#581): a kind
    ## tree over Nat/Bool leaves -- `nat`, `bool`, `unit`,
    ## `list(T)`, `vec(T)`, `option(T)`, `sigma(A,B)`,
    ## `func(A,B)`, `param(k)` (uniform family parameter k), or
    ## `app(Name,T,...)` for a mapped record/datatype application
    ## whose carrier the declaration site resolves. `vecLengths`
    ## holds one descriptor index expression per `vec` node in
    ## preorder (literal -1 when the length is not checkable at
    ## invocation, e.g. under a function domain); a Sigma binder
    ## mention inside a length is an `rniePlaceholder` named
    ## `eponymTeleSigma<path>`, bound by the generated check from
    ## the first component before the second is checked.
    tree*: string
    vecLengths*: seq[RuntimeNatIndexExpr]

  DescriptorPlaceholder* = tuple[name: string, isBool: bool,
    isPayload: bool, forbiddenReason: string]
    ## One eliminator-step binder in descriptor classification
    ## (#581): de Bruijn order (innermost first), its Nat/Bool
    ## kind, whether it is a payload carrier (the seq tail value
    ## or a non-Nat/Bool element, materialized by the fold
    ## lowering and mentionable only in payload position), and
    ## why mentioning it fails closed when non-empty.

  WrapperLayerEntry* = object
    ## One nested-inductive wrapper layer's recorded
    ## instantiation (#581): which constructor/container/layer
    ## of the enclosing family, the member parameter position,
    ## and the surface types of all parameter arguments (the
    ## member entry is the inner occurrence's surface type).
    ## Sparse: only wrapper layers record an entry.
    ctorIndex*: int
    containerIndex*: int
    layer*: int
    member*: int
    args*: seq[NimNode]

  HostRuntimeType* = ref object
    ## Ref object (#581 VM budget): the ~90-field descriptor was
    ## copied by value through seq/table/helper parameters on
    ## every classification and descriptor walk in the macro VM.
    ## Sites that need an isolated snapshot clone explicitly
    ## (`cloneHostRuntimeType`); group members clone the manual
    ## template before stamping name/tag.
    ## One `runtimeType`/`runtimeTypeWitness`/`runtimeVector`/`runtimeList`/`runtimeOption`/
    ## `runtimeVariant`/`runtimeIndexedNat`/`runtimeCodec` declaration from an `eponymBlock` body:
    ## the host representation the typed wrappers convert to at the boundary.
    ## Issue #330 uses this as the backend's representation spec: the codegen
    ## emitter consults it to compile bodies against host representations
    ## directly instead of `Value`s.
    eponymName*: string
    nimType*: NimNode
    ## Explicit closed Eponym type to Nim carrier mapping used when a generic
    ## Univ parameter is instantiated with a structural host type.
    isRuntimeTypeWitness*: bool
    ## Synthesized by automatic structural witness derivation (#581):
    ## a composition of unambiguous registered leaves, not a host
    ## declaration, so it adds no trust boundary of its own.
    isDerivedTypeWitness*: bool
    eponymType*: NimNode
    isRuntimeVector*: bool
    isRuntimeList*: bool
    isRuntimeOption*: bool
    isRuntimeVariant*: bool
    isRuntimeIndexedNat*: bool
    isRuntimeIndexedNatRecursive*: bool
    isRuntimeIndexedFamily*: bool
    isRuntimeIndexedFamilyGroup*: bool
    runtimeIndexedFamilyMemberNames*: seq[string]
    ## Per-member index presence for a group (#867); empty for a
    ## standalone family, where `runtimeIndexedFamilyHasIndex`
    ## speaks for the one family.
    runtimeIndexedFamilyMemberHasIndex*: seq[bool]
    runtimeIndexedFamilyHasIndex*: bool
    ## Bool-indexed family (#867): the index is the canonical Bool
    ## carrier stored in the node's int index field (false = 0,
    ## true = 1); descriptor index expressions are literals, direct
    ## Bool constructor arguments, `not`, or conditionals (#867).
    runtimeIndexedFamilyIndexIsBool*: bool
    ## Parameterized indexed family (#867): uniform Univ
    ## parameters before the index (`MFam : Univ -> Univ -> Nat ->
    ## Univ`). Descriptor argument positions exclude the parameter
    ## binders; the declared layout is a template whose payload
    ## fields spell each parameter as its
    ## `indexedFamilyParameterPlaceholder`, substituted with the
    ## instantiation's host carriers at every use site. Zero for
    ## parameter-free families.
    runtimeIndexedFamilyParameterCount*: int
    runtimeIndexedFamilyParameterNames*: seq[string]
    runtimeIndexedFamilyBoolArgumentPositions*: seq[seq[int]]
    runtimeIndexedFamilyFamilyTag*: int
    runtimeIndexedFamilyConstructorRefIds*: seq[int]
    runtimeIndexedFamilyConstructorNames*: seq[string]
    runtimeIndexedFamilyArgumentCounts*: seq[int]
    ## Erased (quantity-0) constructor field positions (#581):
    ## dropped from the carrier -- no payload, scalar, or child
    ## storage -- and bound to a dummy in fold method
    ## environments (the method binder is quantity-0, so the
    ## value is never read relevantly). Implicit fields are
    ## stored and validated like explicit ones.
    runtimeIndexedFamilyErasedArgumentPositions*: seq[seq[int]]
    runtimeIndexedFamilyNatArgumentPositions*: seq[seq[int]]
    runtimeIndexedFamilyNatArgumentBinderNames*: seq[seq[string]]
    runtimeIndexedFamilyIndexArgumentPositions*: seq[int]
    runtimeIndexedFamilyResultIndices*: seq[RuntimeNatIndexExpr]
    runtimeIndexedFamilyIndexBinderNames*: seq[string]
    runtimeIndexedFamilyFixedIndices*: seq[int]
    runtimeIndexedFamilyPayloadArgumentPositions*: seq[seq[int]]
    runtimeIndexedFamilyPayloadTypes*: seq[seq[NimNode]]
    runtimeIndexedFamilyPayloadEponymTypes*: seq[seq[NimNode]]
    runtimeIndexedFamilyRecursiveArgumentPositions*: seq[seq[int]]
    runtimeIndexedFamilyRecursiveArgumentIndices*: seq[seq[RuntimeNatIndexExpr]]
    runtimeIndexedFamilyConstructorFamilyTags*: seq[int]
    runtimeIndexedFamilyRecursiveArgumentFamilies*: seq[seq[int]]
    runtimeIndexedFamilyVectorPayloadArguments*: seq[seq[int]]
    runtimeIndexedFamilyVectorPayloadIndices*: seq[seq[RuntimeNatIndexExpr]]
    runtimeIndexedFamilyMatrixPayloadArguments*: seq[seq[int]]
    runtimeIndexedFamilyMatrixPayloadIndices*: seq[seq[seq[RuntimeNatIndexExpr]]]
    ## Payload fields whose type is another declared family
    ## (#867): the payload field index, the payload family name,
    ## and its descriptor index expression (fixed 0 when the
    ## payload family is unindexed), so both boundary validators
    ## recurse into the payload node instead of trusting it.
    runtimeIndexedFamilyExternalPayloadFieldIndices*: seq[seq[int]]
    runtimeIndexedFamilyExternalPayloadFamilies*: seq[seq[string]]
    runtimeIndexedFamilyExternalPayloadIndices*:
      seq[seq[RuntimeNatIndexExpr]]
    ## Higher-order payload fields (#581): a constructor field
    ## `Pi tele. Target` where Target is this family or a group
    ## member (recursive), a uniform Univ parameter (`Nat -> A`
    ## inside a wrapper), a scalar (`Nat -> Nat`, `Nat -> Bool`),
    ## or another declared family (`Nat -> Fam (suc zero)`). The
    ## payload layout stores a type-erased closure
    ## (`proc(tele carriers): RootRef`) for a family target,
    ## because the layout cannot spell its own node type (illegal
    ## type recursion); a parameter target stores
    ## `proc(tele): placeholder` and a scalar target
    ## `proc(tele): int` (native `bool` for a Bool result).
    ## Generated code wraps a family/scalar closure on read,
    ## validating the produced value per invocation. Per
    ## constructor: payload field indices, target tags (group
    ## tag / 0 standalone for a recursive target;
    ## `hoPayloadTargetParameter` / `hoPayloadTargetScalar` /
    ## `hoPayloadTargetExternal` otherwise, with the target name
    ## in the sparse entries below), child index expressions
    ## (tele binder i is argument position argumentCount + i;
    ## literal 0 for a parameter/scalar target), and tele domain
    ## kinds (true = Bool).
    runtimeIndexedFamilyHoPayloadFieldIndices*: seq[seq[int]]
    runtimeIndexedFamilyHoPayloadFamilies*: seq[seq[int]]
    ## Sparse target names for non-recursive higher-order
    ## payloads (#581): flat entries "ctor,hoIx,name" (the
    ## parameter, scalar, or external family name), empty when
    ## every higher-order field is recursive, so mapping copies
    ## stay cheap in the macro VM.
    runtimeIndexedFamilyHoPayloadTargetNames*: seq[string]
    runtimeIndexedFamilyHoPayloadIndices*: seq[seq[RuntimeNatIndexExpr]]
    runtimeIndexedFamilyHoPayloadTeleIsBool*: seq[seq[seq[bool]]]
    ## Telescope binder domain descriptors and their resolved
    ## host carriers (#581), parallel to the kinds above; empty
    ## for mappings that predate compound domains.
    runtimeIndexedFamilyHoPayloadTeleDomains*:
      seq[seq[seq[TeleDomainDesc]]]
    runtimeIndexedFamilyHoPayloadTeleCarriers*:
      seq[seq[seq[NimNode]]]
    ## Nested container payload fields (#581): a constructor field
    ## `Option/List/Vec (Target idx)` or `Sig(a: A, Target idx)` /
    ## `Sig(p: Target idx, A)` where Target is this family or a
    ## group member. The payload layout stores the elements as
    ## `seq[RootRef]` (the layout cannot spell its own node type),
    ## or for Sigma a tuple of the other component and that seq.
    ## Per constructor: payload field indices, container kinds
    ## (0 Option, 1 List, 2 Vec, 3 Sigma member-second, 4 Sigma
    ## member-first), target family tags, element index
    ## expressions (a Sigma binder leaf is argument position =
    ## the field position), Vec length expressions, and Sigma
    ## other-component kinds (-1 other, 0 Nat, 1 Bool).
    runtimeIndexedFamilyContainerPayloadFieldIndices*: seq[seq[int]]
    runtimeIndexedFamilyContainerPayloadKinds*: seq[seq[int]]
    ## Higher-order leaf telescope (#581 container-of-HO): per
    ## constructor, per container payload, whether each leaf
    ## telescope binder is Bool. Empty for a direct leaf.
    runtimeIndexedFamilyContainerPayloadHoTeleIsBool*:
      seq[seq[seq[bool]]]
    runtimeIndexedFamilyContainerPayloadHoTeleDomains*:
      seq[seq[seq[TeleDomainDesc]]]
    runtimeIndexedFamilyContainerPayloadHoTeleCarriers*:
      seq[seq[seq[NimNode]]]
    runtimeIndexedFamilyContainerPayloadFamilies*: seq[seq[int]]
    ## A container payload whose leaf is a different declared
    ## family (container-of-other-family, #581) records target
    ## tag -1 above and its leaf name in the wrapper-names
    ## entries below at layer -1; the leaf validates through
    ## that family's own boundary walk at the descriptor
    ## element index, and carries no induction hypothesis.
    runtimeIndexedFamilyContainerPayloadIndices*:
      seq[seq[RuntimeNatIndexExpr]]
    runtimeIndexedFamilyContainerPayloadVecLengths*:
      seq[seq[RuntimeNatIndexExpr]]
    runtimeIndexedFamilyContainerPayloadSigmaOtherKinds*:
      seq[seq[int]]
    ## Container layer chains (#581, arbitrary depth): per
    ## constructor, per container payload, the layer kinds
    ## outermost-first, each layer's Vec length expression, and
    ## each layer's Sigma other-component kind. The scalar
    ## fields above record the outermost layer; a chain of
    ## length 1 is the original one-level form. Deeper layers
    ## store boxed (`EponymContainerBox`) inside the erased
    ## element sequence, and a Sigma binder leaf in the element
    ## index / Vec lengths is a placeholder named by its layer
    ## (`containerSigmaPlaceholder`).
    runtimeIndexedFamilyContainerPayloadChains*: seq[seq[seq[int]]]
    runtimeIndexedFamilyContainerPayloadChainVecLengths*:
      seq[seq[seq[RuntimeNatIndexExpr]]]
    runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds*:
      seq[seq[seq[int]]]
    ## Nested-inductive wrapper layers (#581): flat sparse
    ## entries "ctor,container,layer,name" for each wrapper
    ## layer, plus "ctor,container,-1,name" for a
    ## container-of-other-family leaf (empty when none, so
    ## mapping copies stay cheap in the macro VM). A wrapper
    ## layer stores the wrapper node itself, type-erased; its
    ## member fields hold the inner layer's checked
    ## representation.
    runtimeIndexedFamilyContainerPayloadWrapperNames*:
      seq[string]
    ## Multi-parameter wrapper layers (#581): sparse recorded
    ## instantiations (member position + parameter argument
    ## surface types) for each wrapper layer above.
    runtimeIndexedFamilyContainerPayloadWrapperLayers*:
      seq[WrapperLayerEntry]
    runtimeIndexedFamilyMaxChildren*: int
    runtimeFamilyKey*: string
    runtimeConstructorName*: string
    runtimeFixedConstructorName*: string
    runtimeConstructorNames*: seq[string]
    runtimeIndexedNatHasVecPayload*: bool
    runtimeIndexedNatHasVectorDataPayload*: bool
    runtimeIndexedNatRecursiveVarName*: string
    runtimeIndexedNatRecursiveDataName*: string
    runtimeIndexedNatRecursiveMinusName*: string
    runtimeIndexedNatRecursiveMatVecName*: string
    runtimeIndexedNatRecursiveHasMatVec*: bool
    isRuntimeCExpr*: bool
    runtimeCExprConstructorNames*: seq[string]
    runtimeCExprLogSumConstructorName*: string
    runtimeCExprAddConstructorName*: string
    runtimeCExprConstantConstructorName*: string
    runtimeCExprScaleConstructorName*: string
    runtimeCExprFamilyName*: string
    isRuntimeCodec*: bool
    ## Derived finite product types expose their checked field types to the
    ## direct representation backend, so the same recursive plan can be used
    ## inside List/Option/Vec without trusting an opaque codec boundary.
    runtimeProductFieldTypes*: seq[Term]
    hasRecordCodec*: bool  ## Issue #401: the Eponym type also has a
      ## `runtimeRecordTrusted` codec. The codec defines the boundary
      ## semantics (including dependent-index checks), so the mapping is
      ## not an opaque identity representation even though it is a plain
      ## `runtimeType` declaration.
    isGenericTypeWitnessable*: bool
    encoder*: NimNode
    decoder*: NimNode

  PostulateReprBinding* = object
    ## Issue #401: a postulate bound to a host procedure, for direct
    ## representation-tier calls. The repr backend emits a forwarder
    ## named `forwarderName` that calls the host implementation with
    ## host-typed arguments — no `Value` layer, no interpreter. Only
    ## bindings whose postulate type is fully within the representation
    ## fragment get a forwarder; the rest keep the Phase 1 backend.
    ## Issue #522: the forwarder bakes the block's host implementation,
    ## so it is block-scoped, not shared cross-block: the first
    ## eponymBlock in a compilation to emit a forwarder for a postulate
    ## keeps `eponymCompiledRepr_<name>`; later blocks get a
    ## block-disambiguated name.
    postulateName*: string
    implementation*: NimNode  ## the bound host procedure
    argCount*: int  ## host-procedure value arguments (excluding the result)
    forwarderName*: string  ## emitted forwarder proc name (issue #522)

type
  EponymSeqView*[T] = object
    ## Zero-copy suffix window over a `seq` carrier (#581 Gate 4):
    ## generated `vecElim`/`listElim` folds bind the tail binder to a
    ## view instead of slicing (copying) the suffix at every step,
    ## when every use of that binder in the cons-case body is as an
    ## eliminator scrutinee. A pointer window, not a seq field: Nim
    ## seq assignment copies the payload, so a seq-carrying view
    ## would copy per step anyway. The view never crosses a host
    ## boundary and never escapes the fold step (codegen admits it
    ## only when no lambda captures the tail), so the borrowed
    ## buffer outlives every use; a tail use that needs the `seq`
    ## carrier materializes as before.
    data*: ptr UncheckedArray[T]
    start*: int
    total*: int


proc cloneHostRuntimeType*(m: HostRuntimeType): HostRuntimeType =
  ## Snapshot copy (#581 VM budget): `HostRuntimeType` is a ref
  ## object so mapping/seq/table copies in the macro VM are
  ## pointer copies; sites that previously copied the object
  ## into a fresh ref to isolate later mutation clone instead.
  if m.isNil: return nil
  result = HostRuntimeType()
  result.eponymName = m.eponymName
  result.nimType = m.nimType
  result.isRuntimeTypeWitness = m.isRuntimeTypeWitness
  result.isDerivedTypeWitness = m.isDerivedTypeWitness
  result.eponymType = m.eponymType
  result.isRuntimeVector = m.isRuntimeVector
  result.isRuntimeList = m.isRuntimeList
  result.isRuntimeOption = m.isRuntimeOption
  result.isRuntimeVariant = m.isRuntimeVariant
  result.isRuntimeIndexedNat = m.isRuntimeIndexedNat
  result.isRuntimeIndexedNatRecursive = m.isRuntimeIndexedNatRecursive
  result.isRuntimeIndexedFamily = m.isRuntimeIndexedFamily
  result.isRuntimeIndexedFamilyGroup = m.isRuntimeIndexedFamilyGroup
  result.runtimeIndexedFamilyMemberNames = m.runtimeIndexedFamilyMemberNames
  result.runtimeIndexedFamilyMemberHasIndex = m.runtimeIndexedFamilyMemberHasIndex
  result.runtimeIndexedFamilyHasIndex = m.runtimeIndexedFamilyHasIndex
  result.runtimeIndexedFamilyIndexIsBool = m.runtimeIndexedFamilyIndexIsBool
  result.runtimeIndexedFamilyParameterCount = m.runtimeIndexedFamilyParameterCount
  result.runtimeIndexedFamilyParameterNames = m.runtimeIndexedFamilyParameterNames
  result.runtimeIndexedFamilyBoolArgumentPositions = m.runtimeIndexedFamilyBoolArgumentPositions
  result.runtimeIndexedFamilyFamilyTag = m.runtimeIndexedFamilyFamilyTag
  result.runtimeIndexedFamilyConstructorRefIds = m.runtimeIndexedFamilyConstructorRefIds
  result.runtimeIndexedFamilyConstructorNames = m.runtimeIndexedFamilyConstructorNames
  result.runtimeIndexedFamilyArgumentCounts = m.runtimeIndexedFamilyArgumentCounts
  result.runtimeIndexedFamilyErasedArgumentPositions = m.runtimeIndexedFamilyErasedArgumentPositions
  result.runtimeIndexedFamilyNatArgumentPositions = m.runtimeIndexedFamilyNatArgumentPositions
  result.runtimeIndexedFamilyNatArgumentBinderNames = m.runtimeIndexedFamilyNatArgumentBinderNames
  result.runtimeIndexedFamilyIndexArgumentPositions = m.runtimeIndexedFamilyIndexArgumentPositions
  result.runtimeIndexedFamilyResultIndices = m.runtimeIndexedFamilyResultIndices
  result.runtimeIndexedFamilyIndexBinderNames = m.runtimeIndexedFamilyIndexBinderNames
  result.runtimeIndexedFamilyFixedIndices = m.runtimeIndexedFamilyFixedIndices
  result.runtimeIndexedFamilyPayloadArgumentPositions = m.runtimeIndexedFamilyPayloadArgumentPositions
  result.runtimeIndexedFamilyPayloadTypes = m.runtimeIndexedFamilyPayloadTypes
  result.runtimeIndexedFamilyPayloadEponymTypes = m.runtimeIndexedFamilyPayloadEponymTypes
  result.runtimeIndexedFamilyRecursiveArgumentPositions = m.runtimeIndexedFamilyRecursiveArgumentPositions
  result.runtimeIndexedFamilyRecursiveArgumentIndices = m.runtimeIndexedFamilyRecursiveArgumentIndices
  result.runtimeIndexedFamilyConstructorFamilyTags = m.runtimeIndexedFamilyConstructorFamilyTags
  result.runtimeIndexedFamilyRecursiveArgumentFamilies = m.runtimeIndexedFamilyRecursiveArgumentFamilies
  result.runtimeIndexedFamilyVectorPayloadArguments = m.runtimeIndexedFamilyVectorPayloadArguments
  result.runtimeIndexedFamilyVectorPayloadIndices = m.runtimeIndexedFamilyVectorPayloadIndices
  result.runtimeIndexedFamilyMatrixPayloadArguments = m.runtimeIndexedFamilyMatrixPayloadArguments
  result.runtimeIndexedFamilyMatrixPayloadIndices = m.runtimeIndexedFamilyMatrixPayloadIndices
  result.runtimeIndexedFamilyExternalPayloadFieldIndices = m.runtimeIndexedFamilyExternalPayloadFieldIndices
  result.runtimeIndexedFamilyExternalPayloadFamilies = m.runtimeIndexedFamilyExternalPayloadFamilies
  result.runtimeIndexedFamilyExternalPayloadIndices = m.runtimeIndexedFamilyExternalPayloadIndices
  result.runtimeIndexedFamilyHoPayloadFieldIndices = m.runtimeIndexedFamilyHoPayloadFieldIndices
  result.runtimeIndexedFamilyHoPayloadFamilies = m.runtimeIndexedFamilyHoPayloadFamilies
  result.runtimeIndexedFamilyHoPayloadTargetNames = m.runtimeIndexedFamilyHoPayloadTargetNames
  result.runtimeIndexedFamilyHoPayloadIndices = m.runtimeIndexedFamilyHoPayloadIndices
  result.runtimeIndexedFamilyHoPayloadTeleIsBool = m.runtimeIndexedFamilyHoPayloadTeleIsBool
  result.runtimeIndexedFamilyHoPayloadTeleDomains = m.runtimeIndexedFamilyHoPayloadTeleDomains
  result.runtimeIndexedFamilyHoPayloadTeleCarriers = m.runtimeIndexedFamilyHoPayloadTeleCarriers
  result.runtimeIndexedFamilyContainerPayloadFieldIndices = m.runtimeIndexedFamilyContainerPayloadFieldIndices
  result.runtimeIndexedFamilyContainerPayloadKinds = m.runtimeIndexedFamilyContainerPayloadKinds
  result.runtimeIndexedFamilyContainerPayloadHoTeleIsBool = m.runtimeIndexedFamilyContainerPayloadHoTeleIsBool
  result.runtimeIndexedFamilyContainerPayloadHoTeleDomains = m.runtimeIndexedFamilyContainerPayloadHoTeleDomains
  result.runtimeIndexedFamilyContainerPayloadHoTeleCarriers = m.runtimeIndexedFamilyContainerPayloadHoTeleCarriers
  result.runtimeIndexedFamilyContainerPayloadFamilies = m.runtimeIndexedFamilyContainerPayloadFamilies
  result.runtimeIndexedFamilyContainerPayloadIndices = m.runtimeIndexedFamilyContainerPayloadIndices
  result.runtimeIndexedFamilyContainerPayloadVecLengths = m.runtimeIndexedFamilyContainerPayloadVecLengths
  result.runtimeIndexedFamilyContainerPayloadSigmaOtherKinds = m.runtimeIndexedFamilyContainerPayloadSigmaOtherKinds
  result.runtimeIndexedFamilyContainerPayloadChains = m.runtimeIndexedFamilyContainerPayloadChains
  result.runtimeIndexedFamilyContainerPayloadChainVecLengths = m.runtimeIndexedFamilyContainerPayloadChainVecLengths
  result.runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds = m.runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds
  result.runtimeIndexedFamilyContainerPayloadWrapperNames = m.runtimeIndexedFamilyContainerPayloadWrapperNames
  result.runtimeIndexedFamilyContainerPayloadWrapperLayers = m.runtimeIndexedFamilyContainerPayloadWrapperLayers
  result.runtimeIndexedFamilyMaxChildren = m.runtimeIndexedFamilyMaxChildren
  result.runtimeFamilyKey = m.runtimeFamilyKey
  result.runtimeConstructorName = m.runtimeConstructorName
  result.runtimeFixedConstructorName = m.runtimeFixedConstructorName
  result.runtimeConstructorNames = m.runtimeConstructorNames
  result.runtimeIndexedNatHasVecPayload = m.runtimeIndexedNatHasVecPayload
  result.runtimeIndexedNatHasVectorDataPayload = m.runtimeIndexedNatHasVectorDataPayload
  result.runtimeIndexedNatRecursiveVarName = m.runtimeIndexedNatRecursiveVarName
  result.runtimeIndexedNatRecursiveDataName = m.runtimeIndexedNatRecursiveDataName
  result.runtimeIndexedNatRecursiveMinusName = m.runtimeIndexedNatRecursiveMinusName
  result.runtimeIndexedNatRecursiveMatVecName = m.runtimeIndexedNatRecursiveMatVecName
  result.runtimeIndexedNatRecursiveHasMatVec = m.runtimeIndexedNatRecursiveHasMatVec
  result.isRuntimeCExpr = m.isRuntimeCExpr
  result.runtimeCExprConstructorNames = m.runtimeCExprConstructorNames
  result.runtimeCExprLogSumConstructorName = m.runtimeCExprLogSumConstructorName
  result.runtimeCExprAddConstructorName = m.runtimeCExprAddConstructorName
  result.runtimeCExprConstantConstructorName = m.runtimeCExprConstantConstructorName
  result.runtimeCExprScaleConstructorName = m.runtimeCExprScaleConstructorName
  result.runtimeCExprFamilyName = m.runtimeCExprFamilyName
  result.isRuntimeCodec = m.isRuntimeCodec
  result.runtimeProductFieldTypes = m.runtimeProductFieldTypes
  result.hasRecordCodec = m.hasRecordCodec
  result.isGenericTypeWitnessable = m.isGenericTypeWitnessable
  result.encoder = m.encoder
  result.decoder = m.decoder

proc eponymSeqLen*[T](xs: seq[T]): int {.inline.} = xs.len
proc eponymSeqLen*[T](xs: EponymSeqView[T]): int {.inline.} =
  xs.total - xs.start
proc eponymSeqAt*[T](xs: seq[T], k: int): T {.inline.} = xs[k]
proc eponymSeqAt*[T](xs: EponymSeqView[T], k: int): T {.inline.} =
  xs.data[xs.start + k]
proc `[]`*[T](xs: EponymSeqView[T], k: int): var T {.inline.} =
  ## Lvalue element access so a fold step can bind a seq-carrying
  ## element with a `{.cursor.}` let instead of copying it (#581
  ## Gate 4 nested Vec). Same lifetime rule as the view itself: the
  ## borrowed element never escapes the fold step.
  xs.data[xs.start + k]
template eponymSeqViewTail*(xs, fromIdx: untyped): untyped =
  ## A template, not a proc: an array scrutinee passed by value would
  ## leave the window pointing at the parameter copy. Expanding at
  ## the call site borrows the caller's buffer directly.
  when xs is EponymSeqView:
    EponymSeqView[typeof(xs.data[0])](data: xs.data,
      start: xs.start + fromIdx, total: xs.total)
  else:
    EponymSeqView[typeof(xs[0])](
      data: if eponymSeqLen(xs) == 0: nil
            else: cast[ptr UncheckedArray[typeof(xs[0])]](
              unsafeAddr xs[0]),
      start: fromIdx, total: eponymSeqLen(xs))
proc eponymSeqMaterializeTail*[T](xs: seq[T], fromIdx: int): seq[T] {.
    inline.} =
  xs[fromIdx .. ^1]
proc eponymSeqMaterializeTail*[T](xs: EponymSeqView[T],
                                  fromIdx: int): seq[T] {.inline.} =
  let n = xs.total - xs.start - fromIdx
  result = newSeq[T](n)
  for i in 0 ..< n:
    result[i] = xs.data[xs.start + fromIdx + i]
# Literal-length Vec scrutinees cross as Nim arrays; folds over them
# read through the same helpers.
proc eponymSeqLen*[I, T](xs: array[I, T]): int {.inline.} = xs.len
proc eponymSeqAt*[I, T](xs: array[I, T], k: int): T {.inline.} =
  xs[cast[I](k)]
proc eponymSeqMaterializeTail*[I, T](xs: array[I, T],
                                     fromIdx: int): seq[T] {.inline.} =
  result = newSeq[T](xs.len - fromIdx)
  for i in fromIdx ..< xs.len:
    result[i - fromIdx] = xs[cast[I](i)]

proc hostIntUnary*(implementation: proc(x: int): int): Value
proc hostIntToNat*(implementation: proc(x: int): int,
                   globals: Globals): Value
proc intToNatHost*(value: int): int
proc hostOpaqueUnary*[T](implementation: proc(x: T): T): Value
proc hostOpaqueIndexedNullary*[T](indexArity: int,
                                  implementation: proc(): T): Value
proc hostOpaqueMapUnary*[A, B](implementation: proc(x: A): B): Value
proc hostOpaqueBinary*[A, B, C](implementation: proc(x: A, y: B): C): Value
proc hostOpaqueTernary*[A, B, C, D](
  implementation: proc(x: A, y: B, z: C): D): Value
proc hostOpaqueQuaternary*[A, B, C, D, E](
  implementation: proc(w: A, x: B, y: C, z: D): E): Value
proc hostOpaqueQuinary*[A, B, C, D, E, F](
  implementation: proc(v: A, w: B, x: C, y: D, z: E): F): Value
proc hostOpaqueNatUnary*[T](implementation: proc(x: T): int): Value
proc hostNatOpaqueBinary*[T](implementation: proc(n: int, x: T): T): Value
proc hostNatOpaqueBinary*[T](globals: Globals,
  implementation: proc(n: int, x: T): T): Value
proc hostNatOpaqueMapBinary*[A, B](
  implementation: proc(n: int, x: A): B): Value
proc hostNatOpaqueMapBinary*[A, B](globals: Globals,
  implementation: proc(n: int, x: A): B): Value
proc hostValueNary*(arity: int,
                    implementation: proc(args: seq[Value],
                                          globals: Globals): Value,
                    globals: Globals): Value
proc validateHostValueNaryType*(globals: Globals,
                                postulateName: string): int
proc callRuntimeValue*(fn: Value, args: openArray[Value]): Value
proc natToValue*(n: int, globals: Globals): Value
proc valueToNat*(v: Value, globals: Globals): int
proc runtimeValueDebugString*(value: RuntimeValue,
                              globals: RuntimeGlobals): string
proc debugEchoRuntimeValue*(args: seq[RuntimeValue],
                            globals: RuntimeGlobals): RuntimeValue

# Cache: (baseDir, source) key -> checked module state. Retaining globals is
# required for runtime postulate bindings to use the identities assigned by
# the checker rather than resolve by a potentially ambiguous name.
type CheckedRuntime = object
  defs: seq[ElabDef]
  globals: Globals

var defCache {.global.}: Table[string, CheckedRuntime]
var holeDefCache {.global.}: Table[string, seq[ElabDef]]

proc initRuntimeBindings*(): RuntimeBindings =
  ## Create an empty environment for explicit host postulate bindings.
  initTable[int, Value]()

proc cacheKey(baseDir, src: string): string =
  baseDir & "\x1f" & src

proc getDefs*(src: string): seq[ElabDef] =
  ## Get elaborated defs for source, using cache.
  if src in defCache:
    return defCache[src].defs
  let checked = elabCheckStateG(src)
  defCache[src] = CheckedRuntime(defs: checked.defs,
                                 globals: checked.globals)
  checked.defs

proc getGlobals*(src: string): Globals =
  ## Retrieve the checked global table for a non-directory embedded module.
  discard getDefs(src)
  defCache[src].globals

proc getDefsDir*(baseDir, src: string): seq[ElabDef] =
  ## Issue #131: like getDefs, but `import "path.ep"` declarations in `src`
  ## resolve relative to `baseDir` (via elabCheckDir). Used by eponymBlock
  ## wrappers so the one-time runtime elaboration sees the same modules as
  ## compile-time elaboration.
  ## Issue #478: elaboration here is hole-tolerant, raising on the
  ## first non-hole failure, so a block containing an unused hole def
  ## no longer crashes every wrapper at runtime. Hole-free sources
  ## elaborate identically to the strict path, and a genuine error
  ## still raises ElabError.
  let key = cacheKey(baseDir, src)
  if key in defCache:
    return defCache[key].defs
  let checked = elabCheckDirStateAllHoles(src, baseDir)
  if checked.errMsg.len > 0:
    let e = newException(ElabError, checked.errMsg)
    e.loc = checked.errLoc
    raise e
  defCache[key] = CheckedRuntime(defs: checked.allDefs,
                                 globals: checked.globals)
  checked.allDefs

proc getGlobalsDir*(baseDir, src: string): Globals =
  ## Retrieve the checked globals associated with the same runtime module
  ## state as getDefsDir, including postulates from imported modules.
  discard getDefsDir(baseDir, src) # populate cache on first use
  defCache[cacheKey(baseDir, src)].globals

proc bindHostValue*(bindings: var RuntimeBindings, globals: Globals,
                    postulateName: string, implementation: Value) =
  ## Bind one checked postulate reference to a runtime ETT value. The host
  ## implementation is trusted to honor the declared contract.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let id = entry.tm.refId
  if id in bindings:
    raise newException(ValueError,
      "duplicate runtime binding for postulate: " & postulateName)
  bindings[id] = implementation

proc bindHostValueNary*(bindings: var RuntimeBindings, globals: Globals,
                        postulateName: string,
                        implementation: proc(args: seq[Value],
                                              globals: Globals): Value) =
  let arity = validateHostValueNaryType(globals, postulateName)
  bindHostValue(bindings, globals, postulateName,
                hostValueNary(arity, implementation, globals))

proc opaqueTypeHeadId(ty: Term): int
proc canonicalNatConstructorIds(globals: Globals):
    tuple[zeroId, sucId: int, valid: bool]

proc mentionsBoundIndex(ty: Term, depth = 0): bool =
  ## Whether the outermost binder is used in `ty`. De Bruijn indices make
  ## this independent of the display name, and the depth adjustment keeps
  ## occurrences under nested binders distinct from the outer binder.
  if ty.isNil: return false
  case ty.kind
  of tV:
    ty.idx == depth
  of tPi, tSi, tLam:
    mentionsBoundIndex(ty.dom, depth) or
      mentionsBoundIndex(ty.scope.bdy, depth + 1)
  of tApp:
    mentionsBoundIndex(ty.fn, depth) or mentionsBoundIndex(ty.arg, depth)
  of tPair:
    mentionsBoundIndex(ty.pFst, depth) or mentionsBoundIndex(ty.pSnd, depth) or
      mentionsBoundIndex(ty.pScope.bdy, depth + 1)
  of tFst, tSnd, tAbsurd:
    mentionsBoundIndex(ty.sub, depth)
  of tLet:
    mentionsBoundIndex(ty.letVal, depth) or mentionsBoundIndex(ty.letTy, depth)
  else:
    false

proc isIndexBinderDomain(globals: Globals, ty: Term): bool =
  if ty.isNil or ty.kind != tR: return false
  for name in ["Nat", "Int", "Bool"]:
    if name in globals and not globals[name].tm.isNil and
        globals[name].tm.kind == tR and globals[name].tm.refId == ty.refId:
      return true
  false

proc countSpineBinders(ty: Term): int =
  ## Number of Pi binders in the type's spine (the argument telescope for
  ## the first-order postulates the host adapters cover).
  var t = ty
  while not t.isNil and t.kind == tPi:
    inc result
    t = t.scope.bdy

proc stripLeadingIndexBinders*(globals: Globals, ty: Term,
                               expectedArgCount: int): Term =
  ## Strip leading primitive binders that are actually used by a later
  ## domain or result, but only while the spine still has more binders
  ## than the binding declares as value arguments. The count guard is
  ## what keeps a primitive *value* argument from being stripped: in
  ## `Pi(n: Int, Vec[Int, 3] -> Qty[d] -> Qty[scaleDim n d])` the binder
  ## `n` is used later, but the binding declares three value arguments
  ## and the spine has exactly three, so nothing is stripped. A plain
  ## `Nat -> ...` value argument likewise remains a value argument;
  ## `Pi(n: Nat, Vec[A, n] -> ...)` bound over one value argument is the
  ## index binder shape.
  result = ty
  var remainingBinders = countSpineBinders(ty)
  while not result.isNil and result.kind == tPi and
      remainingBinders > expectedArgCount and
      isIndexBinderDomain(globals, result.dom) and
      mentionsBoundIndex(result.scope.bdy):
    result = result.scope.bdy
    dec remainingBinders

proc validateHostSigmaAdapterType*(globals: Globals, postulateName: string,
    argTypeNames: openArray[string], firstTypeName, secondTypeName: string,
    allowDependentIndex = false) =
  ## Validate named arguments followed by a non-dependent Sigma result:
  ## A1 -> ... -> An -> Sig(B, C). The Sigma fields are checked by their
  ## type-family heads; indices on named families remain part of the trusted
  ## host codec boundary.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  for typeName in argTypeNames:
    if typeName notin globals or globals[typeName].tm.isNil or
        globals[typeName].tm.kind != tR:
      raise newException(ValueError,
        "structured adapter type is not a declared Eponym type: " & typeName)
  for typeName in [firstTypeName, secondTypeName]:
    if typeName notin globals or globals[typeName].tm.isNil or
        globals[typeName].tm.kind != tR:
      raise newException(ValueError,
        "structured adapter type is not a declared Eponym type: " & typeName)
  let expectedFirstId = globals[firstTypeName].tm.refId
  let expectedSecondId = globals[secondTypeName].tm.refId
  var current = stripLeadingIndexBinders(globals, entry.ty, argTypeNames.len)
  var validArguments = true
  for argTypeName in argTypeNames:
    if current.isNil or current.kind != tPi or current.impl or
        current.qty == q0 or
        opaqueTypeHeadId(current.dom) != globals[argTypeName].tm.refId:
      validArguments = false
      break
    current = current.scope.bdy
  let pairTy = current
  var dependent = false
  proc referencesSigmaBinder(term: Term, depth: int): bool =
    if term.isNil: return false
    if term.kind == tV: return term.idx == depth
    case term.kind
    of tPi, tSi, tLam:
      referencesSigmaBinder(term.dom, depth) or
        referencesSigmaBinder(term.scope.bdy, depth + 1)
    of tApp:
      referencesSigmaBinder(term.fn, depth) or
        referencesSigmaBinder(term.arg, depth)
    of tPair:
      referencesSigmaBinder(term.pFst, depth) or
        referencesSigmaBinder(term.pSnd, depth) or
        referencesSigmaBinder(term.pScope.bdy, depth + 1)
    of tFst, tSnd, tAbsurd:
      referencesSigmaBinder(term.sub, depth)
    of tLet:
      referencesSigmaBinder(term.letVal, depth) or
        referencesSigmaBinder(term.letTy, depth) or
        referencesSigmaBinder(term.letScope.bdy, depth + 1)
    of tR, tV, tMeta, tC, tInt, tPrim, tNatLit, tNatSing, tType: false
  if pairTy != nil and pairTy.kind == tSi:
    dependent = referencesSigmaBinder(pairTy.scope.bdy, 0)
  if not validArguments or pairTy.isNil or pairTy.kind != tSi or
      pairTy.impl or (dependent and not allowDependentIndex) or
      opaqueTypeHeadId(pairTy.dom) != expectedFirstId or
      opaqueTypeHeadId(pairTy.scope.bdy) != expectedSecondId:
    let argTypeSig = argTypeNames.join(" -> ")
    raise newException(ValueError,
      "structured pair adapter requires postulate '" & postulateName &
      "' to have type " & argTypeSig & " -> Sig(" & firstTypeName & ", " &
      secondTypeName & ") with " &
      (if allowDependentIndex: "a mapped pair" else: "a non-dependent pair"))

proc validateHostVectorCodec*(globals: Globals, familyName: string) =
  ## Accept the canonical length-indexed vector shape with `nil` and `cons`.
  if familyName notin globals or "Nat" notin globals or
      "nil" notin globals or "cons" notin globals:
    raise newException(ValueError,
      "runtimeVector requires the family, Nat, nil, and cons declarations")
  let family = globals[familyName]
  let nat = globals["Nat"]
  let nilCtor = globals["nil"]
  let consCtor = globals["cons"]
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      nat.tm.isNil or nat.tm.kind != tR or nilCtor.tm.isNil or
      consCtor.tm.isNil or not nilCtor.isDataConstructor or
      not consCtor.isDataConstructor:
    raise newException(ValueError,
      "runtimeVector requires a declared data family and its constructors")
  let familyId = family.tm.refId
  let natId = nat.tm.refId
  let natConstructors = canonicalNatConstructorIds(globals)
  if not natConstructors.valid:
    raise newException(ValueError,
      "runtimeVector requires canonical zero and suc Nat constructors")
  proc appArgs(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = appArgs(term.fn)
      result.add(term.arg)
  proc isVar(term: Term, index: int): bool =
    not term.isNil and term.kind == tV and term.idx == index
  proc isRef(term: Term, refId: int): bool =
    not term.isNil and term.kind == tR and term.refId == refId
  proc isFamilyApp(term: Term, argCount: int): bool =
    let args = appArgs(term)
    not term.isNil and term.kind == tApp and
      opaqueTypeHeadId(term) == familyId and
      args.len == argCount
  let nilTy = nilCtor.ty
  let consTy = consCtor.ty
  if family.ty.isNil or family.ty.kind != tPi or
      family.ty.dom.kind != tType or family.ty.scope.bdy.isNil or
      family.ty.scope.bdy.kind != tPi or
      opaqueTypeHeadId(family.ty.scope.bdy.dom) != natId or
      family.ty.scope.bdy.scope.bdy.kind != tType:
    raise newException(ValueError,
      "runtimeVector family must have shape Type -> Nat -> Type")
  if nilTy.isNil or nilTy.kind != tPi or nilTy.dom.kind != tType or
      nilTy.impl or nilTy.qty == q0 or
      not isFamilyApp(nilTy.scope.bdy, 2) or
      not isVar(appArgs(nilTy.scope.bdy)[0], 0) or
      not isRef(appArgs(nilTy.scope.bdy)[1],
        natConstructors.zeroId):
    raise newException(ValueError,
      "runtimeVector nil constructor must take a type and return " & familyName)
  if consTy.isNil or consTy.kind != tPi or consTy.dom.kind != tType or
      consTy.impl or consTy.qty == q0:
    raise newException(ValueError,
      "runtimeVector cons constructor must take a type parameter")
  let lengthBinder = consTy.scope.bdy
  if lengthBinder.isNil or lengthBinder.kind != tPi or lengthBinder.impl or
      lengthBinder.qty == q0 or
      opaqueTypeHeadId(lengthBinder.dom) != natId:
    raise newException(ValueError,
      "runtimeVector cons must take a Nat tail length")
  let elementBinder = lengthBinder.scope.bdy
  if elementBinder.isNil or elementBinder.kind != tPi or elementBinder.impl or
      elementBinder.qty == q0 or not isVar(elementBinder.dom, 1):
    raise newException(ValueError,
      "runtimeVector cons must take an element")
  let tailBinder = elementBinder.scope.bdy
  if tailBinder.isNil or tailBinder.kind != tPi or tailBinder.impl or
      tailBinder.qty == q0 or not isFamilyApp(tailBinder.dom, 2) or
      not isVar(appArgs(tailBinder.dom)[0], 2) or
      not isVar(appArgs(tailBinder.dom)[1], 1) or
      not isFamilyApp(tailBinder.scope.bdy, 2) or
      not isVar(appArgs(tailBinder.scope.bdy)[0], 3):
    raise newException(ValueError,
      "runtimeVector cons must take a tail and return " & familyName)

proc validateHostListCodec*(globals: Globals, familyName: string) =
  ## Accept the standard unindexed List family with nil and cons constructors.
  if familyName notin globals or "nil" notin globals or "cons" notin globals:
    raise newException(ValueError,
      "runtimeList requires the family, nil, and cons declarations")
  let family = globals[familyName]
  let nilCtor = globals["nil"]
  let consCtor = globals["cons"]
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      nilCtor.tm.isNil or consCtor.tm.isNil or
      not nilCtor.isDataConstructor or not consCtor.isDataConstructor:
    raise newException(ValueError,
      "runtimeList requires a declared data family and its constructors")
  let familyId = family.tm.refId
  proc appArgs(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = appArgs(term.fn)
      result.add(term.arg)
  proc isVar(term: Term, index: int): bool =
    not term.isNil and term.kind == tV and term.idx == index
  proc isFamilyApp(term: Term): bool =
    let args = appArgs(term)
    not term.isNil and term.kind == tApp and
      opaqueTypeHeadId(term) == familyId and
      args.len == 1
  let familyTy = family.ty
  if familyTy.isNil or familyTy.kind != tPi or familyTy.dom.kind != tType or
      familyTy.scope.bdy.kind != tType:
    raise newException(ValueError,
      "runtimeList family must have shape Type -> Type")
  let nilTy = nilCtor.ty
  if nilTy.isNil or nilTy.kind != tPi or nilTy.dom.kind != tType or
      nilTy.impl or nilTy.qty == q0 or
      not isFamilyApp(nilTy.scope.bdy) or
      not isVar(appArgs(nilTy.scope.bdy)[0], 0):
    raise newException(ValueError,
      "runtimeList nil constructor must take a type and return " & familyName)
  let consTy = consCtor.ty
  if consTy.isNil or consTy.kind != tPi or consTy.dom.kind != tType or
      consTy.impl or consTy.qty == q0:
    raise newException(ValueError,
      "runtimeList cons constructor must take a type parameter")
  let elementBinder = consTy.scope.bdy
  if elementBinder.isNil or elementBinder.kind != tPi or elementBinder.impl or
      elementBinder.qty == q0 or not isVar(elementBinder.dom, 0):
    raise newException(ValueError,
      "runtimeList cons constructor must take an element")
  let tailBinder = elementBinder.scope.bdy
  if tailBinder.isNil or tailBinder.kind != tPi or tailBinder.impl or
      tailBinder.qty == q0 or not isFamilyApp(tailBinder.dom) or
      not isVar(appArgs(tailBinder.dom)[0], 1) or
      not isFamilyApp(tailBinder.scope.bdy) or
      not isVar(appArgs(tailBinder.scope.bdy)[0], 2):
    raise newException(ValueError,
      "runtimeList cons must take a tail and return " & familyName)

proc validateHostOptionCodec*(globals: Globals, familyName: string) =
  ## Accept the canonical unary Option family with none and some constructors.
  if familyName notin globals or "none" notin globals or "some" notin globals:
    raise newException(ValueError,
      "runtimeOption requires the family, none, and some declarations")
  let family = globals[familyName]
  let noneCtor = globals["none"]
  let someCtor = globals["some"]
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      noneCtor.tm.isNil or someCtor.tm.isNil or
      not noneCtor.isDataConstructor or not someCtor.isDataConstructor or
      family.ty.isNil or family.ty.kind != tPi or
      family.ty.dom.isNil or family.ty.dom.kind != tType or
      family.ty.scope.bdy.isNil or family.ty.scope.bdy.kind != tType:
    raise newException(ValueError,
      "runtimeOption requires a Type -> Type family and its constructors")
  let familyId = family.tm.refId
  proc appArgs(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = appArgs(term.fn)
      result.add(term.arg)
  proc isVar(term: Term, index: int): bool =
    not term.isNil and term.kind == tV and term.idx == index
  proc isFamilyApp(term: Term, index: int): bool =
    if term.isNil or term.kind != tApp or opaqueTypeHeadId(term) != familyId:
      return false
    let args = appArgs(term)
    args.len == 1 and isVar(args[0], index)
  let noneTy = noneCtor.ty
  let someTy = someCtor.ty
  if noneTy.isNil or noneTy.kind != tPi or noneTy.dom.isNil or
      noneTy.dom.kind != tType or
      noneTy.impl or noneTy.qty == q0 or
      not isFamilyApp(noneTy.scope.bdy, 0):
    raise newException(ValueError,
      "runtimeOption none must take a type and return " & familyName)
  if someTy.isNil or someTy.kind != tPi or someTy.dom.isNil or
      someTy.dom.kind != tType or
      someTy.impl or someTy.qty == q0:
    raise newException(ValueError,
      "runtimeOption some must take a type parameter")
  let valueBinder = someTy.scope.bdy
  if valueBinder.isNil or valueBinder.kind != tPi or valueBinder.dom.isNil or
      valueBinder.dom.kind != tV or
      valueBinder.dom.idx != 0 or valueBinder.impl or valueBinder.qty == q0 or
      not isFamilyApp(valueBinder.scope.bdy, 1):
    raise newException(ValueError,
      "runtimeOption some must take a value and return " & familyName)

proc natIndexSucc*(n: int): int =
  if n < 0 or n == high(int):
    raise newException(ValueError, "Nat index is outside Nim int range")
  n + 1

proc natIndexAdd*(a, b: int): int =
  if a < 0 or b < 0 or b > high(int) - a:
    raise newException(ValueError, "Nat index addition is outside Nim int range")
  a + b

proc natIndexMul*(a, b: int): int =
  if a < 0 or b < 0 or (a != 0 and b > high(int) div a):
    raise newException(ValueError, "Nat index multiplication is outside Nim int range")
  a * b

proc natIndexMin*(a, b: int): int =
  ## Checked `natMin` for descriptor/boundary index evaluation (#867).
  if a < 0 or b < 0:
    raise newException(ValueError, "Nat index is outside Nim int range")
  min(a, b)

proc boolIndexNot*(b: int): int =
  ## Checked Bool negation over the canonical 0/1 index carrier
  ## (#867): a noncanonical value cannot become a node index.
  if b notin {0, 1}:
    raise newException(ValueError,
      "Bool index is not the canonical 0/1 carrier")
  1 - b

proc boolIndexCanonical*(b: int): int =
  ## Enforce the canonical 0/1 carrier on a Bool index value
  ## (#867): a Bool-result defined-function index evaluates through
  ## the callee's compiled proc, whose result is canonical by
  ## construction for checked code -- this is the boundary
  ## re-proof, mirroring `natIndexAdd(call, 0)` for Nat results.
  if b notin {0, 1}:
    raise newException(ValueError,
      "Bool index is not the canonical 0/1 carrier")
  b

proc definedIndexCallArgCode*(nativeBool, argIsBool: bool,
    argCode: NimNode): NimNode =
  ## One defined-function index argument (#867): descriptor and
  ## signature index expressions evaluate Bool subexpressions to
  ## the canonical int carrier, while the callee's compiled repr
  ## proc takes the block's Bool representation -- native `bool`
  ## under a `runtimeType(Bool, bool)` mapping, canonical int
  ## otherwise. Convert at the call, enforcing canonicality either
  ## way so a noncanonical host value cannot enter the callee.
  if not argIsBool:
    return argCode
  let checked = newCall(bindSym"boolIndexCanonical", argCode)
  if nativeBool:
    newTree(nnkInfix, ident"!=", checked, newLit(0))
  else:
    checked

proc definedIndexCallResultCode*(nativeBool, resultIsBool: bool,
    call: NimNode, resultIsPayload = false): NimNode =
  ## A defined-function index call's result (#867) back to the int
  ## index carrier: native Bool through `ord`, Bool-as-int through
  ## the canonicality check, Nat through the nonnegativity check.
  ## A payload-typed result (#581, compound payload argument)
  ## keeps its carrier unchanged for the outer callee.
  if resultIsPayload:
    call
  elif resultIsBool:
    if nativeBool:
      newCall(ident"ord", call)
    else:
      newCall(bindSym"boolIndexCanonical", call)
  else:
    newCall(bindSym"natIndexAdd", call, newLit(0))

proc descriptorConstructorCode*(expr: RuntimeNatIndexExpr,
    argCodes: seq[NimNode], nativeBool: bool): NimNode =
  ## Build the host carrier of a descriptor constructor
  ## application (#581 Gate 3) from its evaluated value
  ## arguments: List/Vec `cons` prepends to the tail carrier,
  ## `nil` is the typed empty seq, Option `some`/`none` use the
  ## std/options carrier. A Bool element converts from the
  ## canonical int carrier to the site's Bool representation,
  ## exactly as a defined-function Bool argument does; a payload
  ## element passes its carrier unchanged. Returns nil for an
  ## unrecorded shape so the caller fails closed.
  proc elemCode(code: NimNode): NimNode =
    definedIndexCallArgCode(nativeBool, expr.ctorElemIsBool, code)
  case expr.ctorFamilyName
  of "List", "Vec":
    case expr.ctorName
    of "cons":
      if argCodes.len != 2: return nil
      newTree(nnkInfix, ident"&",
        newTree(nnkPrefix, ident"@", newTree(nnkBracket,
          elemCode(argCodes[0]))),
        argCodes[1])
    of "nil":
      if argCodes.len != 0: return nil
      if expr.ctorElemIsPayload:
        # Element carrier type is not recorded; an untyped empty
        # seq infers from the callee/fold context.
        newTree(nnkPrefix, ident"@", newTree(nnkBracket))
      elif expr.ctorElemIsBool:
        newCall(newTree(nnkBracketExpr, ident"newSeq",
          if nativeBool: ident"bool" else: ident"int"))
      else:
        newCall(newTree(nnkBracketExpr, ident"newSeq", ident"int"))
    else: nil
  of "Option":
    case expr.ctorName
    of "some":
      if argCodes.len != 1: return nil
      newCall(ident"some", elemCode(argCodes[0]))
    of "none":
      if argCodes.len != 0 or expr.ctorElemIsPayload: return nil
      newCall(ident"none",
        if expr.ctorElemIsBool and nativeBool: ident"bool"
        else: ident"int")
    else: nil
  else: nil

proc natIndexCond*(condition, thenIndex, elseIndex: int): int =
  ## Checked conditional index evaluation (#867): the condition must
  ## be the canonical Bool carrier; both branches are already
  ## evaluated index values (descriptor evaluation is total).
  if condition notin {0, 1}:
    raise newException(ValueError,
      "Bool index condition is not the canonical 0/1 carrier")
  if condition == 1: thenIndex else: elseIndex

proc seqToVecValue*[T](items: seq[T], expectedLength: int, globals: Globals,
    familyName: string,
    encode: proc(item: T, globals: Globals): Value,
    elementType: Value = nil): Value =
  if expectedLength < 0:
    raise newException(ValueError, "Vec length cannot be negative")
  if items.len != expectedLength:
    raise newException(ValueError,
      "runtime Vec length mismatch: expected " & $expectedLength &
      ", got " & $items.len)
  validateHostVectorCodec(globals, familyName)
  let representedType = if elementType.isNil: vType(0) else: elementType
  result = callRuntimeValue(eval(globals["nil"].tm, @[]), @[representedType])
  for i in countdown(items.high, 0):
    let encodedItem = encode(items[i], globals)
    let tailLength = natToValue(items.high - i, globals)
    result = callRuntimeValue(eval(globals["cons"].tm, @[]),
      @[representedType, tailLength, encodedItem, result])

proc vecValueToSeq*[T](value: Value, expectedLength: int, globals: Globals,
    familyName: string,
    decode: proc(value: Value, globals: Globals): T): seq[T] =
  if expectedLength < 0:
    raise newException(ValueError, "Vec length cannot be negative")
  validateHostVectorCodec(globals, familyName)
  result = newSeqOfCap[T](expectedLength)
  let nilId = globals["nil"].tm.refId
  let consId = globals["cons"].tm.refId
  var current = value
  for i in 0 ..< expectedLength:
    if current.whnfKind != wRef or current.whnfRefId != consId or
        current.whnfSpineLen != 4:
      raise newException(ValueError,
        "runtime value is not a Vec of the declared length")
    for argIndex in 0 ..< current.whnfSpineLen:
      if current.whnfSpineKind(argIndex) != eApp:
        raise newException(ValueError,
          "runtime Vec constructor has an invalid spine")
    let expectedTailLength = expectedLength - i - 1
    if valueToNat(current.whnfSpineArg(1), globals) != expectedTailLength:
      raise newException(ValueError,
        "runtime Vec tail index does not match its spine")
    result.add(decode(current.whnfSpineArg(2), globals))
    current = current.whnfSpineArg(3)
  if current.whnfKind != wRef or current.whnfRefId != nilId or
      current.whnfSpineLen != 1 or current.whnfSpineKind(0) != eApp:
    raise newException(ValueError,
      "runtime value is not a Vec of the declared length")

proc seqToListValue*[T](items: seq[T], globals: Globals,
    familyName: string,
    encode: proc(item: T, globals: Globals): Value,
    elementType: Value = nil): Value =
  validateHostListCodec(globals, familyName)
  let representedType = if elementType.isNil: vType(0) else: elementType
  result = callRuntimeValue(eval(globals["nil"].tm, @[]), @[representedType])
  for i in countdown(items.high, 0):
    let encodedItem = encode(items[i], globals)
    result = callRuntimeValue(eval(globals["cons"].tm, @[]),
      @[representedType, encodedItem, result])

proc listValueToSeq*[T](value: Value, globals: Globals,
    familyName: string,
    decode: proc(value: Value, globals: Globals): T): seq[T] =
  validateHostListCodec(globals, familyName)
  let nilId = globals["nil"].tm.refId
  let consId = globals["cons"].tm.refId
  var current = value
  while true:
    if current.whnfKind != wRef:
      raise newException(ValueError, "runtime value is not a List")
    if current.whnfRefId == nilId:
      if current.whnfSpineLen != 1 or current.whnfSpineKind(0) != eApp:
        raise newException(ValueError, "runtime List nil constructor has invalid spine")
      return
    if current.whnfRefId != consId or current.whnfSpineLen != 3:
      raise newException(ValueError, "runtime value is not a List")
    for argIndex in 0 ..< current.whnfSpineLen:
      if current.whnfSpineKind(argIndex) != eApp:
        raise newException(ValueError,
          "runtime List constructor has an invalid spine")
    result.add(decode(current.whnfSpineArg(1), globals))
    current = current.whnfSpineArg(2)

proc optionToValue*[T](hostValue: Option[T], globals: Globals,
    familyName: string,
    encode: proc(item: T, globals: Globals): Value,
    elementType: Value = nil): Value =
  validateHostOptionCodec(globals, familyName)
  let representedType = if elementType.isNil: vType(0) else: elementType
  if hostValue.isSome:
    let encoded = encode(hostValue.get, globals)
    return callRuntimeValue(eval(globals["some"].tm, @[]),
      @[representedType, encoded])
  callRuntimeValue(eval(globals["none"].tm, @[]), @[representedType])

proc valueToOption*[T](value: Value, globals: Globals,
    familyName: string,
    decode: proc(value: Value, globals: Globals): T): Option[T] =
  validateHostOptionCodec(globals, familyName)
  if value.whnfKind != wRef:
    raise newException(ValueError, "runtime value is not an Option")
  let noneId = globals["none"].tm.refId
  let someId = globals["some"].tm.refId
  if value.whnfRefId == noneId:
    if value.whnfSpineLen != 1 or value.whnfSpineKind(0) != eApp:
      raise newException(ValueError,
        "runtime Option none constructor has invalid spine")
    return none(T)
  if value.whnfRefId != someId or value.whnfSpineLen != 2 or
      value.whnfSpineKind(0) != eApp or value.whnfSpineKind(1) != eApp:
    raise newException(ValueError, "runtime value is not an Option")
  some(decode(value.whnfSpineArg(1), globals))

proc validateHostMappedNaryType*(globals: Globals, postulateName: string,
                                 typeNames: openArray[string]) =
  ## Validate `A1 -> ... -> An -> R` against the explicitly named Eponym
  ## type heads used by a typed arbitrary-arity Nim adapter.
  if typeNames.len < 2:
    raise newException(ValueError,
      "typed n-ary adapter needs at least one argument and a result type")
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  var expectedIds: seq[int] = @[]
  for typeName in typeNames:
    if typeName notin globals or globals[typeName].tm.isNil or
        globals[typeName].tm.kind != tR:
      raise newException(ValueError,
        "typed n-ary adapter type is not a declared Eponym type: " & typeName)
    expectedIds.add(globals[typeName].tm.refId)
  var current = stripLeadingIndexBinders(globals, entry.ty, typeNames.len - 1)
  for i in 0 ..< typeNames.len - 1:
    if current.isNil or current.kind != tPi or current.impl or
        current.qty == q0 or opaqueTypeHeadId(current.dom) != expectedIds[i]:
      raise newException(ValueError,
        "typed n-ary adapter requires postulate '" & postulateName &
        "' to have type " & typeNames.join(" -> "))
    current = current.scope.bdy
  if current.isNil or opaqueTypeHeadId(current) != expectedIds[^1]:
    raise newException(ValueError,
      "typed n-ary adapter requires postulate '" & postulateName &
      "' to have type " & typeNames.join(" -> "))

proc validateHostValueNaryType*(globals: Globals,
                                postulateName: string): int =
  ## Validate the deliberately low-level Value adapter target and return its
  ## curried arity. The adapter receives raw Values and is responsible for
  ## honoring every domain and result in the checked postulate type.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  var current = entry.ty
  while not current.isNil and current.kind == tPi:
    if current.impl or current.qty == q0:
      raise newException(ValueError,
        "raw Value adapter requires runtime-visible Pi binders for '" &
        postulateName & "'")
    inc result
    current = current.scope.bdy
  if result == 0:
    raise newException(ValueError,
      "raw Value adapter requires a postulate with at least one argument: " &
      postulateName)

proc validateHostIntUnaryType*(globals: Globals, postulateName: string) =
  ## Require an Eponym postulate with the exact runtime shape `Int -> Int`.
  ## Used at macro expansion and again at runtime before binding.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  if "Int" notin globals:
    raise newException(ValueError,
      "cannot bind Int adapter without an Eponym Int declaration")
  let intId = globals["Int"].tm.refId
  let ty = stripLeadingIndexBinders(globals, entry.ty, 1)
  if ty.kind != tPi or ty.impl or ty.qty == q0 or ty.dom.kind != tR or
      ty.dom.refId != intId or ty.scope.bdy.kind != tR or
      ty.scope.bdy.refId != intId:
    raise newException(ValueError,
      "Nim proc(int): int requires Eponym postulate '" & postulateName &
      "' to have type Int -> Int")

proc validateHostIntToNatType*(globals: Globals, postulateName: string) =
  ## Require the exact primitive conversion contract `Int -> Nat`.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  if "Int" notin globals or "Nat" notin globals:
    raise newException(ValueError,
      "Int -> Nat adapter requires Eponym Int and Nat declarations")
  let ty = stripLeadingIndexBinders(globals, entry.ty, 1)
  let intType = globals["Int"].tm
  let natType = globals["Nat"].tm
  if ty.isNil or intType.isNil or natType.isNil or
      intType.kind != tR or natType.kind != tR:
    raise newException(ValueError,
      "Int -> Nat adapter requires checked Int and Nat type declarations")
  if ty.kind != tPi or ty.impl or ty.qty == q0 or ty.dom.kind != tR or
      ty.dom.refId != intType.refId or ty.scope.bdy.kind != tR or
      ty.scope.bdy.refId != natType.refId:
    raise newException(ValueError,
      "Nim proc(int): int requires Eponym postulate '" & postulateName &
      "' to have type Int -> Nat")

proc opaqueTypeName(globals: Globals, typeId: int,
                    postulateName: string): string
proc opaqueTypeId(globals: Globals, typeName, postulateName: string): int

proc validateHostOpaqueUnaryType*(globals: Globals,
                                  postulateName: string): string =
  ## Validate a first-order `T -> T` contract over an opaque Eponym type or
  ## indexed type family. Returns its name for an explicit Nim mapping.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let ty = stripLeadingIndexBinders(globals, entry.ty, 1)
  let domainId = if ty.kind == tPi: opaqueTypeHeadId(ty.dom) else: -1
  let resultId = if ty.kind == tPi: opaqueTypeHeadId(ty.scope.bdy) else: -1
  if ty.kind != tPi or ty.impl or ty.qty == q0 or domainId < 0 or
      domainId != resultId:
    raise newException(ValueError,
      "opaque unary adapter requires postulate '" & postulateName &
      "' to have type Opaque -> Opaque")
  opaqueTypeName(globals, domainId, postulateName)

proc validateHostOpaqueNullaryType*(globals: Globals, postulateName,
                                    resultTypeName: string): int =
  ## Validate a type-indexed nullary constructor such as
  ## `Pi(n: Nat, Expr[n])`, whose index is erased at the host boundary.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let ty = stripLeadingIndexBinders(globals, entry.ty, 0)
  result = countSpineBinders(entry.ty) - countSpineBinders(ty)
  let resultId = opaqueTypeHeadId(ty)
  let expectedId = opaqueTypeId(globals, resultTypeName, postulateName)
  if resultId < 0 or resultId != expectedId:
    raise newException(ValueError,
      "opaque nullary adapter requires postulate '" & postulateName &
      "' to return " & resultTypeName & " after erased indices")

proc validateHostOpaqueMapUnaryType*(globals: Globals, postulateName,
                                     argTypeName, resultTypeName: string) =
  ## Validate a unary opaque contract `A -> B`, where the Nim representations
  ## may differ (for example, a handle mapped to a Future result).
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let argId = opaqueTypeId(globals, argTypeName, postulateName)
  let resultId = opaqueTypeId(globals, resultTypeName, postulateName)
  let ty = stripLeadingIndexBinders(globals, entry.ty, 1)
  if ty.kind != tPi or ty.impl or ty.qty == q0 or
      opaqueTypeHeadId(ty.dom) != argId or
      opaqueTypeHeadId(ty.scope.bdy) != resultId:
    raise newException(ValueError,
      "opaque unary adapter requires postulate '" & postulateName &
      "' to have type " & argTypeName & " -> " & resultTypeName)

proc validateHostOpaqueType*(globals: Globals, typeName: string) =
  ## Ensure an explicit runtimeType mapping refers to an opaque postulated
  ## type or type family, not an Eponym data type whose structure can compute.
  if typeName notin globals:
    raise newException(ValueError,
      "opaque runtime type '" & typeName & "' is not declared")
  let entry = globals[typeName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn or
      entry.ty.isNil:
    raise newException(ValueError,
      "opaque runtime type mapping '" & typeName &
      "' must name a postulated type or type family")
  var terminalType = entry.ty
  while terminalType.kind == tPi:
    terminalType = terminalType.scope.bdy
  if terminalType.kind != tType:
    raise newException(ValueError,
      "opaque runtime type mapping '" & typeName &
      "' must name a postulated type or type family")

proc validateHostRuntimeCodecType*(globals: Globals, typeName: string) =
  ## A user codec may describe any named Eponym type or family, including
  ## transparent data whose constructors the adapter translates itself,
  ## and record types (their checked type is the Sigma, issue #402).
  if typeName notin globals:
    raise newException(ValueError,
      "runtime codec type '" & typeName & "' is not declared")
  let entry = globals[typeName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.ty.isNil:
    raise newException(ValueError,
      "runtime codec mapping '" & typeName & "' must name an Eponym type")
  var terminalType = entry.ty
  while not terminalType.isNil and terminalType.kind == tPi:
    terminalType = terminalType.scope.bdy
  if terminalType.isNil or terminalType.kind notin {tType, tSi}:
    raise newException(ValueError,
      "runtime codec mapping '" & typeName & "' must name an Eponym type")

proc opaqueTypeHeadId(ty: Term): int =
  case ty.kind
  of tR: ty.refId
  of tApp: opaqueTypeHeadId(ty.fn)
  else: -1

proc opaqueTypeName(globals: Globals, typeId: int,
                    postulateName: string): string =
  for typeName, typeEntry in globals.pairs:
    if not typeEntry.tm.isNil and typeEntry.tm.kind == tR and
        typeEntry.tm.refId == typeId:
      try:
        validateHostOpaqueType(globals, typeName)
        return typeName
      except ValueError:
        discard
  raise newException(ValueError,
    "opaque adapter type for postulate '" & postulateName &
    "' must be a named postulated type or type family")

proc validateHostOpaqueNatUnaryType*(globals: Globals, postulateName,
                                     opaqueType: string) =
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let opaqueId = opaqueTypeId(globals, opaqueType, postulateName)
  let natId = if "Nat" in globals: globals["Nat"].tm.refId else: -1
  let ty = stripLeadingIndexBinders(globals, entry.ty, 1)
  if ty.kind != tPi or ty.impl or ty.qty == q0 or
      opaqueTypeHeadId(ty.dom) != opaqueId or
      ty.scope.bdy.kind != tR or ty.scope.bdy.refId != natId:
    raise newException(ValueError,
      "opaque Nat adapter requires postulate '" & postulateName & "' to have type " &
      opaqueType & " -> Nat")

proc validateHostNatOpaqueBinaryType*(globals: Globals, postulateName,
                                      opaqueArgType, opaqueResultType: string) =
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let argId = opaqueTypeId(globals, opaqueArgType, postulateName)
  let resultId = opaqueTypeId(globals, opaqueResultType, postulateName)
  let natId = if "Nat" in globals: globals["Nat"].tm.refId else: -1
  let outer = stripLeadingIndexBinders(globals, entry.ty, 2)
  let inner = if outer.kind == tPi: outer.scope.bdy else: nil
  if outer.kind != tPi or outer.impl or outer.qty == q0 or
      outer.dom.kind != tR or outer.dom.refId != natId or inner.isNil or
      inner.kind != tPi or inner.impl or inner.qty == q0 or
      opaqueTypeHeadId(inner.dom) != argId or
      opaqueTypeHeadId(inner.scope.bdy) != resultId:
    raise newException(ValueError,
      "Nat/opaque adapter requires postulate '" & postulateName &
      "' to have type Nat -> " & opaqueArgType & " -> " & opaqueResultType)

proc bindHostOpaqueNatUnary*[T](bindings: var RuntimeBindings,
                                globals: Globals, postulateName,
                                opaqueType: string,
                                implementation: proc(x: T): int) =
  validateHostOpaqueNatUnaryType(globals, postulateName, opaqueType)
  bindHostValue(bindings, globals, postulateName,
                hostOpaqueNatUnary[T](implementation))

proc bindHostNatOpaqueBinary*[T](bindings: var RuntimeBindings,
                                 globals: Globals, postulateName,
                                 opaqueArgType, opaqueResultType: string,
                                 implementation: proc(n: int, x: T): T) =
  validateHostNatOpaqueBinaryType(globals, postulateName, opaqueArgType,
                                  opaqueResultType)
  bindHostValue(bindings, globals, postulateName,
                hostNatOpaqueBinary[T](globals, implementation))

proc bindHostNatOpaqueMapBinary*[A, B](bindings: var RuntimeBindings,
    globals: Globals, postulateName, opaqueArgType, opaqueResultType: string,
    implementation: proc(n: int, x: A): B) =
  ## Bind `Nat -> A -> B` where A and B use distinct Nim representations.
  validateHostNatOpaqueBinaryType(globals, postulateName, opaqueArgType,
                                  opaqueResultType)
  bindHostValue(bindings, globals, postulateName,
                hostNatOpaqueMapBinary[A, B](globals, implementation))

proc opaqueTypeId(globals: Globals, typeName, postulateName: string): int =
  validateHostOpaqueType(globals, typeName)
  let entry = globals[typeName]
  entry.tm.refId

proc validateHostOpaqueBinaryType*(globals: Globals, postulateName,
                                   firstTypeName, secondTypeName,
                                   resultTypeName: string) =
  ## Validate a curried opaque contract `A -> B -> C`; every Eponym type to
  ## Nim type mapping is named explicitly by the caller.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let firstId = opaqueTypeId(globals, firstTypeName, postulateName)
  let secondId = opaqueTypeId(globals, secondTypeName, postulateName)
  let resultId = opaqueTypeId(globals, resultTypeName, postulateName)
  let outer = stripLeadingIndexBinders(globals, entry.ty, 2)
  if outer.kind != tPi or outer.impl or outer.qty == q0 or
      opaqueTypeHeadId(outer.dom) != firstId:
    raise newException(ValueError,
      "opaque binary adapter requires postulate '" & postulateName &
      "' to have the declared first argument type '" & firstTypeName & "'")
  let inner = outer.scope.bdy
  if inner.kind != tPi or inner.impl or inner.qty == q0 or
      opaqueTypeHeadId(inner.dom) != secondId or
      opaqueTypeHeadId(inner.scope.bdy) != resultId:
    raise newException(ValueError,
      "opaque binary adapter requires postulate '" & postulateName &
      "' to have type " & firstTypeName & " -> " & secondTypeName & " -> " &
      resultTypeName)

proc validateHostOpaqueTernaryType*(globals: Globals, postulateName,
                                   firstTypeName, secondTypeName,
                                   thirdTypeName, resultTypeName: string) =
  ## Validate a curried opaque contract `A -> B -> C -> D`.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let firstId = opaqueTypeId(globals, firstTypeName, postulateName)
  let secondId = opaqueTypeId(globals, secondTypeName, postulateName)
  let thirdId = opaqueTypeId(globals, thirdTypeName, postulateName)
  let resultId = opaqueTypeId(globals, resultTypeName, postulateName)
  let outer = stripLeadingIndexBinders(globals, entry.ty, 3)
  let middle = if outer.kind == tPi: outer.scope.bdy else: nil
  let inner = if not middle.isNil and middle.kind == tPi:
    middle.scope.bdy
  else: nil
  if outer.kind != tPi or outer.impl or outer.qty == q0 or
      opaqueTypeHeadId(outer.dom) != firstId or middle.isNil or
      middle.kind != tPi or middle.impl or middle.qty == q0 or
      opaqueTypeHeadId(middle.dom) != secondId or inner.isNil or
      inner.kind != tPi or inner.impl or inner.qty == q0 or
      opaqueTypeHeadId(inner.dom) != thirdId or
      opaqueTypeHeadId(inner.scope.bdy) != resultId:
    raise newException(ValueError,
      "opaque ternary adapter requires postulate '" & postulateName &
      "' to have type " & firstTypeName & " -> " & secondTypeName & " -> " &
      thirdTypeName & " -> " & resultTypeName)

proc validateHostOpaqueQuaternaryType*(globals: Globals, postulateName,
    firstTypeName, secondTypeName, thirdTypeName, fourthTypeName,
    resultTypeName: string) =
  ## Validate a curried opaque contract `A -> B -> C -> D -> E`.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let ids = [opaqueTypeId(globals, firstTypeName, postulateName),
    opaqueTypeId(globals, secondTypeName, postulateName),
    opaqueTypeId(globals, thirdTypeName, postulateName),
    opaqueTypeId(globals, fourthTypeName, postulateName),
    opaqueTypeId(globals, resultTypeName, postulateName)]
  var current = stripLeadingIndexBinders(globals, entry.ty, 4)
  for i in 0 ..< 4:
    if current.isNil or current.kind != tPi or current.impl or
        current.qty == q0 or opaqueTypeHeadId(current.dom) != ids[i]:
      raise newException(ValueError,
        "opaque quaternary adapter requires postulate '" & postulateName &
        "' to have type " & firstTypeName & " -> " & secondTypeName &
        " -> " & thirdTypeName & " -> " & fourthTypeName & " -> " &
        resultTypeName)
    current = current.scope.bdy
  if current.isNil or opaqueTypeHeadId(current) != ids[4]:
    raise newException(ValueError,
      "opaque quaternary adapter requires postulate '" & postulateName &
      "' to have type " & firstTypeName & " -> " & secondTypeName & " -> " &
      thirdTypeName & " -> " & fourthTypeName & " -> " & resultTypeName)

proc validateHostOpaqueQuinaryType*(globals: Globals, postulateName,
    firstTypeName, secondTypeName, thirdTypeName, fourthTypeName,
    fifthTypeName, resultTypeName: string) =
  ## Validate a curried opaque contract `A -> B -> C -> D -> E -> F`.
  if postulateName notin globals:
    raise newException(ValueError, "postulate not found: " & postulateName)
  let entry = globals[postulateName]
  if entry.tm.isNil or entry.tm.kind != tR or entry.tm.refIsDefn:
    raise newException(ValueError,
      "runtime binding target is not a postulate: " & postulateName)
  let names = [firstTypeName, secondTypeName, thirdTypeName,
               fourthTypeName, fifthTypeName, resultTypeName]
  var ids: array[6, int]
  for i, typeName in names:
    ids[i] = opaqueTypeId(globals, typeName, postulateName)
  var current = stripLeadingIndexBinders(globals, entry.ty, 5)
  for i in 0 ..< 5:
    if current.isNil or current.kind != tPi or current.impl or
        current.qty == q0 or opaqueTypeHeadId(current.dom) != ids[i]:
      raise newException(ValueError,
        "opaque quinary adapter requires postulate '" & postulateName &
        "' to have type " & names.join(" -> "))
    current = current.scope.bdy
  if current.isNil or opaqueTypeHeadId(current) != ids[5]:
    raise newException(ValueError,
      "opaque quinary adapter requires postulate '" & postulateName &
      "' to have type " & names.join(" -> "))

proc bindHostOpaqueBinary*[A, B, C](bindings: var RuntimeBindings,
                                    globals: Globals, postulateName,
                                    firstTypeName, secondTypeName,
                                    resultTypeName: string,
                                    implementation: proc(x: A, y: B): C) =
  ## Bind Nim `proc(A, B): C` to the explicitly mapped Eponym contract
  ## `E1 -> E2 -> E3`. All payload representations and behavior are trusted.
  validateHostOpaqueBinaryType(globals, postulateName, firstTypeName,
                               secondTypeName, resultTypeName)
  bindHostValue(bindings, globals, postulateName,
                hostOpaqueBinary[A, B, C](implementation))

proc bindHostOpaqueTernary*[A, B, C, D](bindings: var RuntimeBindings,
    globals: Globals, postulateName, firstTypeName, secondTypeName,
    thirdTypeName, resultTypeName: string,
    implementation: proc(x: A, y: B, z: C): D) =
  ## Bind a Nim `proc(A, B, C): D` to the explicitly mapped Eponym contract
  ## `E1 -> E2 -> E3 -> E4`. Payload representations and behavior are trusted.
  validateHostOpaqueTernaryType(globals, postulateName, firstTypeName,
    secondTypeName, thirdTypeName, resultTypeName)
  bindHostValue(bindings, globals, postulateName,
                hostOpaqueTernary[A, B, C, D](implementation))

proc bindHostOpaqueQuaternary*[A, B, C, D, E](bindings: var RuntimeBindings,
    globals: Globals, postulateName, firstTypeName, secondTypeName,
    thirdTypeName, fourthTypeName, resultTypeName: string,
    implementation: proc(w: A, x: B, y: C, z: D): E) =
  ## Bind a Nim `proc(A, B, C, D): E` to a four-argument opaque contract.
  validateHostOpaqueQuaternaryType(globals, postulateName, firstTypeName,
    secondTypeName, thirdTypeName, fourthTypeName, resultTypeName)
  bindHostValue(bindings, globals, postulateName,
    hostOpaqueQuaternary[A, B, C, D, E](implementation))

proc bindHostOpaqueQuinary*[A, B, C, D, E, F](bindings: var RuntimeBindings,
    globals: Globals, postulateName, firstTypeName, secondTypeName,
    thirdTypeName, fourthTypeName, fifthTypeName, resultTypeName: string,
    implementation: proc(v: A, w: B, x: C, y: D, z: E): F) =
  ## Bind a Nim `proc(A, B, C, D, E): F` to a five-argument opaque contract.
  validateHostOpaqueQuinaryType(globals, postulateName, firstTypeName,
    secondTypeName, thirdTypeName, fourthTypeName, fifthTypeName,
    resultTypeName)
  bindHostValue(bindings, globals, postulateName,
    hostOpaqueQuinary[A, B, C, D, E, F](implementation))

proc bindHostOpaqueUnary*[T](bindings: var RuntimeBindings, globals: Globals,
                             postulateName, eponymTypeName: string,
                             implementation: proc(x: T): T) =
  ## Bind a Nim `proc(T): T` to an Eponym postulate `E -> E`, with the
  ## opaque mapping E = eponymTypeName made explicit at this boundary.
  let requiredType = validateHostOpaqueUnaryType(globals, postulateName)
  if requiredType != eponymTypeName:
    raise newException(ValueError,
      "postulate '" & postulateName & "' requires opaque Eponym type '" &
      requiredType & "', not '" & eponymTypeName & "'")
  bindHostValue(bindings, globals, postulateName,
                hostOpaqueUnary[T](implementation))

proc bindHostOpaqueNullary*[T](bindings: var RuntimeBindings, globals: Globals,
    postulateName, resultTypeName: string, implementation: proc(): T) =
  let indexArity = validateHostOpaqueNullaryType(globals, postulateName,
                                                  resultTypeName)
  bindHostValue(bindings, globals, postulateName,
    hostOpaqueIndexedNullary[T](indexArity, implementation))

proc bindHostOpaqueMapUnary*[A, B](bindings: var RuntimeBindings,
    globals: Globals, postulateName, argTypeName, resultTypeName: string,
    implementation: proc(x: A): B) =
  ## Bind a Nim `proc(A): B` to a mapped opaque Eponym contract `E1 -> E2`.
  validateHostOpaqueMapUnaryType(globals, postulateName, argTypeName,
                                 resultTypeName)
  bindHostValue(bindings, globals, postulateName,
                hostOpaqueMapUnary[A, B](implementation))

proc bindHostIntUnary*(bindings: var RuntimeBindings, globals: Globals,
                       postulateName: string,
                       implementation: proc(x: int): int) =
  ## Bind a Nim `proc(int): int` only to an Eponym postulate with the exact
  ## runtime shape `Int -> Int`. The implementation's behavior is trusted.
  validateHostIntUnaryType(globals, postulateName)
  bindHostValue(bindings, globals, postulateName, hostIntUnary(implementation))

proc bindHostIntToNat*(bindings: var RuntimeBindings, globals: Globals,
                       postulateName: string,
                       implementation: proc(x: int): int) =
  ## Bind a Nim int conversion to an Eponym `Int -> Nat` postulate.
  validateHostIntToNatType(globals, postulateName)
  bindHostValue(bindings, globals, postulateName,
    hostIntToNat(implementation, globals))

proc findDef*(defs: seq[ElabDef], name: string): ElabDef =
  for d in defs:
    if d.name == name:
      return d
  raise newException(ValueError, "proc not found: " & name)

proc intToValue*(n: int): Value =
  ## Convert Nim int to ETT primitive Int value.
  Value(syn: Term(kind: tInt, intVal: n),
        whnf: Whnf(kind: wInt, intVal: n))

proc runtimePairFirst*(value: Value): Value =
  if value.whnfKind != wPair:
    raise newException(ValueError, "runtime value is not a pair")
  value.whnfFst

proc runtimePairSecond*(value: Value): Value =
  if value.whnfKind != wPair:
    raise newException(ValueError, "runtime value is not a pair")
  value.whnfSnd

proc valueToInt*(v: Value): int =
  ## Convert ETT value to Nim int (must be wInt).
  let w = v.whnf
  if w.kind == wInt:
    return w.intVal
  # Force evaluation if it's not yet a wInt
  raise newException(ValueError, "value is not an Int")

proc unitToValue*(value: tuple[]): Value =
  ## Encode the Nim unit carrier (`tuple[]`, issue #864) as `unitv`.
  ## The carrier has exactly one value, so encoding cannot fail.
  discard value
  unitValue()

proc valueToUnit*(value: Value): tuple[] =
  ## Decode only the canonical `unitv`; any other value is rejected
  ## rather than silently discarded.
  if value.whnf.kind == wConst and value.whnf.c == cVoid:
    return ()
  raise newException(ValueError, "runtime value is not unitv")

proc boolToValue*(value: bool, globals: Globals): Value =
  ## Encode a Nim bool using the checked Bool constructors from this module.
  let constructorName = if value: "true" else: "false"
  if constructorName notin globals:
    raise newException(ValueError,
      "runtime Bool constructors are unavailable (import bool.ep)")
  eval(globals[constructorName].tm, @[])

proc valueToBool*(value: Value, globals: Globals): bool =
  ## Decode only the canonical `true` and `false` constructors.
  if "true" notin globals or "false" notin globals:
    raise newException(ValueError,
      "runtime Bool constructors are unavailable (import bool.ep)")
  let valueId = runtimeReferenceId(value)
  let trueId = globals["true"].tm.refId
  let falseId = globals["false"].tm.refId
  if valueId == trueId: return true
  if valueId == falseId: return false
  raise newException(ValueError, "runtime value is not a canonical Bool")

proc enumToValue*[T: enum](hostValue: T, globals: Globals,
                            constructors: openArray[string]): Value =
  ## Encode a Nim enum using same-named, nullary Eponym constructors.
  let constructorName = $hostValue
  if constructorName notin constructors or constructorName notin globals or
      not globals[constructorName].isDataConstructor:
    raise newException(ValueError,
      "Nim enum member '" & constructorName &
      "' has no matching Eponym data constructor")
  eval(globals[constructorName].tm, @[])

proc valueToEnum*[T: enum](value: Value, globals: Globals,
                           constructors: openArray[string]): T =
  ## Decode only the mapped nullary Eponym constructors.
  let valueId = runtimeReferenceId(value)
  for constructorName in constructors:
    if constructorName in globals and
        globals[constructorName].tm.refId == valueId and
        globals[constructorName].isDataConstructor:
      try:
        return parseEnum[T](constructorName)
      except ValueError:
        raise newException(ValueError,
          "Nim enum type has no member named '" & constructorName & "'")
  raise newException(ValueError,
    "runtime value is not one of the mapped Eponym constructors")

proc validateRuntimeValueType*(value, expectedType: Value,
                               globals: Globals)
proc validateRuntimeValueAgainstType*(value, expectedType: Value,
                                      globals: Globals)

type RuntimeVariant* = object
  ## Generic structural view of an Eponym data constructor application.
  ## Payloads stay as Values so callers can recursively decode only the fields
  ## they understand. Extraction checks constructor identity and spine shape;
  ## callers crossing an untrusted raw-Value boundary should also validate the
  ## value against its expected Eponym type.
  constructor*: string
  arguments*: seq[Value]

proc indexedFamilyIdentityTag*(familyKey: string): int =
  ## 64-bit FNV-1a over the family key. Evaluated at compile time
  ## for the `static[string]` key in generated code (see
  ## `indexedFamilyIdentity` below); the runtime form exists for
  ## the bridge-test identity setter.
  var hash = 14695981039346656037'u64
  for ch in familyKey:
    hash = (hash xor uint64(ord(ch))) * 1099511628211'u64
  cast[int](hash)

template indexedFamilyIdentity(familyKey: static[string]): int =
  const tag = indexedFamilyIdentityTag(familyKey)
  tag

type
  RuntimeEither*[A, B] = object
    ## Structural sum used by generated indexed-family layouts. The exact
    ## nested type is derived from constructor declaration order.
    case isA*: bool
    of true:
      a*: A
    of false:
      b*: B

  RuntimeIndexedFamily*[familyKey: static[string], Layout;
      maxChildren: static[int]] = ref object of RootObj
    ## Family-neutral direct representation. Constructor payloads use a
    ## structural nested sum-of-products `Layout`; recursive same-index
    ## children occupy a fixed-size array and retain their own indices.
    ## `familyIdentity` is a compile-time 64-bit FNV-1a hash of
    ## `familyKey` (source path + family name), stored as an int so
    ## boundary validation compares one word per node instead of
    ## memcmp-ing the long key string twice per node per walk
    ## (Gate 4 dispatch cost, #581). The hash is deterministic across
    ## separately compiled blocks and modules, like the string was.
    ## A collision would need a deliberately colliding family name;
    ## the threat model is `cast` forgery, which can forge the int
    ## as easily as the string.
    familyIdentity: int
    familyTag: int
    constructor: int
    index: int
    payload: Layout
    constructorNatArguments: seq[int]
    childExpectedIndices: array[maxChildren, int]
    childExpectedFamilies: array[maxChildren, int]
    children: array[maxChildren,
      RuntimeIndexedFamily[familyKey, Layout, maxChildren]]

proc initRuntimeIndexedFamily*[familyKey: static[string], Layout;
    maxChildren: static[int]](constructor, index: int, payload: Layout,
    children: varargs[RuntimeIndexedFamily[familyKey, Layout, maxChildren]]):
    RuntimeIndexedFamily[familyKey, Layout, maxChildren] =
  if constructor < 0 or index < 0 or children.len > maxChildren:
    raise newException(ValueError,
      "invalid generated indexed-family constructor or index")
  result = RuntimeIndexedFamily[familyKey, Layout, maxChildren](
    familyIdentity: indexedFamilyIdentity(familyKey), familyTag: 0, constructor: constructor, index: index,
    payload: payload, constructorNatArguments: @[index])
  for i, child in children:
    if child.isNil or child.familyIdentity != indexedFamilyIdentity(familyKey) or
        child.familyTag != 0 or child.index != index:
      raise newException(ValueError,
        "generated indexed-family recursive child has the wrong index")
    result.children[i] = child
    result.childExpectedIndices[i] = index
    result.childExpectedFamilies[i] = 0

proc initRuntimeIndexedFamilyWithChildIndices*[familyKey: static[string], Layout;
    maxChildren: static[int]](constructor, index: int, payload: Layout,
    natArguments: openArray[int],
    childIndices: openArray[int],
    children: varargs[RuntimeIndexedFamily[familyKey, Layout, maxChildren]]):
    RuntimeIndexedFamily[familyKey, Layout, maxChildren] =
  if constructor < 0 or index < 0 or children.len > maxChildren or
      children.len != childIndices.len:
    raise newException(ValueError,
      "invalid generated indexed-family constructor, index, or child indices")
  result = RuntimeIndexedFamily[familyKey, Layout, maxChildren](
    familyIdentity: indexedFamilyIdentity(familyKey), familyTag: 0, constructor: constructor, index: index,
    payload: payload, constructorNatArguments: @natArguments)
  for i, child in children:
    if child.isNil or child.familyIdentity != indexedFamilyIdentity(familyKey) or
        child.familyTag != 0 or child.index != childIndices[i] or
        childIndices[i] < 0:
      raise newException(ValueError,
        "generated indexed-family recursive child has the wrong index")
    result.children[i] = child
    result.childExpectedIndices[i] = childIndices[i]
    result.childExpectedFamilies[i] = 0

proc initRuntimeIndexedFamilyGroupNode*[familyKey: static[string], Layout;
    maxChildren: static[int]](familyTag, constructor, index: int,
    payload: Layout, natArguments, childFamilies,
    childIndices: openArray[int],
    children: varargs[RuntimeIndexedFamily[familyKey, Layout, maxChildren]]):
    RuntimeIndexedFamily[familyKey, Layout, maxChildren] =
  ## Constructor for a node in the shared representation of a mutual family
  ## group. Family tags are independent of the constructor's global tag.
  if familyTag < 0 or constructor < 0 or index < 0 or
      children.len > maxChildren or children.len != childFamilies.len or
      children.len != childIndices.len:
    raise newException(ValueError,
      "invalid generated indexed-family group node or child descriptors")
  result = RuntimeIndexedFamily[familyKey, Layout, maxChildren](
    familyIdentity: indexedFamilyIdentity(familyKey), familyTag: familyTag, constructor: constructor,
    index: index, payload: payload, constructorNatArguments: @natArguments)
  for i, child in children:
    if child.isNil or child.familyIdentity != indexedFamilyIdentity(familyKey) or
        child.familyTag != childFamilies[i] or child.index != childIndices[i] or
        childFamilies[i] < 0 or childIndices[i] < 0:
      raise newException(ValueError,
        "generated indexed-family group child has the wrong family or index")
    result.children[i] = child
    result.childExpectedFamilies[i] = childFamilies[i]
    result.childExpectedIndices[i] = childIndices[i]

# The node accessors and shallow validators below are `{.inline.}`:
# generated boundary validators call several per node per walk, and
# uninlined generic calls measured a large share of the ~280 ns/node
# indexed-family validation slope (Gate 4, #581).
proc runtimeIndexedFamilyConstructor*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren]): int {.inline.} =
  if value.isNil:
    raise newException(ValueError, "nil indexed-family value")
  value.constructor

proc runtimeIndexedFamilyFamilyTag*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren]): int {.inline.} =
  if value.isNil:
    raise newException(ValueError, "nil indexed-family value")
  value.familyTag

proc runtimeIndexedFamilyIndex*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren]): int {.inline.} =
  if value.isNil:
    raise newException(ValueError, "nil indexed-family value")
  value.index

proc runtimeIndexedFamilyPayload*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren]):
    var Layout {.inline.} =
  ## Returns the payload by reference: generated validators and
  ## eliminators read one field per node, and returning the whole
  ## structural Layout by value copied it (seq fields included) on
  ## every access (Gate 4 dispatch cost, #581).
  if value.isNil:
    raise newException(ValueError, "nil indexed-family value")
  value.payload

proc runtimeIndexedFamilyChild*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    child: int):
    var RuntimeIndexedFamily[familyKey, Layout, maxChildren] {.inline.} =
  ## By reference, like the payload accessor: binding the child to a
  ## `let` copies the ref, and the copy's move/destroy pair runs
  ## ORC cycle marking (`nimMarkCyclic`) per node per validation
  ## walk (Gate 4 dispatch cost, #581). Generated validators pass
  ## the accessor result straight to the recursive call, borrowing.
  if value.isNil or child < 0 or child >= maxChildren:
    raise newException(ValueError, "indexed-family child is out of range")
  value.children[child]

proc runtimeIndexedFamilyChildExpectedIndex*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    child: int): int {.inline.} =
  if value.isNil or child < 0 or child >= maxChildren:
    raise newException(ValueError, "indexed-family child is out of range")
  value.childExpectedIndices[child]

proc runtimeIndexedFamilyChildExpectedFamily*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    child: int): int {.inline.} =
  if value.isNil or child < 0 or child >= maxChildren:
    raise newException(ValueError, "indexed-family child is out of range")
  value.childExpectedFamilies[child]

proc runtimeIndexedFamilyNatArgument*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    argument: int): int {.inline.} =
  if value.isNil or argument < 0 or
      argument >= value.constructorNatArguments.len or
      value.constructorNatArguments[argument] < 0:
    raise newException(ValueError,
      "indexed-family constructor has no Nat argument at that position")
  value.constructorNatArguments[argument]

proc runtimeMatrixDimensionsMatch*[T](matrix: seq[seq[T]], rows, columns: int): bool =
  if rows < 0 or columns < 0 or matrix.len != rows: return false
  for row in matrix:
    if row.len != columns: return false
  true

proc runtimeIndexedFamilyLayoutTag[Layout](payload: var Layout): int {.inline.} =
  ## Read the ordinal encoded by the structural sum. The tuple product at
  ## the final branch has no `isA` field, so it terminates at ordinal zero.
  when compiles(payload.isA):
    if payload.isA: 0
    else: 1 + runtimeIndexedFamilyLayoutTag(payload.b)
  else:
    0

proc validateRuntimeIndexedFamilyValueShallow*[familyKey: static[string],
    Layout; maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    expectedIndex: int, fixedIndices, childCounts: openArray[int]) {.inline.} =
  ## Check one node against the descriptor emitted for its checked family.
  ## The family key is stored in the node so a value forged by `cast` from a
  ## different family cannot pass merely because both families use the same
  ## structural Layout.
  if value.isNil or value.familyIdentity != indexedFamilyIdentity(familyKey):
    raise newException(ValueError,
      "runtime indexed-family value belongs to a different family")
  if expectedIndex < 0 or value.index != expectedIndex or
      value.familyTag != 0 or
      value.constructor < 0 or value.constructor >= fixedIndices.len or
      fixedIndices.len != childCounts.len or
      value.constructor != runtimeIndexedFamilyLayoutTag(value.payload):
    raise newException(ValueError,
      "runtime indexed-family value has the wrong tag or index")
  let fixedIndex = fixedIndices[value.constructor]
  if fixedIndex >= 0 and (value.index != fixedIndex or
      expectedIndex != fixedIndex):
    raise newException(ValueError,
      "runtime indexed-family fixed constructor has the wrong index")
  let requiredChildren = childCounts[value.constructor]
  if requiredChildren < 0 or requiredChildren > maxChildren:
    raise newException(ValueError,
      "runtime indexed-family descriptor has an invalid child count")
  # Index-based child access throughout: binding a child ref to a
  # loop variable copies it, paying ORC cycle marking per slot.
  for i in 0 ..< maxChildren:
    if i < requiredChildren:
      if value.children[i].isNil:
        raise newException(ValueError,
          "runtime indexed-family constructor is missing a recursive child")
      if value.children[i].familyIdentity !=
            indexedFamilyIdentity(familyKey) or
          value.children[i].familyTag != 0 or
          value.childExpectedFamilies[i] != 0 or
          value.children[i].index != value.childExpectedIndices[i] or
          value.childExpectedIndices[i] < 0:
        raise newException(ValueError,
          "runtime indexed-family recursive child has the wrong family or index")
    elif not value.children[i].isNil:
      raise newException(ValueError,
        "runtime indexed-family constructor has an extra recursive child")

proc validateRuntimeIndexedFamilyGroupValueShallow*[familyKey: static[string],
    Layout; maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    expectedFamilyTag, expectedIndex: int,
    familyTags, fixedIndices, childCounts, childFamilyTags: openArray[int]) {.inline.} =
  ## Validate one mutual-group node. Child-family descriptors are flattened
  ## in constructor-major order at `constructor * maxChildren + child`.
  if value.isNil or value.familyIdentity != indexedFamilyIdentity(familyKey):
    raise newException(ValueError,
      "runtime indexed-family group value belongs to a different group")
  if expectedFamilyTag < 0 or value.familyTag != expectedFamilyTag or
      expectedIndex < 0 or value.index != expectedIndex or
      value.constructor < 0 or value.constructor >= familyTags.len or
      familyTags.len != fixedIndices.len or familyTags.len != childCounts.len or
      childFamilyTags.len != familyTags.len * maxChildren or
      familyTags[value.constructor] != expectedFamilyTag or
      value.constructor != runtimeIndexedFamilyLayoutTag(value.payload):
    raise newException(ValueError,
      "runtime indexed-family group value has the wrong family, tag, or index")
  let fixedIndex = fixedIndices[value.constructor]
  if fixedIndex >= 0 and (value.index != fixedIndex or
      expectedIndex != fixedIndex):
    raise newException(ValueError,
      "runtime indexed-family group fixed constructor has the wrong index")
  let requiredChildren = childCounts[value.constructor]
  if requiredChildren < 0 or requiredChildren > maxChildren:
    raise newException(ValueError,
      "runtime indexed-family group descriptor has an invalid child count")
  for i in 0 ..< maxChildren:
    if i < requiredChildren:
      let expectedChildFamily =
        childFamilyTags[value.constructor * maxChildren + i]
      if value.children[i].isNil:
        raise newException(ValueError,
          "runtime indexed-family group constructor is missing a child")
      if value.children[i].familyIdentity !=
            indexedFamilyIdentity(familyKey) or
          value.children[i].familyTag != expectedChildFamily or
          value.children[i].index != value.childExpectedIndices[i] or
          value.childExpectedFamilies[i] != expectedChildFamily or
          value.childExpectedIndices[i] < 0:
        raise newException(ValueError,
          "runtime indexed-family group child has the wrong family or index")
    elif not value.children[i].isNil:
      raise newException(ValueError,
        "runtime indexed-family group constructor has an extra child")

proc validateRuntimeIndexedFamilyValue*[familyKey: static[string], Layout;
    maxChildren: static[int]](
    value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
    expectedIndex: int, fixedIndices, childCounts: openArray[int]) =
  ## Check a complete same-index tree. The generated wrapper additionally
  ## checks descriptor-declared Vec payload lengths at every recursive node.
  validateRuntimeIndexedFamilyValueShallow(value, expectedIndex,
    fixedIndices, childCounts)
  for i in 0 ..< maxChildren:
    if not value.children[i].isNil:
      validateRuntimeIndexedFamilyValue(value.children[i], expectedIndex,
        fixedIndices, childCounts)

proc runtimeValueSpineIsApplication*(value: Value, position: int): bool =
  whnfSpineKind(value, position) == eApp

when defined(eponymRuntimeBridgeTests):
  proc testSetRuntimeIndexedFamilyPayload*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      payload: Layout) =
    value.payload = payload

  proc testSetRuntimeIndexedFamilyConstructor*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      constructor: int) =
    value.constructor = constructor

  proc testSetRuntimeIndexedFamilyChild*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      position: int, child: RuntimeIndexedFamily[familyKey, Layout,
        maxChildren]) =
    value.children[position] = child

  proc testSetRuntimeIndexedFamilyChildExpectedIndex*[
      familyKey: static[string], Layout; maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      position, expectedIndex: int) =
    value.childExpectedIndices[position] = expectedIndex

  proc testSetRuntimeIndexedFamilyFamilyTag*[
      familyKey: static[string], Layout; maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      familyTag: int) =
    value.familyTag = familyTag

  proc testSetRuntimeIndexedFamilyChildExpectedFamily*[
      familyKey: static[string], Layout; maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      position, familyTag: int) =
    value.childExpectedFamilies[position] = familyTag

  proc testSetRuntimeIndexedFamilyIndex*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      index: int) =
    value.index = index

  proc testClearRuntimeIndexedFamilyChild*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      position: int) =
    value.children[position] = nil

  proc testSetRuntimeIndexedFamilyIdentity*[familyKey: static[string], Layout;
      maxChildren: static[int]](
      value: RuntimeIndexedFamily[familyKey, Layout, maxChildren],
      identity: string) =
    value.familyIdentity = indexedFamilyIdentityTag(identity)

type RuntimeIndexedNatVariant*[familyKey: static[string]] = object
  ## A transparent two-constructor indexed family value. Callers cannot
  ## mutate fields directly; generated boundaries still validate all facts.
  constructor: int
  index: int

proc initRuntimeIndexedNatVariant*[familyKey: static[string]](
    constructor, index: int): RuntimeIndexedNatVariant[familyKey] =
  RuntimeIndexedNatVariant[familyKey](constructor: constructor, index: index)

proc initRuntimeIndexedNatVariant*[familyKey: static[string]](
    prototype: RuntimeIndexedNatVariant[familyKey], constructor, index: int):
    RuntimeIndexedNatVariant[familyKey] =
  discard prototype
  RuntimeIndexedNatVariant[familyKey](constructor: constructor, index: index)

proc runtimeIndexedNatConstructor*[familyKey: static[string]](
    value: RuntimeIndexedNatVariant[familyKey]): int = value.constructor

proc runtimeIndexedNatIndex*[familyKey: static[string]](
    value: RuntimeIndexedNatVariant[familyKey]): int = value.index

proc validateRuntimeIndexedNatValue*[key: static[string]](
    value: RuntimeIndexedNatVariant[key], expectedIndex: int) =
  let constructor = runtimeIndexedNatConstructor(value)
  let index = runtimeIndexedNatIndex(value)
  if expectedIndex < 0 or index < 0 or
      (constructor == 0 and index != expectedIndex) or
      (constructor == 1 and (index != 0 or expectedIndex != 0)) or
      constructor notin {0, 1}:
    raise newException(ValueError,
      "runtime indexed Nat value has an invalid constructor or index")

type RuntimeIndexedNatVecVariant*[familyKey: static[string]] = object
  ## The narrowly supported indexed family whose dynamic constructor carries
  ## one `Vec[Float, n]` payload. The host vector remains a typed seq.
  constructor: int
  index: int
  payload: seq[float64]

proc initRuntimeIndexedNatVecVariant*[familyKey: static[string]](
    constructor, index: int, payload: seq[float64]):
    RuntimeIndexedNatVecVariant[familyKey] =
  if constructor == 0 and (index < 0 or payload.len != index):
    raise newException(ValueError,
      "runtime indexed Nat Vec payload length does not match its index")
  if constructor == 1 and (index != 0 or payload.len != 0):
    raise newException(ValueError,
      "runtime indexed Nat fixed constructor cannot carry a payload")
  if constructor notin {0, 1}:
    raise newException(ValueError,
      "runtime indexed Nat value has an invalid constructor tag")
  RuntimeIndexedNatVecVariant[familyKey](constructor: constructor,
    index: index, payload: payload)

proc runtimeIndexedNatConstructor*[key: static[string]](
    value: RuntimeIndexedNatVecVariant[key]): int = value.constructor
proc runtimeIndexedNatIndex*[key: static[string]](
    value: RuntimeIndexedNatVecVariant[key]): int = value.index
proc runtimeIndexedNatVecPayload*[key: static[string]](
    value: RuntimeIndexedNatVecVariant[key]): seq[float64] = value.payload

proc validateRuntimeIndexedNatValue*[key: static[string]](
    value: RuntimeIndexedNatVecVariant[key], expectedIndex: int) =
  if expectedIndex < 0 or value.index < 0 or
      (value.constructor == 0 and
        (value.index != expectedIndex or value.payload.len != expectedIndex)) or
      (value.constructor == 1 and
        (value.index != 0 or expectedIndex != 0 or value.payload.len != 0)) or
      value.constructor notin {0, 1}:
    raise newException(ValueError,
      "runtime indexed Nat value has an invalid constructor, index, or payload")

proc validateRuntimeVectorDataLength*(payload: seq[float64],
    expectedLength: int) =
  if expectedLength < 0 or payload.len != expectedLength:
    raise newException(ValueError,
      "runtime VectorData payload length does not match its index")

proc validateRuntimeVectorLength*[T](payload: openArray[T],
    expectedLength: int) =
  if expectedLength < 0 or payload.len != expectedLength:
    raise newException(ValueError,
      "runtime Vec result length does not match its index")

proc raiseInvalidRuntimeIndexedNat*() {.noReturn.} =
  raise newException(ValueError,
    "runtime indexed Nat value has an invalid constructor tag")

proc validateRuntimeMatrixDimensions*[T](matrix: seq[seq[T]],
    expectedRows, expectedCols: int) =
  if expectedRows < 0 or expectedCols < 0 or matrix.len != expectedRows:
    raise newException(ValueError,
      "runtime Mat row count does not match its indexed dimensions")
  for row in matrix:
    if row.len != expectedCols:
      raise newException(ValueError,
        "runtime Mat column count does not match its indexed dimensions")

type RuntimeIndexedNatRecursiveVariant*[familyKey: static[string]] = ref object
  ## Typed recursive representation for a narrow same-index indexed family.
  ## Constructor tags follow the source declaration order.
  constructor: int
  index: int
  inputIndex: int
  payload: seq[float64]
  matrix: seq[seq[float64]]
  left, right: RuntimeIndexedNatRecursiveVariant[familyKey]

proc validateRuntimeIndexedNatValue*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key], expectedIndex: int)

type RuntimeCExpr*[familyKey: static[string]] = ref object
  ## Direct tagged representation for the supported recursive CExpr fragment.
  ## Tag 0 is vLogSum(index, VExpr[index]); tag 1 is cAdd(left, right);
  ## tag 2 is cConst(value); tag 3 is cScale(factor, child).
  tag: int
  index: int
  scalar: float64
  expression: RuntimeIndexedNatRecursiveVariant[familyKey]
  left, right: RuntimeCExpr[familyKey]

type RuntimeCExprLogSum*[familyKey: static[string]] = RuntimeCExpr[familyKey]

proc runtimeCExprTag*[key: static[string]](value: RuntimeCExpr[key]): int =
  if value.isNil or value.tag notin {0, 1, 2, 3}:
    raise newException(ValueError, "invalid runtime CExpr constructor tag")
  case value.tag
  of 0:
    if value.index < 0 or value.scalar != 0.0 or value.expression.isNil or
        not value.left.isNil or not value.right.isNil:
      raise newException(ValueError, "invalid runtime CExpr log-sum node")
  of 1:
    if value.index != -1 or not value.expression.isNil or
        value.left.isNil or value.right.isNil:
      raise newException(ValueError, "invalid runtime CExpr add node")
  of 2:
    if value.index != -1 or not value.expression.isNil or
        not value.left.isNil or not value.right.isNil:
      raise newException(ValueError, "invalid runtime CExpr constant node")
  of 3:
    if value.index != -1 or not value.expression.isNil or
        value.left.isNil or not value.right.isNil:
      raise newException(ValueError, "invalid runtime CExpr scale node")
  else: discard
  value.tag

proc initRuntimeCExprLogSum*[key: static[string]](index: int,
    expression: RuntimeIndexedNatRecursiveVariant[key]): RuntimeCExpr[key] =
  if index < 0:
    raise newException(ValueError, "runtime CExpr index cannot be negative")
  validateRuntimeIndexedNatValue(expression, index)
  RuntimeCExpr[key](tag: 0, index: index, expression: expression)

proc initRuntimeCExprAdd*[key: static[string]](left, right: RuntimeCExpr[key]):
    RuntimeCExpr[key] =
  discard runtimeCExprTag(left)
  discard runtimeCExprTag(right)
  RuntimeCExpr[key](tag: 1, index: -1, left: left, right: right)

proc initRuntimeCExprConstant*[key: static[string]](value: float64):
    RuntimeCExpr[key] =
  RuntimeCExpr[key](tag: 2, index: -1, scalar: value)

proc initRuntimeCExprScale*[key: static[string]](factor: float64,
    child: RuntimeCExpr[key]): RuntimeCExpr[key] =
  discard runtimeCExprTag(child)
  RuntimeCExpr[key](tag: 3, index: -1, scalar: factor, left: child)

proc runtimeCExprConstantValueShallow*[key: static[string]](
    value: RuntimeCExpr[key]): float64 =
  if runtimeCExprTag(value) != 2:
    raise newException(ValueError, "runtime CExpr node is not cConst")
  value.scalar

proc runtimeCExprLogSumFieldsShallow*[key: static[string]](
    value: RuntimeCExpr[key]): tuple[index: int,
      expression: RuntimeIndexedNatRecursiveVariant[key]] =
  if runtimeCExprTag(value) != 0:
    raise newException(ValueError, "runtime CExpr node is not vLogSum")
  (value.index, value.expression)

proc runtimeCExprAddFieldsShallow*[key: static[string]](
    value: RuntimeCExpr[key]): tuple[left, right: RuntimeCExpr[key]] =
  if runtimeCExprTag(value) != 1:
    raise newException(ValueError, "runtime CExpr node is not cAdd")
  (value.left, value.right)

proc runtimeCExprScaleFieldsShallow*[key: static[string]](
    value: RuntimeCExpr[key]): tuple[factor: float64,
      child: RuntimeCExpr[key]] =
  if runtimeCExprTag(value) != 3:
    raise newException(ValueError, "runtime CExpr node is not cScale")
  (value.scalar, value.left)

proc validateRuntimeCExpr*[key: static[string]](value: RuntimeCExpr[key])

proc validateRuntimeCExpr*[key: static[string]](value: RuntimeCExpr[key]) =
  case runtimeCExprTag(value)
  of 0:
    validateRuntimeIndexedNatValue(value.expression, value.index)
  of 1:
    validateRuntimeCExpr(value.left)
    validateRuntimeCExpr(value.right)
  of 3:
    validateRuntimeCExpr(value.left)
  else: discard

proc raiseInvalidRuntimeCExpr*() {.noinline.} =
  raise newException(ValueError, "invalid runtime CExpr constructor")

proc runtimeCExprLogSumIndex*[key: static[string]](
    value: RuntimeCExpr[key]): int =
  validateRuntimeCExpr(value)
  runtimeCExprLogSumFieldsShallow(value).index

proc runtimeCExprLogSumExpression*[key: static[string]](
    value: RuntimeCExpr[key]): RuntimeIndexedNatRecursiveVariant[key] =
  validateRuntimeCExpr(value)
  runtimeCExprLogSumFieldsShallow(value).expression


proc initRuntimeIndexedNatRecursiveVariant*[key: static[string]](
    constructor, index, inputIndex: int, payload: seq[float64],
    matrix: seq[seq[float64]],
    left, right: RuntimeIndexedNatRecursiveVariant[key]):
    RuntimeIndexedNatRecursiveVariant[key]

proc initRuntimeIndexedNatRecursiveVariant*[key: static[string]](
    constructor, index: int, payload: seq[float64],
    left, right: RuntimeIndexedNatRecursiveVariant[key]):
    RuntimeIndexedNatRecursiveVariant[key] =
  initRuntimeIndexedNatRecursiveVariant[key](constructor, index, -1, payload,
    @[], left, right)

proc initRuntimeIndexedNatRecursiveVariant*[key: static[string]](
    constructor, index, inputIndex: int, payload: seq[float64],
    matrix: seq[seq[float64]],
    left, right: RuntimeIndexedNatRecursiveVariant[key]):
    RuntimeIndexedNatRecursiveVariant[key] =
  result = RuntimeIndexedNatRecursiveVariant[key](constructor: constructor,
    index: index, inputIndex: inputIndex, payload: payload, matrix: matrix,
    left: left, right: right)
  validateRuntimeIndexedNatValue(result, index)

proc runtimeIndexedNatConstructor*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]): int =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.constructor

proc runtimeIndexedNatIndex*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]): int =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.index

proc runtimeIndexedNatRecursivePayload*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]): seq[float64] =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.payload

proc runtimeIndexedNatRecursiveInputIndex*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]): int =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.inputIndex

proc runtimeIndexedNatRecursiveMatrix*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]): seq[seq[float64]] =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.matrix

proc runtimeIndexedNatRecursiveLeft*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]):
    RuntimeIndexedNatRecursiveVariant[key] =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.left

proc runtimeIndexedNatRecursiveRight*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key]):
    RuntimeIndexedNatRecursiveVariant[key] =
  if value.isNil: raiseInvalidRuntimeIndexedNat()
  value.right

proc validateRuntimeIndexedNatValueShallow*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key], expectedIndex: int) =
  if value.isNil or expectedIndex < 0 or value.index != expectedIndex:
    raise newException(ValueError,
      "runtime indexed Nat value has the wrong index")
  case value.constructor
  of 0: # nullary variable
    if value.inputIndex != -1 or value.payload.len != 0 or
        value.matrix.len != 0 or not value.left.isNil or not value.right.isNil:
      raiseInvalidRuntimeIndexedNat()
  of 1: # vector data
    if value.inputIndex != -1 or value.matrix.len != 0 or
        value.payload.len != expectedIndex or
        not value.left.isNil or not value.right.isNil:
      raise newException(ValueError,
        "runtime indexed Nat VectorData length does not match its index")
  of 2: # recursive binary node
    if value.inputIndex != -1 or value.matrix.len != 0 or
        value.payload.len != 0 or value.left.isNil or value.right.isNil or
        value.left.index != expectedIndex or
        value.right.index != expectedIndex:
      raiseInvalidRuntimeIndexedNat()
  of 3: # matrix-vector node, output index is m and child index is n
    if value.inputIndex < 0 or value.payload.len != 0 or value.left.isNil or
        not value.right.isNil or value.left.index != value.inputIndex:
      raiseInvalidRuntimeIndexedNat()
    validateRuntimeMatrixDimensions(value.matrix, expectedIndex,
      value.inputIndex)
  else:
    raiseInvalidRuntimeIndexedNat()

proc validateRuntimeIndexedNatValue*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key], expectedIndex: int) =
  ## Validate the complete host value at an external boundary.
  validateRuntimeIndexedNatValueShallow(value, expectedIndex)
  case value.constructor
  of 2:
    validateRuntimeIndexedNatValue(value.left, expectedIndex)
    validateRuntimeIndexedNatValue(value.right, expectedIndex)
  of 3:
    validateRuntimeIndexedNatValue(value.left, value.inputIndex)
  else:
    discard

type RuntimeIndexedNatRecursiveShape* = object
  constructorNames*: seq[string]
  varConstructorName*: string
  dataConstructorName*: string
  dataHasVecPayload*: bool
  minusConstructorName*: string
  matVecConstructorName*: string

type RuntimeIndexedNatShape* = object
  constructorNames*: seq[string] # source/declaration order
  dynamicConstructorName*: string # `at(n): F[n]`
  fixedConstructorName*: string # `base(): F[zero]`
  dynamicHasVecPayload*: bool
  dynamicHasVectorDataPayload*: bool

type RuntimeIndexedFamilyConstructorShape* = object
  name*: string
  refId*: int
  familyTag*: int
  argumentCount*: int
  erasedArgumentPositions*: seq[int]
  natArgumentPositions*: seq[int]
  ## Subset of `natArgumentPositions` whose binder is Bool: stored as
  ## the canonical 0/1 int like Nat arguments, but converted at
  ## Bool-typed sites (method fields, Value codec).
  boolArgumentPositions*: seq[int]
  natArgumentBinderNames*: seq[string]
  indexArgumentPosition*: int
  resultIndex*: RuntimeNatIndexExpr
  fixedIndex*: int
  payloadArgumentPositions*: seq[int]
  recursiveArgumentPositions*: seq[int]
  recursiveArgumentIndices*: seq[RuntimeNatIndexExpr]
  recursiveArgumentFamilies*: seq[int]
  vectorPayloadArguments*: seq[int]
  vectorPayloadIndices*: seq[RuntimeNatIndexExpr]
  matrixPayloadArguments*: seq[int]
  matrixPayloadIndices*: seq[seq[RuntimeNatIndexExpr]]
  payloadTypes*: seq[Term]
  ## Payloads whose checked type is another declared family --
  ## indexed, unindexed, or parameterized either way (#867). They
  ## remain payload fields (rather than same-family recursive
  ## children), but recording their family, index expression, and
  ## parameter arguments lets consumers validate the boundary and
  ## lets group derivation turn a member payload into a recursive
  ## edge. The index expression is the fixed literal 0 for an
  ## unindexed payload family.
  externalIndexedFamilyArguments*: seq[int]
  externalIndexedFamilyNames*: seq[string]
  externalIndexedFamilyIndices*: seq[Term]
  externalIndexedFamilyIndexExprs*: seq[RuntimeNatIndexExpr]
  externalIndexedFamilyIndexIsBool*: seq[bool]
  externalIndexedFamilyParameterArgs*: seq[seq[Term]]
  ## Higher-order recursive payloads (#581): constructor argument
  ## positions whose type is `Pi tele. Target index`, the target
  ## family name, the child index expression (tele binder i is
  ## argument position argumentCount + i), whether the target
  ## index is Bool, the tele domain kinds (true = Bool), and the
  ## target's parameter arguments (uniformity checked for group
  ## edges like external payloads).
  hoPayloadArguments*: seq[int]
  hoPayloadFamilies*: seq[string]
  hoPayloadIndices*: seq[RuntimeNatIndexExpr]
  hoPayloadIndexIsBool*: seq[bool]
  hoPayloadTeleIsBool*: seq[seq[bool]]
  hoPayloadTeleDomains*: seq[seq[TeleDomainDesc]]
  hoPayloadParameterArgs*: seq[seq[Term]]
  ## Nested container payloads (#581): constructor argument
  ## positions whose type is Option/List/Vec/Sigma of a declared
  ## family (this family or a group member), the container kind
  ## (0 Option, 1 List, 2 Vec, 3 Sigma member-second, 4 Sigma
  ## member-first), target family name, element index expression
  ## (Sigma binder leaf = the field position), whether the target
  ## index is Bool, the Vec length expression (literal 0 when not
  ## a Vec), the Sigma other-component kind (-1/0 Nat/1 Bool), and
  ## the target's parameter arguments.
  containerPayloadArguments*: seq[int]
  containerPayloadKinds*: seq[int]
  containerPayloadFamilies*: seq[string]
  containerPayloadIndices*: seq[RuntimeNatIndexExpr]
  containerPayloadIndexIsBool*: seq[bool]
  containerPayloadVecLengths*: seq[RuntimeNatIndexExpr]
  containerPayloadSigmaOtherKinds*: seq[int]
  containerPayloadParameterArgs*: seq[seq[Term]]
  ## Higher-order leaf telescope binder kinds (#581
  ## container-of-HO); empty for a direct leaf.
  containerPayloadHoTeleIsBool*: seq[seq[bool]]
  containerPayloadHoTeleDomains*: seq[seq[TeleDomainDesc]]
  containerPayloadChains*: seq[seq[int]]
  containerPayloadChainVecLengths*: seq[seq[RuntimeNatIndexExpr]]
  containerPayloadChainSigmaOtherKinds*: seq[seq[int]]
  containerPayloadWrapperNames*: seq[seq[string]]
  ## Multi-parameter wrapper layers (#581): per container
  ## payload, per layer, the member parameter position (-1
  ## for a container layer) and the parameter argument terms.
  containerPayloadWrapperMembers*: seq[seq[int]]
  containerPayloadWrapperArgs*: seq[seq[seq[Term]]]

type RuntimeIndexedFamilyShape* = object
  constructors*: seq[RuntimeIndexedFamilyConstructorShape]
  maxChildren*: int
  hasIndex*: bool
  indexIsBool*: bool
  ## Uniform Univ parameters before the index (#867); descriptor
  ## argument positions exclude the parameter binders.
  parameterCount*: int
  parameterNames*: seq[string]

const runtimeIndexedFamilyParameterPlaceholder* =
  "EponymIndexedFamilyParameter"
  ## Placeholder ident base in a parameterized family's layout
  ## template, substituted with the instantiation's host carriers
  ## at use sites. Parameter 0 keeps the bare base (the original
  ## one-parameter spelling, so existing layouts are unchanged);
  ## later parameters append their index.

proc indexedFamilyParameterPlaceholder*(index: int): string =
  if index == 0: runtimeIndexedFamilyParameterPlaceholder
  else: runtimeIndexedFamilyParameterPlaceholder & $index

const
  containerPayloadOption* = 0
  containerPayloadList* = 1
  containerPayloadVec* = 2
  containerPayloadSigmaSecond* = 3
  containerPayloadSigmaFirst* = 4
  containerPayloadWrapper* = 5
  ## Higher-order payload target tags (#581): a recursive
  ## target's tag is its group tag (0 standalone); the
  ## non-recursive targets are negative, with the target name
  ## recorded sparsely (see
  ## `runtimeIndexedFamilyHoPayloadTargetNames`).
  hoPayloadTargetParameter* = -1
  hoPayloadTargetScalar* = -2
  hoPayloadTargetExternal* = -3

type WrapperLayerInfo* = object
  ## One nested-inductive wrapper layer's descriptor (#581):
  ## the wrapper family's mapping (Univ parameters,
  ## unindexed), resolved by the call site from the layer's
  ## recorded name, plus the recorded instantiation: the
  ## member parameter position and the parameter arguments'
  ## surface types. Empty name for a container layer.
  name*: string
  mapping*: HostRuntimeType
  member*: int
  args*: seq[NimNode]

proc substIndexedFamilyParameters*(node: NimNode,
    replacements: seq[NimNode]): NimNode

proc wrapperArgCarrier*(surface: NimNode,
    nativeBool: bool): NimNode =
  ## Host carrier of a structural payload parameter
  ## instantiation (#581): Nat/Bool leaves through
  ## Option/List/Vec/Sigma layers. Nil for anything else;
  ## the caller fails closed by name.
  if surface.isNil:
    return nil
  var head = surface
  var args: seq[NimNode] = @[]
  if head.kind == nnkBracketExpr and head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  elif head.kind in {nnkCall, nnkCommand, nnkObjConstr} and
      head.len >= 2:
    for i in 1 ..< head.len: args.add(head[i])
    head = head[0]
  if head.kind notin {nnkIdent, nnkSym}:
    return nil
  case $head
  of "Nat":
    if args.len == 0: ident"int" else: nil
  of "Bool":
    if args.len == 0:
      if nativeBool: ident"bool" else: ident"int"
    else: nil
  of "unitTy":
    if args.len == 0: newTree(nnkTupleTy) else: nil
  of "Option":
    if args.len != 1: return nil
    let inner = wrapperArgCarrier(args[0], nativeBool)
    if inner.isNil: nil
    else: newTree(nnkBracketExpr, bindSym"Option", inner)
  of "List":
    if args.len != 1: return nil
    let inner = wrapperArgCarrier(args[0], nativeBool)
    if inner.isNil: nil
    else: newTree(nnkBracketExpr, ident"seq", inner)
  of "Vec":
    if args.len != 2: return nil
    let inner = wrapperArgCarrier(args[0], nativeBool)
    if inner.isNil: nil
    else: newTree(nnkBracketExpr, ident"seq", inner)
  of "Sig":
    if args.len != 2: return nil
    let firstType = if args[0].kind == nnkExprColonExpr and
        args[0].len == 2: args[0][1] else: args[0]
    let first = wrapperArgCarrier(firstType, nativeBool)
    let second = wrapperArgCarrier(args[1], nativeBool)
    if first.isNil or second.isNil: return nil
    newTree(nnkTupleTy,
      newIdentDefs(ident"field0", first, newEmptyNode()),
      newIdentDefs(ident"field1", second, newEmptyNode()))
  else:
    nil

proc wrapperLayerType*(info: WrapperLayerInfo,
    innerType: NimNode, nativeBool: bool = false): NimNode =
  ## Checked host type of a wrapper layer: the wrapper layout
  ## template with its member parameter placeholder replaced
  ## by the inner layer's checked type and payload parameter
  ## placeholders by their instantiations' carriers.
  if info.args.len <= 1:
    return substIndexedFamilyParameters(info.mapping.nimType,
      @[innerType])
  var replacements: seq[NimNode] = @[]
  for index, arg in info.args:
    if index == info.member:
      replacements.add(innerType)
    else:
      let carrier = wrapperArgCarrier(arg, nativeBool)
      if carrier.isNil:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper `" &
          info.name & "` payload parameter instantiation has " &
          "no structural host carrier")
      replacements.add(carrier)
  substIndexedFamilyParameters(info.mapping.nimType,
    replacements)

proc substWrapperPayloadParams*(info: WrapperLayerInfo,
    fieldType: NimNode): NimNode =
  ## A wrapper payload field's surface type at the recorded
  ## instantiation (#581): payload parameter names replaced
  ## by their argument surface types, so scalar-domain
  ## validation sees `Nat` for a field declared `y : B` under
  ## `WrapM (Tree n) Nat`. The member parameter is left
  ## alone; member fields are the chain walk's job.
  if fieldType.isNil or info.mapping.isNil or
      info.args.len == 0:
    return fieldType
  proc subst(node: NimNode): NimNode =
    if node.isNil:
      return nil
    if node.kind in {nnkIdent, nnkSym}:
      for index, paramName in info.mapping
          .runtimeIndexedFamilyParameterNames:
        if index != info.member and $node == paramName and
            index < info.args.len:
          return copyNimTree(info.args[index])
      return copyNimTree(node)
    result = newNimNode(node.kind)
    for i in 0 ..< node.len:
      if node.kind == nnkExprColonExpr and i == 0:
        result.add(copyNimTree(node[i]))
      else:
        result.add(subst(node[i]))
  subst(fieldType)

proc wrapperInfoAt*(wrappers: seq[WrapperLayerInfo],
    layer: int): WrapperLayerInfo =
  if layer < wrappers.len: wrappers[layer]
  else: WrapperLayerInfo()

proc containerPayloadWrapperNamesOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[string] =
  ## Per-layer wrapper names for one container payload,
  ## decoded from the flat sparse entries ("" for a container
  ## layer); empty when the chain has no wrapper layer.
  for entry in mapping
      .runtimeIndexedFamilyContainerPayloadWrapperNames:
    var parts: seq[string] = @[]
    var start = 0
    for i in 0 ..< entry.len:
      if entry[i] == ',':
        parts.add(entry[start ..< i])
        start = i + 1
    parts.add(entry[start .. ^1])
    if parts.len == 4 and parts[0] == $ctorIndex and
        parts[1] == $containerIx and parts[2] != "-1":
      var layer = 0
      for ch in parts[2]:
        layer = layer * 10 + (ord(ch) - ord('0'))
      while result.len <= layer:
        result.add("")
      result[layer] = parts[3]

proc containerChainHasWrapper*(chain: seq[int]): bool =
  containerPayloadWrapper in chain

proc hoPayloadTargetNameOf*(mapping: HostRuntimeType,
    ctorIndex, hoIx: int): string =
  ## The recorded target name of one non-recursive
  ## higher-order payload (#581), decoded from the sparse
  ## entries; "" for a recursive target.
  let prefix = $ctorIndex & "," & $hoIx & ","
  for entry in mapping
      .runtimeIndexedFamilyHoPayloadTargetNames:
    if entry.len > prefix.len and
        entry[0 ..< prefix.len] == prefix:
      return entry[prefix.len .. ^1]
  ""

proc hoPayloadNilCheckCode*(field: NimNode): NimNode =
  ## Boundary nil check for a stored higher-order payload
  ## closure (#581): the produced value validates per
  ## invocation at read sites, but a nil closure has no
  ## invocation to validate, so it rejects at the boundary.
  newTree(nnkIfStmt, newTree(nnkElifBranch,
    newCall(ident"isNil", copyNimTree(field)),
    newStmtList(newTree(nnkRaiseStmt,
      newCall(bindSym"newException", ident"ValueError",
        newLit("runtime indexed-family higher-order payload " &
          "closure is nil"))))))

proc containerPayloadExternalNameOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): string =
  ## The external leaf family name of one container payload
  ## (#581 container-of-other-family), decoded from the
  ## layer -1 wrapper-names entries; "" when the leaf is
  ## this family or a group member (target tag -1 marks the
  ## external leaf, so own/group containers skip the scan).
  if ctorIndex >= mapping
        .runtimeIndexedFamilyContainerPayloadFamilies.len or
      containerIx >= mapping
        .runtimeIndexedFamilyContainerPayloadFamilies[
          ctorIndex].len or
      mapping.runtimeIndexedFamilyContainerPayloadFamilies[
        ctorIndex][containerIx] != -1:
    return ""
  let prefix = $ctorIndex & "," & $containerIx & ",-1,"
  for entry in mapping
      .runtimeIndexedFamilyContainerPayloadWrapperNames:
    if entry.len > prefix.len and
        entry[0 ..< prefix.len] == prefix:
      return entry[prefix.len .. ^1]
  ""

proc wrapperLayerEntryOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx, layer: int): WrapperLayerEntry =
  ## The recorded instantiation of one wrapper layer (#581),
  ## or a default entry (member 0, no arguments) when the
  ## mapping predates multi-parameter recording.
  for entry in mapping
      .runtimeIndexedFamilyContainerPayloadWrapperLayers:
    if entry.ctorIndex == ctorIndex and
        entry.containerIndex == containerIx and
        entry.layer == layer:
      return entry
  WrapperLayerEntry(ctorIndex: ctorIndex,
    containerIndex: containerIx, layer: layer)

proc wrapperLayerInfos*(names: seq[string],
    mappings: openArray[HostRuntimeType],
    entries: seq[WrapperLayerEntry] = @[]):
    seq[WrapperLayerInfo] =
  ## Resolve recorded wrapper layer names against the block's
  ## mappings; an unmapped wrapper keeps an empty mapping and
  ## the generators fail closed by name.
  for layer, name in names:
    var info = WrapperLayerInfo(name: name)
    for entry in entries:
      if entry.layer == layer:
        info.member = entry.member
        info.args = entry.args
    if name.len > 0:
      for candidate in mappings:
        if candidate.eponymName == name and
            candidate.isRuntimeIndexedFamily and
            not candidate.isRuntimeIndexedFamilyGroup:
          info.mapping = candidate
          break
    result.add(info)

proc containerPayloadWrapperInfos*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int,
    mappings: openArray[HostRuntimeType]): seq[WrapperLayerInfo] =
  let names = containerPayloadWrapperNamesOf(mapping,
    ctorIndex, containerIx)
  var entries: seq[WrapperLayerEntry] = @[]
  for layer in 0 ..< names.len:
    entries.add(wrapperLayerEntryOf(mapping, ctorIndex,
      containerIx, layer))
  wrapperLayerInfos(names, mappings, entries)

proc containerPayloadWrapperInfosTable*(
    mapping: HostRuntimeType, ctorIndex, containerIx: int,
    reps: ptr Table[int, HostRuntimeType]): seq[WrapperLayerInfo] =
  ## Resolve wrapper layers against a representation table
  ## without copying every mapping (HostRuntimeType copies are
  ## expensive in the macro VM).
  for layer, name in containerPayloadWrapperNamesOf(mapping,
      ctorIndex, containerIx):
    var info = WrapperLayerInfo(name: name)
    let entry = wrapperLayerEntryOf(mapping, ctorIndex,
      containerIx, layer)
    info.member = entry.member
    info.args = entry.args
    if name.len > 0:
      for _, candidate in reps[].pairs:
        if candidate.eponymName == name and
            candidate.isRuntimeIndexedFamily and
            not candidate.isRuntimeIndexedFamilyGroup:
          info.mapping = candidate
          break
    result.add(info)

proc wrapperPayloadBranchCode*(node: NimNode, ctorIndex,
    constructorCount: int): NimNode =
  result = newCall(bindSym"runtimeIndexedFamilyPayload", node)
  for _ in 0 ..< ctorIndex:
    result = newDotExpr(result, ident"b")
  if ctorIndex < constructorCount - 1:
    result = newDotExpr(result, ident"a")

proc wrapperFieldIsMember*(mapping: HostRuntimeType,
    ctorIndex, fieldIndex: int, memberPos: int = 0): bool =
  ## A wrapper payload field holding the member parameter
  ## itself.
  if memberPos < 0 or memberPos >=
      mapping.runtimeIndexedFamilyParameterNames.len:
    return false
  let fieldType = mapping
    .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][fieldIndex]
  not fieldType.isNil and fieldType.kind in {nnkIdent, nnkSym} and
    $fieldType ==
      mapping.runtimeIndexedFamilyParameterNames[memberPos]

type WrapperFieldShape* = object
  ## One wrapper constructor payload field's position of the
  ## member parameter (#581): "member" (the parameter
  ## itself), "memberContainer" (the parameter under
  ## Option/List/Vec/Sigma layers), "memberHo" (a
  ## higher-order field `Pi tele. A` with scalar telescope;
  ## `hoTeleIsBool` holds its telescope kinds),
  ## "recursiveContainer" (a uniform recursive `Wrap A B`
  ## under those layers), or "payload". `chain` holds
  ## the container layer kinds outermost first; `vecLens` and
  ## `sigmaBinders` align with it.
  kind*: string
  chain*: seq[int]
  otherKinds*: seq[int]
  vecLens*: seq[NimNode]
  sigmaBinders*: seq[string]
  hoTeleIsBool*: seq[bool]

proc wrapperHoFieldInfo*(mapping: HostRuntimeType,
    ctorIndex, fieldIndex: int): tuple[hoIx, tag: int,
      targetName: string, teleIsBool: seq[bool],
      teleDomains: seq[TeleDomainDesc]] =
  ## Descriptor higher-order payload info for one wrapper
  ## payload field (#581), or hoIx -1 when the field is not
  ## higher-order.
  result.hoIx = -1
  if ctorIndex < 0 or ctorIndex >= mapping
        .runtimeIndexedFamilyHoPayloadFieldIndices.len:
    return
  let hoIx = mapping
    .runtimeIndexedFamilyHoPayloadFieldIndices[ctorIndex]
    .find(fieldIndex)
  if hoIx < 0: return
  result.hoIx = hoIx
  result.tag = mapping
    .runtimeIndexedFamilyHoPayloadFamilies[ctorIndex][hoIx]
  result.targetName = hoPayloadTargetNameOf(
    mapping, ctorIndex, hoIx)
  result.teleIsBool = mapping
    .runtimeIndexedFamilyHoPayloadTeleIsBool[ctorIndex][hoIx]
  if ctorIndex < mapping
        .runtimeIndexedFamilyHoPayloadTeleDomains.len and
      hoIx < mapping.runtimeIndexedFamilyHoPayloadTeleDomains[
        ctorIndex].len:
    result.teleDomains = mapping
      .runtimeIndexedFamilyHoPayloadTeleDomains[ctorIndex][hoIx]

proc wrapperHoFieldAdmitted*(mapping: HostRuntimeType,
    ctorIndex, hoIx, memberPos: int): bool =
  ## Whether one wrapper higher-order payload field admits
  ## (#581): scalar and external targets always, a parameter
  ## target only for the member parameter; a recursive
  ## target never.
  let tag = mapping
    .runtimeIndexedFamilyHoPayloadFamilies[ctorIndex][hoIx]
  if tag in [hoPayloadTargetScalar, hoPayloadTargetExternal]:
    return true
  tag == hoPayloadTargetParameter and memberPos >= 0 and
    memberPos < mapping
      .runtimeIndexedFamilyParameterNames.len and
    hoPayloadTargetNameOf(mapping, ctorIndex,
      hoIx) == mapping.runtimeIndexedFamilyParameterNames[
        memberPos]

proc nimNodeMentionsName*(node: NimNode, name: string): bool

proc wrapperPayloadNeedsValidation*(
    mapping: HostRuntimeType, ctorIndex: int,
    memberPos: int = -1): bool =
  ## Whether one wrapper constructor carries any payload
  ## field the wrapper-payload validation walk can check
  ## (#581): container/external/Vec/Mat/higher-order fields,
  ## or a field type mentioning Nat/Bool (scalar domains,
  ## including through containers/Sigma), Vec (member-
  ## container lengths), or a non-member parameter (its
  ## instantiation's scalar domains, e.g. a `B` field at
  ## `WrapM (Tree n) Nat`). The walk's callers run per wrapper
  ## constructor inside the macro VM, so the common
  ## member/recursive-only wrapper exits before copying the
  ## mapping or walking field types.
  if mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[
          ctorIndex].len > 0 or
      mapping.runtimeIndexedFamilyHoPayloadFieldIndices[
          ctorIndex].len > 0 or
      mapping.runtimeIndexedFamilyExternalPayloadFieldIndices[
          ctorIndex].len > 0 or
      mapping.runtimeIndexedFamilyVectorPayloadArguments[
          ctorIndex].len > 0 or
      mapping.runtimeIndexedFamilyMatrixPayloadArguments[
          ctorIndex].len > 0:
    return true
  for fieldType in mapping
      .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex]:
    if nimNodeMentionsName(fieldType, "Nat") or
        nimNodeMentionsName(fieldType, "Bool") or
        nimNodeMentionsName(fieldType, "Vec"):
      return true
    for paramIx, paramName in mapping
        .runtimeIndexedFamilyParameterNames:
      if paramIx != memberPos and
          nimNodeMentionsName(fieldType, paramName):
        return true
  false

proc wrapperHasHoFields*(mapping: HostRuntimeType): bool =
  ## Whether any wrapper constructor carries a higher-order
  ## payload field (#581) -- the reconstruct walk rebuilds
  ## the node wrapping those closures only then.
  for fields in mapping
      .runtimeIndexedFamilyHoPayloadFieldIndices:
    if fields.len > 0: return true
  false

proc wrapperFieldShape*(mapping: HostRuntimeType,
    ctorIndex, fieldIndex: int,
    memberPos: int = 0): WrapperFieldShape =
  ## Classify a wrapper payload field from its recorded
  ## surface type, mirroring the elaborator's wrapper
  ## classification. Anything unrecognized is "payload" (the
  ## payload validation callback owns it, failing closed where
  ## it cannot thread the shape).
  result.kind = "payload"
  if memberPos < 0 or memberPos >=
      mapping.runtimeIndexedFamilyParameterNames.len:
    return
  let paramName =
    mapping.runtimeIndexedFamilyParameterNames[memberPos]
  # Higher-order member field (`k : Nat -> A`, #581): the
  # descriptor is authoritative (the surface type is a Pi
  # type the container parse below does not read).
  let hoInfo = wrapperHoFieldInfo(mapping, ctorIndex,
    fieldIndex)
  if hoInfo.hoIx >= 0 and
      hoInfo.tag == hoPayloadTargetParameter and
      hoInfo.targetName == paramName:
    result.kind = "memberHo"
    result.hoTeleIsBool = hoInfo.teleIsBool
    return
  let fieldType = mapping
    .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][fieldIndex]
  if fieldType.isNil:
    return
  proc parse(node: NimNode, chain: var seq[int],
      otherKinds: var seq[int], vecLens: var seq[NimNode],
      sigmaBinders: var seq[string]): string =
    if node.isNil:
      return ""
    if node.kind in {nnkIdent, nnkSym}:
      if $node == paramName:
        return "member"
      return ""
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
      return ""
    if head.kind notin {nnkIdent, nnkSym}:
      return ""
    let name = $head
    if name == mapping.eponymName and
        args.len ==
          mapping.runtimeIndexedFamilyParameterNames.len:
      var uniform = true
      for index, arg in args:
        if arg.kind notin {nnkIdent, nnkSym} or
            $arg != mapping
              .runtimeIndexedFamilyParameterNames[index]:
          uniform = false
      if uniform:
        return "recursive"
      return ""
    if name in ["Option", "List"] and args.len == 1:
      let leaf = parse(args[0], chain, otherKinds, vecLens,
        sigmaBinders)
      if leaf.len == 0:
        return ""
      chain.insert(if name == "Option": containerPayloadOption
        else: containerPayloadList, 0)
      otherKinds.insert(-1, 0)
      vecLens.insert(nil, 0)
      sigmaBinders.insert("", 0)
      return leaf
    if name == "Vec" and args.len == 2:
      let leaf = parse(args[0], chain, otherKinds, vecLens,
        sigmaBinders)
      if leaf.len == 0:
        return ""
      chain.insert(containerPayloadVec, 0)
      otherKinds.insert(-1, 0)
      vecLens.insert(args[1], 0)
      sigmaBinders.insert("", 0)
      return leaf
    if name == "Sig" and args.len == 2:
      var binder = ""
      var first = args[0]
      if first.kind == nnkExprColonExpr and first.len == 2:
        if first[0].kind in {nnkIdent, nnkSym}:
          binder = $first[0]
        first = first[1]
      let second = args[1]
      proc otherKind(node: NimNode): int =
        if node.kind in {nnkIdent, nnkSym} and $node == "Nat": 0
        elif node.kind in {nnkIdent, nnkSym} and $node == "Bool": 1
        else: -2
      var savedChain = chain
      var savedOther = otherKinds
      var savedLens = vecLens
      var savedBinders = sigmaBinders
      let firstLeaf = parse(first, chain, otherKinds, vecLens,
        sigmaBinders)
      if firstLeaf.len > 0 and otherKind(second) >= 0:
        chain.insert(containerPayloadSigmaFirst, 0)
        otherKinds.insert(otherKind(second), 0)
        vecLens.insert(nil, 0)
        sigmaBinders.insert(binder, 0)
        return firstLeaf
      chain = savedChain
      otherKinds = savedOther
      vecLens = savedLens
      sigmaBinders = savedBinders
      let secondLeaf = parse(second, chain, otherKinds, vecLens,
        sigmaBinders)
      if secondLeaf.len > 0 and otherKind(first) >= 0:
        chain.insert(containerPayloadSigmaSecond, 0)
        otherKinds.insert(otherKind(first), 0)
        vecLens.insert(nil, 0)
        sigmaBinders.insert(binder, 0)
        return secondLeaf
      return ""
    ""
  var chain: seq[int] = @[]
  var otherKinds: seq[int] = @[]
  var vecLens: seq[NimNode] = @[]
  var sigmaBinders: seq[string] = @[]
  let leaf = parse(fieldType, chain, otherKinds, vecLens,
    sigmaBinders)
  if leaf == "member":
    result.kind = if chain.len == 0: "member"
      else: "memberContainer"
  elif leaf == "recursive" and chain.len > 0:
    result.kind = "recursiveContainer"
  else:
    return
  result.chain = chain
  result.otherKinds = otherKinds
  result.vecLens = vecLens
  result.sigmaBinders = sigmaBinders

proc wrapperContainerFieldAdmitted*(mapping: HostRuntimeType,
    ctorIndex, fieldIndex, memberPos: int): bool =
  ## A wrapper constructor's container payload field the chain
  ## walk and payload callbacks can validate (#581): a uniform
  ## recursive occurrence under container layers, or a
  ## container of another declared family with a direct leaf
  ## (a higher-order leaf returning the other family does not
  ## admit). Anything else fails closed at the caller.
  if wrapperFieldShape(mapping, ctorIndex, fieldIndex,
      memberPos).kind == "recursiveContainer":
    return true
  let containerIx = mapping
    .runtimeIndexedFamilyContainerPayloadFieldIndices[ctorIndex]
    .find(fieldIndex)
  if containerIx < 0:
    return false
  if containerPayloadExternalNameOf(mapping, ctorIndex,
      containerIx).len == 0:
    return false
  ctorIndex >= mapping
      .runtimeIndexedFamilyContainerPayloadHoTeleIsBool.len or
    containerIx >= mapping
      .runtimeIndexedFamilyContainerPayloadHoTeleIsBool[
        ctorIndex].len or
    mapping.runtimeIndexedFamilyContainerPayloadHoTeleIsBool[
      ctorIndex][containerIx].len == 0

proc wrapperShallowCheckCode*(info: WrapperLayerInfo,
    node: NimNode): NimNode =
  ## Identity/tag/constructor/index/child-count check for one
  ## wrapper node (unindexed: fixed index 0).
  var fixed = newNimNode(nnkBracket)
  for value in info.mapping.runtimeIndexedFamilyFixedIndices:
    fixed.add(newLit(value))
  var childCounts = newNimNode(nnkBracket)
  for positions in info.mapping
      .runtimeIndexedFamilyRecursiveArgumentPositions:
    childCounts.add(newLit(positions.len))
  newCall(bindSym"validateRuntimeIndexedFamilyValueShallow",
    node, newLit(0), fixed, childCounts)

proc wrapperNodeConstructCode*(info: WrapperLayerInfo,
    nodeType: NimNode, ctorIndex: int, sourceNode: NimNode,
    payloadFields, children: seq[NimNode]): NimNode =
  ## Rebuild a wrapper node of `nodeType` (the wrapper layout
  ## at a new parameter instantiation) from mapped payload
  ## fields and recursive children, carrying the source node's
  ## scalar arguments.
  let mapping = info.mapping
  var tupleExpr = newNimNode(nnkTupleConstr)
  for field in payloadFields: tupleExpr.add(field)
  var layoutTypes: seq[NimNode] = @[]
  var layoutType = nodeType[2]
  while layoutType.kind == nnkBracketExpr and
      layoutType.len == 3 and
      layoutType[0].kind in {nnkIdent, nnkSym} and
      $layoutType[0] == "RuntimeEither":
    layoutTypes.add(layoutType)
    layoutType = layoutType[2]
  var payloadExpr = tupleExpr
  if ctorIndex < layoutTypes.len:
    payloadExpr = newTree(nnkObjConstr, layoutTypes[ctorIndex],
      newTree(nnkExprColonExpr, ident"isA", newLit(true)),
      newTree(nnkExprColonExpr, ident"a", tupleExpr))
  for layer in countdown(ctorIndex - 1, 0):
    payloadExpr = newTree(nnkObjConstr, layoutTypes[layer],
      newTree(nnkExprColonExpr, ident"isA", newLit(false)),
      newTree(nnkExprColonExpr, ident"b", payloadExpr))
  var natArguments = newNimNode(nnkBracket)
  for position in 0 ..< mapping
      .runtimeIndexedFamilyArgumentCounts[ctorIndex]:
    if position in mapping
        .runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
      natArguments.add(newCall(
        bindSym"runtimeIndexedFamilyNatArgument",
        copyNimTree(sourceNode), newLit(position)))
    else:
      natArguments.add(newLit(-1))
  var childIndices = newNimNode(nnkBracket)
  for _ in children: childIndices.add(newLit(0))
  var init = newCall(newTree(nnkBracketExpr,
    bindSym"initRuntimeIndexedFamilyWithChildIndices",
    newLit(mapping.runtimeFamilyKey), copyNimTree(nodeType[2]),
    newLit(mapping.runtimeIndexedFamilyMaxChildren)),
    newLit(ctorIndex), newLit(0), payloadExpr,
    newTree(nnkPrefix, ident"@", natArguments),
    newTree(nnkPrefix, ident"@", childIndices))
  for child in children: init.add(child)
  init

proc containerPayloadExtractCode*(kind: int, raw: NimNode): NimNode =
  ## Erase a checked container value into its layout storage
  ## (#581): elements as `seq[RootRef]`, Sigma as a tuple of the
  ## other component and that seq. `raw` is the Option/List/Vec/
  ## Sigma value in its checked representation.
  let rawSym = genSym(nskLet, "containerPayloadRaw")
  var body = newStmtList(newLetStmt(rawSym, raw))
  let erasedSeqType = newTree(nnkBracketExpr, ident"seq", ident"RootRef")
  case kind
  of containerPayloadOption:
    body.add(newTree(nnkIfExpr,
      newTree(nnkElifBranch,
        newCall(ident"isSome", copyNimTree(rawSym)),
        newTree(nnkPrefix, ident"@",
          newTree(nnkBracket,
            newTree(nnkCast, ident"RootRef",
              newCall(ident"get", copyNimTree(rawSym)))))),
      newTree(nnkElse,
        newCall(newTree(nnkBracketExpr, ident"newSeq", ident"RootRef"),
          newLit(0)))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "containerPayloadElements")
    let elemSym = genSym(nskForVar, "containerPayloadElement")
    body.add(newTree(nnkVarSection,
      newIdentDefs(accSym, erasedSeqType,
        newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(rawSym),
      newStmtList(newCall(newDotExpr(accSym, ident"add"),
        newTree(nnkCast, ident"RootRef", copyNimTree(elemSym))))))
    body.add(accSym)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let memberIx = if kind == containerPayloadSigmaSecond: 1 else: 0
    let otherIx = 1 - memberIx
    var tupleExpr = newNimNode(nnkTupleConstr)
    if memberIx == 0:
      tupleExpr.add(newTree(nnkPrefix, ident"@",
        newTree(nnkBracket, newTree(nnkCast, ident"RootRef",
          newTree(nnkBracketExpr, copyNimTree(rawSym), newLit(0))))))
      tupleExpr.add(newTree(nnkBracketExpr, copyNimTree(rawSym),
        newLit(otherIx)))
    else:
      tupleExpr.add(newTree(nnkBracketExpr, copyNimTree(rawSym),
        newLit(otherIx)))
      tupleExpr.add(newTree(nnkPrefix, ident"@",
        newTree(nnkBracket, newTree(nnkCast, ident"RootRef",
          newTree(nnkBracketExpr, copyNimTree(rawSym), newLit(1))))))
    body.add(tupleExpr)
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $kind)
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerPayloadReconstructCode*(kind: int, stored,
    nodeType: NimNode): NimNode =
  ## Rebuild the checked container value from layout storage
  ## (#581), rejecting a forged element count for Option/Sigma.
  ## Element family/index validation is the caller's walk.
  let storedSym = genSym(nskLet, "containerPayloadStored")
  var body = newStmtList(newLetStmt(storedSym, stored))
  proc elementsOf(sym: NimNode): NimNode =
    if kind == containerPayloadSigmaSecond:
      newTree(nnkBracketExpr, copyNimTree(sym), newLit(1))
    elif kind == containerPayloadSigmaFirst:
      newTree(nnkBracketExpr, copyNimTree(sym), newLit(0))
    else:
      copyNimTree(sym)
  proc countCheck(elements: NimNode, exact: int): NimNode =
    newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=", newDotExpr(elements, ident"len"),
        newLit(exact)),
      newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family nested container payload " &
            "has the wrong element count"))))))
  case kind
  of containerPayloadOption:
    let elements = elementsOf(storedSym)
    body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident">", newDotExpr(copyNimTree(elements),
        ident"len"), newLit(1)),
      newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family nested container payload " &
            "has the wrong element count")))))))
    body.add(newTree(nnkIfExpr,
      newTree(nnkElifBranch,
        newTree(nnkInfix, ident"==",
          newDotExpr(copyNimTree(elements), ident"len"), newLit(0)),
        newCall(newTree(nnkBracketExpr, ident"none",
          copyNimTree(nodeType)))),
      newTree(nnkElse,
        newCall(ident"some", newTree(nnkCast, copyNimTree(nodeType),
          newTree(nnkBracketExpr, copyNimTree(elements), newLit(0)))))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "containerPayloadRebuilt")
    let elemSym = genSym(nskForVar, "containerPayloadElement")
    body.add(newTree(nnkVarSection,
      newIdentDefs(accSym,
        newTree(nnkBracketExpr, ident"seq", copyNimTree(nodeType)),
        newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
    body.add(newTree(nnkForStmt, elemSym, elementsOf(storedSym),
      newStmtList(newCall(newDotExpr(accSym, ident"add"),
        newTree(nnkCast, copyNimTree(nodeType),
          copyNimTree(elemSym))))))
    body.add(accSym)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let elements = elementsOf(storedSym)
    body.add(countCheck(copyNimTree(elements), 1))
    var tupleExpr = newNimNode(nnkTupleConstr)
    let member = newTree(nnkCast, copyNimTree(nodeType),
      newTree(nnkBracketExpr, copyNimTree(elements), newLit(0)))
    if kind == containerPayloadSigmaFirst:
      tupleExpr.add(member)
      tupleExpr.add(newTree(nnkBracketExpr, copyNimTree(storedSym),
        newLit(1)))
    else:
      tupleExpr.add(newTree(nnkBracketExpr, copyNimTree(storedSym),
        newLit(0)))
      tupleExpr.add(member)
    body.add(tupleExpr)
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $kind)
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerPayloadIhCode*(kind: int, field, nodeType,
    resultType: NimNode,
    foldElement: proc(elem: NimNode): NimNode): NimNode =
  ## Induction hypothesis for a nested container payload (#581):
  ## the container mapped over existential packages
  ## `Sig(p: Target idx, C idx p)` -- each element paired with
  ## its fold -- or, for Sigma, the member's fold directly.
  ## `foldElement` validates the element's family and index, so
  ## computing the IH eagerly rejects a wrong-index or
  ## wrong-family element before the method consumes the field.
  let packageType = newTree(nnkTupleTy,
    newIdentDefs(ident"field0", copyNimTree(nodeType), newEmptyNode()),
    newIdentDefs(ident"field1", copyNimTree(resultType),
      newEmptyNode()))
  case kind
  of containerPayloadOption:
    let fieldSym = genSym(nskLet, "containerIhField")
    newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newLetStmt(fieldSym, field),
      newTree(nnkIfExpr,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(fieldSym), ident"isSome"),
          newCall(ident"some", newTree(nnkTupleConstr,
            newDotExpr(copyNimTree(fieldSym), ident"get"),
            foldElement(newDotExpr(copyNimTree(fieldSym),
              ident"get"))))),
        newTree(nnkElse,
          newCall(newTree(nnkBracketExpr, ident"none",
            copyNimTree(packageType)))))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "containerIhPackages")
    let elemSym = genSym(nskForVar, "containerIhElement")
    newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
      newTree(nnkVarSection,
        newIdentDefs(accSym,
          newTree(nnkBracketExpr, ident"seq", packageType),
          newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))),
      newTree(nnkForStmt, elemSym, field,
        newStmtList(newCall(newDotExpr(accSym, ident"add"),
          newTree(nnkTupleConstr, copyNimTree(elemSym),
            foldElement(copyNimTree(elemSym)))))),
      accSym))
  of containerPayloadSigmaSecond:
    foldElement(newTree(nnkBracketExpr, field, newLit(1)))
  of containerPayloadSigmaFirst:
    foldElement(newTree(nnkBracketExpr, field, newLit(0)))
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $kind)


proc runtimeBoolIndexValue*(value: int): int
  ## Forward: defined below; deep container canonicalization
  ## binds it in generated code.

proc containerPayloadChainOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[int] =
  ## Layer chain of one container payload, or empty when the
  ## mapping predates chains (one-level form).
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadChains.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadChains[ctorIndex].len:
    mapping.runtimeIndexedFamilyContainerPayloadChains[ctorIndex][
      containerIx]
  else:
    @[]

proc containerPayloadChainOtherKindsOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[int] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds[
          ctorIndex].len:
    mapping
      .runtimeIndexedFamilyContainerPayloadChainSigmaOtherKinds[
        ctorIndex][containerIx]
  else:
    @[]

proc containerPayloadHoTeleOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[bool] =
  ## Higher-order leaf telescope kinds of one container payload
  ## (#581 container-of-HO); empty for a direct leaf.
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleIsBool.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleIsBool[
          ctorIndex].len:
    mapping.runtimeIndexedFamilyContainerPayloadHoTeleIsBool[
      ctorIndex][containerIx]
  else:
    @[]

proc containerPayloadChainVecLengthsOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[RuntimeNatIndexExpr] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadChainVecLengths.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadChainVecLengths[
          ctorIndex].len:
    mapping.runtimeIndexedFamilyContainerPayloadChainVecLengths[
      ctorIndex][containerIx]
  else:
    @[]

type EponymContainerBox* = ref object of RootObj
  ## Erased storage for one deeper container layer (#581): the
  ## inner container's elements (leaf nodes or further boxes)
  ## and, for a Sigma layer, the other component in canonical
  ## int form (Nat value, or Bool 0/1). The outermost layer
  ## keeps the original storage (`seq[RootRef]`, or a tuple for
  ## Sigma), so one-level layouts are unchanged.
  items*: seq[RootRef]
  other*: int

proc isContainerBox*(value: RootRef): bool =
  value of EponymContainerBox

proc containerSigmaPlaceholder*(layer: int): string =
  ## Placeholder name binding a Sigma layer's other component
  ## (canonical int) wherever a deep container's element index
  ## or Vec length expression is evaluated.
  "eponymContainerSigma" & $layer

proc nimNodeMentionsName*(node: NimNode, name: string): bool =
  ## Cheap pre-filter for shape-derived wrapper checks: most
  ## payload fields mention no Vec layer and need no shape
  ## parse at every guard generation (macro VM budget).
  if node.isNil: return false
  if node.kind in {nnkIdent, nnkSym} and $node == name:
    return true
  for child in node:
    if nimNodeMentionsName(child, name): return true
  false

proc wrapperSigmaPlaceholder*(layer: int): string =
  ## Placeholder name binding a wrapper member-container
  ## field's Sigma other component (canonical int) wherever
  ## an inner Vec length is evaluated (#581 dependent Sigma).
  ## A distinct namespace from `containerSigmaPlaceholder`:
  ## the leaf expected-index code inside the wrapper walk may
  ## read an enclosing container Sigma placeholder, and the
  ## field's own binder must not capture it.
  "eponymWrapperSigma" & $layer

proc wrapperFieldVecLengthCode*(shape: WrapperFieldShape,
    layer: int, mapping: HostRuntimeType, ctorIndex: int,
    wrapperNode: NimNode,
    sigmaPlaceholder: proc(layer: int): string =
      containerSigmaPlaceholder): NimNode =
  ## Evaluate a wrapper container field's Vec length from the
  ## wrapper node's stored scalar arguments (or an enclosing
  ## Sigma layer's placeholder, in the caller's placeholder
  ## namespace: erased recursive-container storage binds the
  ## container namespace, a checked member-container field
  ## the wrapper namespace). Nil when the length shape
  ## cannot be evaluated here; the caller fails closed.
  proc eval(node: NimNode): NimNode =
    if node.isNil:
      return nil
    if node.kind == nnkIntLit:
      return newLit(int(node.intVal))
    if node.kind in {nnkIdent, nnkSym}:
      if $node == "zero":
        return newLit(0)
      # Innermost enclosing Sigma binder wins: a nested
      # Sigma reusing the name shadows the outer binder.
      for sigmaLayer in countdown(layer - 1, 0):
        if shape.sigmaBinders[sigmaLayer] == $node and
            shape.chain[sigmaLayer] ==
              containerPayloadSigmaSecond:
          return ident(sigmaPlaceholder(sigmaLayer))
      for position, binderName in mapping
          .runtimeIndexedFamilyNatArgumentBinderNames[ctorIndex]:
        if binderName == $node and position in mapping
            .runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
          return newCall(
            bindSym"runtimeIndexedFamilyNatArgument",
            copyNimTree(wrapperNode), newLit(position))
      return nil
    var head = node
    var args: seq[NimNode] = @[]
    if head.kind in {nnkCall, nnkCommand} and head.len >= 2:
      for i in 1 ..< head.len: args.add(head[i])
      head = head[0]
    elif head.kind == nnkInfix and head.len == 3:
      args = @[head[1], head[2]]
      head = head[0]
    else:
      return nil
    if head.kind notin {nnkIdent, nnkSym}:
      return nil
    if $head == "suc" and args.len == 1:
      let inner = eval(args[0])
      if inner.isNil: return nil
      return newTree(nnkInfix, ident"+", inner, newLit(1))
    if $head in ["add", "+"] and args.len == 2:
      let left = eval(args[0])
      let right = eval(args[1])
      if left.isNil or right.isNil: return nil
      return newTree(nnkInfix, ident"+", left, right)
    if $head in ["mul", "*"] and args.len == 2:
      let left = eval(args[0])
      let right = eval(args[1])
      if left.isNil or right.isNil: return nil
      return newTree(nnkInfix, ident"*", left, right)
    nil
  eval(shape.vecLens[layer])

proc wrapperMemberContainerCheckCode*(shape: WrapperFieldShape,
    field: NimNode, mapping: HostRuntimeType,
    ctorIndex: int, wrapperNode: NimNode,
    nativeBool: bool): NimNode =
  ## Shape-derived length/canonical check of one checked
  ## member-container wrapper field (#581): Sigma other
  ## components bind their wrapper-namespace placeholder
  ## (canonical int) and each Vec layer's length checks
  ## against the enclosing Sigma binders and the wrapper
  ## node's stored scalar arguments. Leaves are not walked
  ## (the chain walk / typed guard owns them); this is the
  ## obligation the standalone wrapper boundary and the
  ## wrapper-payload callback must not skip for a dependent
  ## Sigma field (`Sig(m: Nat, Vec A m)`). Nil when a Vec
  ## length cannot be evaluated; the caller fails closed.
  ## A shape with no Vec layer has no length obligation
  ## (Sigma canonical domains are the scalar walk's job), so
  ## it emits nothing.
  if containerPayloadVec notin shape.chain:
    return newStmtList()
  proc canonical(otherKind: int, other: NimNode): NimNode =
    if otherKind == 1:
      if nativeBool:
        newCall(ident"ord", other)
      else:
        newCall(bindSym"runtimeBoolIndexValue", other)
    else:
      newCall(bindSym"natIndexAdd", other, newLit(0))
  proc walk(layer: int, value: NimNode): NimNode =
    if layer >= shape.chain.len:
      return newStmtList()
    let valueSym = genSym(nskLet, "wrapperMemberContainerCheck")
    var body = newStmtList(newLetStmt(valueSym, value))
    case shape.chain[layer]
    of containerPayloadOption:
      let inner = walk(layer + 1,
        newDotExpr(copyNimTree(valueSym), ident"get"))
      if inner.isNil: return nil
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newDotExpr(copyNimTree(valueSym), ident"isSome"),
        inner)))
    of containerPayloadList, containerPayloadVec:
      if shape.chain[layer] == containerPayloadVec:
        let lengthCode = wrapperFieldVecLengthCode(shape,
          layer, mapping, ctorIndex, wrapperNode,
          wrapperSigmaPlaceholder)
        if lengthCode.isNil: return nil
        body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newTree(nnkInfix, ident"!=",
            newDotExpr(copyNimTree(valueSym), ident"len"),
            lengthCode),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested-inductive " &
                "wrapper Vec member-container length does not " &
                "match its index")))))))
      let elemSym = genSym(nskForVar,
        "wrapperMemberContainerCheckElement")
      let inner = walk(layer + 1, copyNimTree(elemSym))
      if inner.isNil: return nil
      body.add(newTree(nnkForStmt, elemSym,
        copyNimTree(valueSym), inner))
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      let memberIx = if shape.chain[layer] ==
          containerPayloadSigmaSecond: 1 else: 0
      let other = newTree(nnkBracketExpr,
        copyNimTree(valueSym), newLit(1 - memberIx))
      if shape.chain[layer] == containerPayloadSigmaSecond:
        body.add(newLetStmt(
          ident(wrapperSigmaPlaceholder(layer)),
          canonical(shape.otherKinds[layer], other)))
      elif shape.otherKinds[layer] >= 0:
        body.add(newTree(nnkDiscardStmt,
          canonical(shape.otherKinds[layer], other)))
      let inner = walk(layer + 1,
        newTree(nnkBracketExpr, copyNimTree(valueSym),
          newLit(memberIx)))
      if inner.isNil: return nil
      body.add(inner)
    else:
      return nil
    newTree(nnkBlockStmt, newEmptyNode(), body)
  walk(0, field)

proc wrapperFieldMappedType*(shape: WrapperFieldShape,
    layer: int, leafType: NimNode, nativeBool: bool): NimNode =
  ## Checked type of a wrapper container field after mapping
  ## its leaves to `leafType` (packages for a member field,
  ## mapped wrapper nodes for a recursive field).
  if layer >= shape.chain.len:
    return copyNimTree(leafType)
  let inner = wrapperFieldMappedType(shape, layer + 1, leafType,
    nativeBool)
  case shape.chain[layer]
  of containerPayloadOption:
    newTree(nnkBracketExpr, bindSym"Option", inner)
  of containerPayloadList, containerPayloadVec:
    newTree(nnkBracketExpr, ident"seq", inner)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let otherType = if shape.otherKinds[layer] == 1 and
        nativeBool: ident"bool"
      else: ident"int"
    if shape.chain[layer] == containerPayloadSigmaSecond:
      newTree(nnkTupleTy,
        newIdentDefs(ident"field0", otherType, newEmptyNode()),
        newIdentDefs(ident"field1", inner, newEmptyNode()))
    else:
      newTree(nnkTupleTy,
        newIdentDefs(ident"field0", inner, newEmptyNode()),
        newIdentDefs(ident"field1", otherType, newEmptyNode()))
  else:
    raise newException(ValueError,
      "unknown wrapper container field kind " & $shape.chain[layer])

proc wrapperFieldMapCheckedCode*(shape: WrapperFieldShape,
    layer: int, value, leafType: NimNode, nativeBool: bool,
    mapLeaf: proc(elem: NimNode): NimNode): NimNode =
  ## Map a checked wrapper container field value leaf-wise
  ## (#581): Option/List/Vec layers rebuild around mapped
  ## elements, Sigma other components copy.
  if layer >= shape.chain.len:
    return mapLeaf(value)
  let valueSym = genSym(nskLet, "wrapperFieldValue")
  var body = newStmtList(newLetStmt(valueSym, value))
  case shape.chain[layer]
  of containerPayloadOption:
    body.add(newTree(nnkIfExpr,
      newTree(nnkElifBranch,
        newDotExpr(copyNimTree(valueSym), ident"isSome"),
        newCall(ident"some", wrapperFieldMapCheckedCode(shape,
          layer + 1, newDotExpr(copyNimTree(valueSym),
            ident"get"), leafType, nativeBool, mapLeaf))),
      newTree(nnkElse, newCall(newTree(nnkBracketExpr,
        ident"none", wrapperFieldMappedType(shape, layer + 1,
          leafType, nativeBool))))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "wrapperFieldMapped")
    let elemSym = genSym(nskForVar, "wrapperFieldElement")
    body.add(newTree(nnkVarSection, newIdentDefs(accSym,
      wrapperFieldMappedType(shape, layer, leafType, nativeBool),
      newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(valueSym),
      newStmtList(newCall(newDotExpr(accSym, ident"add"),
        wrapperFieldMapCheckedCode(shape, layer + 1,
          copyNimTree(elemSym), leafType, nativeBool, mapLeaf)))))
    body.add(accSym)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let memberIx = if shape.chain[layer] ==
        containerPayloadSigmaSecond: 1 else: 0
    let mapped = wrapperFieldMapCheckedCode(shape, layer + 1,
      newTree(nnkBracketExpr, copyNimTree(valueSym),
        newLit(memberIx)), leafType, nativeBool, mapLeaf)
    let other = newTree(nnkBracketExpr, copyNimTree(valueSym),
      newLit(1 - memberIx))
    var tupleExpr = newNimNode(nnkTupleConstr)
    if memberIx == 0:
      tupleExpr.add(mapped)
      tupleExpr.add(other)
    else:
      tupleExpr.add(other)
      tupleExpr.add(mapped)
    body.add(tupleExpr)
  else:
    raise newException(ValueError,
      "unknown wrapper container field kind " & $shape.chain[layer])
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerHoTelePlaceholder*(index: int): string =
  ## Placeholder name binding a container-of-higher-order leaf
  ## telescope argument (canonical int) wherever a deep
  ## container's element index expression is evaluated (#581).
  "eponymContainerHoTele" & $index

type EponymHoBox*[T] = ref object of RootObj
  ## Type-erased stored closure (#581 container-of-higher-order):
  ## a container element that is a function cannot spell its
  ## closure type in the shared layout, so the erased closure
  ## (`proc (tele carriers): RootRef {.closure.}`) boxes here.
  fn*: T


proc containerHoTeleCarrier*(teleIsBool, nativeBool: bool): NimNode =
  if teleIsBool and nativeBool: ident"bool" else: ident"int"

proc hoTeleCarrierAt*(carriers: seq[NimNode], teleIsBool: seq[bool],
    teleIx: int, nativeBool: bool): NimNode =
  ## Resolved carrier of telescope binder `teleIx`, falling back
  ## to the Nat/Bool carrier for mappings without descriptors.
  if teleIx < carriers.len and not carriers[teleIx].isNil:
    copyNimTree(carriers[teleIx])
  elif teleIx < teleIsBool.len and teleIsBool[teleIx] and
      nativeBool:
    ident"bool"
  else:
    ident"int"

proc containerHoLeafType*(hoTeleIsBool: seq[bool],
    nodeType: NimNode, nativeBool: bool,
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Checked host type of a container-of-higher-order leaf
  ## (#581): a closure over the telescope carriers producing a
  ## node (or, with `nodeType` = RootRef, the erased stored
  ## form).
  var formal = newNimNode(nnkFormalParams)
  formal.add(copyNimTree(nodeType))
  for teleIx, teleIsBool in hoTeleIsBool:
    formal.add(newIdentDefs(ident("hoArg" & $teleIx),
      hoTeleCarrierAt(hoTeleCarriers, hoTeleIsBool, teleIx,
        nativeBool),
      newEmptyNode()))
  newTree(nnkProcTy, formal, newTree(nnkPragma, ident"closure"))

proc containerHoBoxType*(hoTeleIsBool: seq[bool],
    nativeBool: bool,
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  newTree(nnkBracketExpr, bindSym"EponymHoBox",
    containerHoLeafType(hoTeleIsBool, ident"RootRef", nativeBool,
      hoTeleCarriers))

proc containerHoBoxCheckCode*(hoTeleIsBool: seq[bool],
    nativeBool: bool, erasedExpr: NimNode,
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Reject a forged container-of-HO leaf: nil, not the erased
  ## closure box, or a nil stored closure. The produced node
  ## cannot be validated without telescope arguments; read
  ## sites validate it per invocation.
  let boxType = containerHoBoxType(hoTeleIsBool, nativeBool,
    hoTeleCarriers)
  newTree(nnkIfStmt, newTree(nnkElifBranch,
    newTree(nnkInfix, ident"or",
      newCall(ident"isNil", copyNimTree(erasedExpr)),
      newTree(nnkInfix, ident"or",
        newTree(nnkPrefix, ident"not",
          newTree(nnkInfix, ident"of", copyNimTree(erasedExpr),
            copyNimTree(boxType))),
        newCall(ident"isNil",
          newDotExpr(newTree(nnkCast, boxType,
            copyNimTree(erasedExpr)), ident"fn")))),
    newStmtList(newTree(nnkRaiseStmt,
      newCall(bindSym"newException", ident"ValueError",
        newLit("runtime indexed-family nested container " &
          "higher-order payload element is not a stored " &
          "closure"))))))

proc teleDomainIsScalar*(desc: TeleDomainDesc): bool =
  desc.tree in ["nat", "bool"]

proc containerHoTeleBindings*(hoTeleIsBool: seq[bool],
    teleSyms: seq[NimNode], nativeBool: bool,
    hoTeleDomains: seq[TeleDomainDesc] = @[]): NimNode =
  ## Bind the deep-chain telescope placeholders (canonical int)
  ## for an expected-index expression evaluation (#581).
  ## Compound telescope binders have no scalar placeholder; an
  ## index mentioning one fails closed at the declaration.
  result = newStmtList()
  for teleIx, teleIsBool in hoTeleIsBool:
    if teleIx < hoTeleDomains.len and
        not teleDomainIsScalar(hoTeleDomains[teleIx]):
      continue
    var canonical: NimNode
    if teleIsBool and nativeBool:
      canonical = newCall(ident"ord", copyNimTree(teleSyms[teleIx]))
    elif teleIsBool:
      canonical = newCall(bindSym"runtimeBoolIndexValue",
        copyNimTree(teleSyms[teleIx]))
    else:
      canonical = newCall(bindSym"natIndexAdd",
        copyNimTree(teleSyms[teleIx]), newLit(0))
    result.add(newLetStmt(
      ident(containerHoTelePlaceholder(teleIx)), canonical))

proc teleDomainConstLength*(expr: RuntimeNatIndexExpr): int =
  ## Constant-fold a descriptor length; -1 when not constant.
  case expr.kind
  of rnieLiteral: expr.literal
  of rnieSuc:
    if expr.operand.isNil: -1
    else:
      let v = teleDomainConstLength(expr.operand[])
      if v < 0: -1 else: v + 1
  of rnieAdd, rnieMul, rnieMin:
    if expr.left.isNil or expr.right.isNil: return -1
    let a = teleDomainConstLength(expr.left[])
    let b = teleDomainConstLength(expr.right[])
    if a < 0 or b < 0: -1
    elif expr.kind == rnieAdd: a + b
    elif expr.kind == rnieMul: a * b
    else: min(a, b)
  else: -1

proc teleDomainCarrier*(desc: TeleDomainDesc, nativeBool: bool,
    appCarrier: proc(name: string,
      children: seq[NimNode]): NimNode): NimNode =
  ## Host carrier of a telescope domain (#581), matching the
  ## representation machinery: literal-length Vec is a fixed
  ## array, other Vec/List a seq, Sigma a tuple, a function
  ## domain a flattened closure type, a uniform parameter its
  ## layout placeholder. `appCarrier` resolves a mapped
  ## record/datatype application name (nil when unmapped).
  var pos = 0
  var vecIx = 0
  proc parse(): NimNode =
    var name = ""
    while pos < desc.tree.len and
        desc.tree[pos] notin {'(', ',', ')'}:
      name.add(desc.tree[pos])
      inc pos
    var children: seq[NimNode] = @[]
    var appName = ""
    var myVecIx = -1
    if name == "vec":
      myVecIx = vecIx
      inc vecIx
    if pos < desc.tree.len and desc.tree[pos] == '(':
      inc pos
      if name == "app":
        while pos < desc.tree.len and desc.tree[pos] != ',' and
            desc.tree[pos] != ')':
          appName.add(desc.tree[pos])
          inc pos
        if pos < desc.tree.len and desc.tree[pos] == ',':
          inc pos
          while true:
            children.add(parse())
            if pos < desc.tree.len and desc.tree[pos] == ',':
              inc pos
            else: break
      elif name == "param":
        var digits = ""
        while pos < desc.tree.len and desc.tree[pos] != ')':
          digits.add(desc.tree[pos])
          inc pos
        result = ident(indexedFamilyParameterPlaceholder(
          parseInt(digits)))
        if pos < desc.tree.len: inc pos
        return
      else:
        while true:
          children.add(parse())
          if pos < desc.tree.len and desc.tree[pos] == ',':
            inc pos
          else: break
      if pos < desc.tree.len and desc.tree[pos] == ')':
        inc pos
    case name
    of "nat": ident"int"
    of "bool":
      if nativeBool: ident"bool" else: ident"int"
    of "unit": newNimNode(nnkTupleTy)
    of "list":
      newTree(nnkBracketExpr, ident"seq", children[0])
    of "vec":
      let lenExpr = if myVecIx >= 0 and
          myVecIx < desc.vecLengths.len:
          desc.vecLengths[myVecIx]
        else: RuntimeNatIndexExpr(kind: rnieLiteral, literal: -1)
      # A telescope domain is a nested callback position, so
      # the Vec carrier is always seq (the length is validated
      # per invocation), matching the representation machinery.
      discard teleDomainConstLength(lenExpr)
      newTree(nnkBracketExpr, ident"seq", children[0])
    of "option":
      newTree(nnkBracketExpr, bindSym"Option", children[0])
    of "sigma":
      var tup = newNimNode(nnkTupleConstr)
      tup.add(children[0])
      tup.add(children[1])
      tup
    of "func":
      # Flatten nested function codomains like nimReprType.
      var doms = @[children[0]]
      var cod = children[1]
      while cod.kind == nnkProcTy and cod.len > 0 and
          cod[0].kind == nnkFormalParams:
        for i in 1 ..< cod[0].len:
          doms.add(cod[0][i][^2])
        cod = cod[0][0]
      var formal = newNimNode(nnkFormalParams)
      formal.add(cod)
      for i, dom in doms:
        formal.add(newIdentDefs(ident("teleFnArg" & $i), dom,
          newEmptyNode()))
      newTree(nnkProcTy, formal,
        newTree(nnkPragma, ident"closure"))
    of "app":
      if appCarrier.isNil: nil
      else: appCarrier(appName, children)
    else: nil
  parse()

proc teleDomainCheckCode*(desc: TeleDomainDesc, value: NimNode,
    nativeBool: bool, lengthCodes: seq[NimNode]): NimNode =
  ## Invocation-time validation of one telescope argument
  ## (#581): Nat leaves canonical, Bool leaves canonical when
  ## carried as int, Vec lengths against `lengthCodes` (one per
  ## `vec` node in preorder, nil to skip), containers walked.
  ## Function and mapped-record domains cannot be inspected and
  ## pass (the produced node is still validated). Raises
  ## ValueError on a forged argument.
  var pos = 0
  var vecIx = 0
  var counter = 0
  proc raiseCheck(msg: string): NimNode =
    newTree(nnkRaiseStmt, newCall(bindSym"newException",
      ident"ValueError", newLit(msg)))
  proc parse(value: NimNode, path: string): NimNode =
    var name = ""
    while pos < desc.tree.len and
        desc.tree[pos] notin {'(', ',', ')'}:
      name.add(desc.tree[pos])
      inc pos
    # Children are parsed lazily per kind below because Sigma
    # must bind its placeholder between the two components.
    case name
    of "nat":
      newTree(nnkDiscardStmt, newCall(bindSym"natIndexAdd",
        copyNimTree(value), newLit(0)))
    of "bool":
      if nativeBool: newStmtList()
      else: newTree(nnkDiscardStmt,
        newCall(bindSym"runtimeBoolIndexValue",
          copyNimTree(value)))
    of "unit", "param":
      if pos < desc.tree.len and desc.tree[pos] == '(':
        var depth = 0
        while pos < desc.tree.len:
          if desc.tree[pos] == '(': inc depth
          elif desc.tree[pos] == ')':
            dec depth
            if depth == 0:
              inc pos
              break
          inc pos
      newStmtList()
    of "app", "func":
      if pos < desc.tree.len and desc.tree[pos] == '(':
        var depth = 0
        while pos < desc.tree.len:
          if desc.tree[pos] == '(': inc depth
          elif desc.tree[pos] == ')':
            dec depth
            if depth == 0:
              inc pos
              break
          inc pos
      newStmtList()
    of "list", "vec", "option":
      inc pos # '('
      let myVecIx = vecIx
      if name == "vec": inc vecIx
      inc counter
      let elemSym = genSym(
        if name == "option": nskLet else: nskForVar,
        "teleDomainElem" & $counter)
      var body = newStmtList()
      if name == "vec" and myVecIx < lengthCodes.len and
          not lengthCodes[myVecIx].isNil:
        body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newTree(nnkInfix, ident"!=",
            newDotExpr(copyNimTree(value), ident"len"),
            copyNimTree(lengthCodes[myVecIx])),
          newStmtList(raiseCheck(
            "runtime indexed-family higher-order telescope Vec " &
            "argument length does not match its index")))))
      let elemCheck = parse(elemSym, path & "e")
      if pos < desc.tree.len and desc.tree[pos] == ')':
        inc pos
      if name == "option":
        body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newCall(bindSym"isSome", copyNimTree(value)),
          newStmtList(newLetStmt(elemSym,
            newCall(bindSym"get", copyNimTree(value))),
            elemCheck))))
      else:
        body.add(newTree(nnkForStmt, elemSym,
          copyNimTree(value), newStmtList(elemCheck)))
      body
    of "sigma":
      inc pos # '('
      var body = newStmtList()
      let first = newTree(nnkBracketExpr, copyNimTree(value),
        newLit(0))
      body.add(parse(first, path & "a"))
      if pos < desc.tree.len and desc.tree[pos] == ',':
        inc pos
      # Bind the Sigma placeholder (canonical int) when a Vec
      # length in the second component mentions the binder.
      proc mentionsPlaceholder(expr: RuntimeNatIndexExpr,
          name: string): bool =
        if expr.kind == rniePlaceholder:
          return expr.placeholderName == name
        case expr.kind
        of rnieSuc, rnieNot:
          not expr.operand.isNil and
            mentionsPlaceholder(expr.operand[], name)
        of rnieAdd, rnieMul, rnieMin:
          (not expr.left.isNil and
            mentionsPlaceholder(expr.left[], name)) or
          (not expr.right.isNil and
            mentionsPlaceholder(expr.right[], name))
        of rnieIf:
          (not expr.condition.isNil and
            mentionsPlaceholder(expr.condition[], name)) or
          (not expr.thenIndex.isNil and
            mentionsPlaceholder(expr.thenIndex[], name)) or
          (not expr.elseIndex.isNil and
            mentionsPlaceholder(expr.elseIndex[], name))
        of rnieCall:
          for arg in expr.callArgs:
            if not arg.isNil and mentionsPlaceholder(arg[], name):
              return true
          false
        of rnieConstructor:
          for arg in expr.ctorArgs:
            if not arg.isNil and mentionsPlaceholder(arg[], name):
              return true
          not expr.ctorLength.isNil and
            mentionsPlaceholder(expr.ctorLength[], name)
        of rnieElim:
          for child in [expr.elimZero, expr.elimStep,
              expr.elimScrut, expr.elimLength]:
            if not child.isNil and
                mentionsPlaceholder(child[], name):
              return true
          false
        else: false
      var needsPlaceholder = false
      for lenExpr in desc.vecLengths:
        if mentionsPlaceholder(lenExpr,
            "eponymTeleSigma" & path):
          needsPlaceholder = true
      if needsPlaceholder:
        body.add(newLetStmt(ident("eponymTeleSigma" & path),
          newCall(bindSym"natIndexAdd", copyNimTree(first),
            newLit(0))))
      let second = newTree(nnkBracketExpr, copyNimTree(value),
        newLit(1))
      body.add(parse(second, path & "b"))
      if pos < desc.tree.len and desc.tree[pos] == ')':
        inc pos
      body
    else:
      newStmtList()
  parse(value, "")

proc hoPayloadPresentClosureCode*(field: NimNode,
    teleIsBool: seq[bool], teleDomains: seq[TeleDomainDesc],
    nativeBool: bool, resultType: NimNode,
    validateProduced: proc(produced: NimNode,
      teleSyms: seq[NimNode]): NimNode,
    teleCarriers: seq[NimNode] = @[],
    castProduced: NimNode = nil,
    castResult: NimNode = nil): NimNode =
  ## Present a stored higher-order payload closure (#581) as a
  ## validating closure: a nil stored closure rejects when the
  ## field is read, each invocation's telescope arguments
  ## check their scalar domains (a negative Nat or
  ## noncanonical Bool argument rejects before the stored
  ## closure runs), and the produced value passes through
  ## `validateProduced` (family/index, scalar-domain, or
  ## external-family validation) before it escapes.
  ## `castProduced` casts the stored closure's result (the
  ## erased `RootRef` of a family target) to the checked type.
  let storedSym = genSym(nskLet, "hoPayloadStored")
  var teleSyms: seq[NimNode] = @[]
  var formal = newNimNode(nnkFormalParams)
  formal.add(copyNimTree(resultType))
  for teleIx, isBool in teleIsBool:
    let teleSym = genSym(nskParam, "hoPayloadArg" & $teleIx)
    teleSyms.add(teleSym)
    formal.add(newIdentDefs(teleSym,
      hoTeleCarrierAt(teleCarriers, teleIsBool, teleIx,
        nativeBool),
      newEmptyNode()))
  var body = newStmtList()
  for teleIx, desc in teleDomains:
    if teleIx >= teleSyms.len: break
    case desc.tree
    of "nat":
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"<", copyNimTree(teleSyms[teleIx]),
          newLit(0)),
        newStmtList(newTree(nnkRaiseStmt,
          newCall(bindSym"newException", ident"ValueError",
            newLit("runtime indexed-family higher-order " &
              "payload Nat argument is negative")))))))
    of "bool":
      if not nativeBool:
        body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newTree(nnkInfix, ident"notin",
            copyNimTree(teleSyms[teleIx]),
            newTree(nnkCurly, newLit(0), newLit(1))),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family higher-order " &
                "payload Bool argument is not canonical")))))))
    of "unit":
      discard
    else:
      # Compound telescope domain: the shared domain walk
      # (Vec lengths unchecked here; a non-recursive target's
      # telescope is scalar-only by descriptor admission).
      var lengthCodes: seq[NimNode] = @[]
      for _ in desc.vecLengths: lengthCodes.add(nil)
      body.add(teleDomainCheckCode(desc,
        copyNimTree(teleSyms[teleIx]), nativeBool, lengthCodes))
  var call = newCall(copyNimTree(storedSym))
  for teleSym in teleSyms: call.add(copyNimTree(teleSym))
  if not castProduced.isNil:
    call = newTree(nnkCast, copyNimTree(castProduced), call)
  let producedSym = genSym(nskLet, "hoPayloadProduced")
  body.add(newLetStmt(producedSym, call))
  if not validateProduced.isNil:
    let validation = validateProduced(producedSym, teleSyms)
    if not validation.isNil:
      if validation.kind == nnkStmtList:
        for stmtIx in 0 ..< validation.len:
          let stmt = validation[stmtIx]
          # A leaf-wrap body ends with the produced value
          # itself; the closure returns it below.
          if stmtIx == validation.len - 1 and
              stmt.kind in {nnkIdent, nnkSym}:
            continue
          body.add(stmt)
      else:
        body.add(validation)
  body.add(if castResult.isNil: producedSym
    else: newTree(nnkCast, copyNimTree(castResult),
      producedSym))
  newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
    newLetStmt(storedSym, field),
    hoPayloadNilCheckCode(storedSym),
    newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
      newEmptyNode(), formal,
      newTree(nnkPragma, ident"closure"), newEmptyNode(),
      body)))

proc hoIndexExprTelePlaceholders*(expr: RuntimeNatIndexExpr,
    fieldPosition: int,
    teleIsBool: seq[bool]): RuntimeNatIndexExpr =
  ## Rewrite a higher-order payload's descriptor index
  ## expression (#581) so telescope argument leaves
  ## (positions at or after the field's constructor
  ## position) become `eponymWrapperHoTele<i>` placeholders
  ## the presenting closure binds per invocation; earlier
  ## constructor arguments keep reading the stored node.
  proc rewrite(child: ref RuntimeNatIndexExpr):
      ref RuntimeNatIndexExpr =
    if child.isNil: return nil
    result = new RuntimeNatIndexExpr
    result[] = hoIndexExprTelePlaceholders(child[],
      fieldPosition, teleIsBool)
  case expr.kind
  of rnieArgument:
    let teleIx = expr.argumentPosition - fieldPosition
    if teleIx >= 0 and teleIx < teleIsBool.len:
      return RuntimeNatIndexExpr(kind: rniePlaceholder,
        placeholderName: "eponymWrapperHoTele" & $teleIx,
        placeholderIsBool: teleIsBool[teleIx])
    expr
  of rnieSuc, rnieNot:
    var rewritten = expr
    rewritten.operand = rewrite(expr.operand)
    rewritten
  of rnieAdd, rnieMul, rnieMin:
    var rewritten = expr
    rewritten.left = rewrite(expr.left)
    rewritten.right = rewrite(expr.right)
    rewritten
  of rnieIf:
    var rewritten = expr
    rewritten.condition = rewrite(expr.condition)
    rewritten.thenIndex = rewrite(expr.thenIndex)
    rewritten.elseIndex = rewrite(expr.elseIndex)
    rewritten
  of rnieCall:
    var rewritten = expr
    rewritten.callArgs = @[]
    for arg in expr.callArgs:
      rewritten.callArgs.add(rewrite(arg))
    rewritten
  of rnieElim:
    var rewritten = expr
    rewritten.elimZero = rewrite(expr.elimZero)
    rewritten.elimStep = rewrite(expr.elimStep)
    rewritten.elimScrut = rewrite(expr.elimScrut)
    rewritten.elimLength = rewrite(expr.elimLength)
    rewritten
  of rnieConstructor:
    var rewritten = expr
    rewritten.ctorArgs = @[]
    for arg in expr.ctorArgs:
      rewritten.ctorArgs.add(rewrite(arg))
    rewritten.ctorLength = rewrite(expr.ctorLength)
    rewritten
  else:
    expr

proc hoScalarResultCheckCode*(targetName: string,
    produced: NimNode, nativeBool: bool): NimNode =
  ## Canonical-domain check of a scalar higher-order payload's
  ## produced value (#581): a negative Nat or noncanonical
  ## Bool-as-int result rejects per invocation.
  if targetName == "Nat":
    newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"<", copyNimTree(produced),
        newLit(0)),
      newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family higher-order payload " &
            "produced a negative Nat"))))))
  elif targetName == "Bool" and not nativeBool:
    newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"notin", copyNimTree(produced),
        newTree(nnkCurly, newLit(0), newLit(1))),
      newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family higher-order payload " &
            "produced a noncanonical Bool"))))))
  else:
    newStmtList()

proc hoTeleDomainsOf*(mapping: HostRuntimeType, ctorIndex,
    hoIx: int): seq[TeleDomainDesc] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyHoPayloadTeleDomains.len and
      hoIx < mapping.runtimeIndexedFamilyHoPayloadTeleDomains[
        ctorIndex].len:
    mapping.runtimeIndexedFamilyHoPayloadTeleDomains[ctorIndex][
      hoIx]
  else: @[]

proc hoTeleCarriersOf*(mapping: HostRuntimeType, ctorIndex,
    hoIx: int): seq[NimNode] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyHoPayloadTeleCarriers.len and
      hoIx < mapping.runtimeIndexedFamilyHoPayloadTeleCarriers[
        ctorIndex].len:
    mapping.runtimeIndexedFamilyHoPayloadTeleCarriers[ctorIndex][
      hoIx]
  else: @[]

proc containerHoTeleDomainsOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[TeleDomainDesc] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleDomains.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleDomains[
          ctorIndex].len:
    mapping.runtimeIndexedFamilyContainerPayloadHoTeleDomains[
      ctorIndex][containerIx]
  else: @[]

proc containerHoTeleCarriersOf*(mapping: HostRuntimeType,
    ctorIndex, containerIx: int): seq[NimNode] =
  if ctorIndex < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleCarriers.len and
      containerIx < mapping
        .runtimeIndexedFamilyContainerPayloadHoTeleCarriers[
          ctorIndex].len:
    mapping.runtimeIndexedFamilyContainerPayloadHoTeleCarriers[
      ctorIndex][containerIx]
  else: @[]


proc containerOtherCarrier*(otherKind: int, nativeBool: bool): NimNode =
  if otherKind == 1 and nativeBool: ident"bool" else: ident"int"

proc containerChainLayerType*(chain, otherKinds: seq[int],
    layer: int, nodeType: NimNode, nativeBool: bool,
    hoTeleIsBool: seq[bool] = @[],
    wrappers: seq[WrapperLayerInfo] = @[],
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Checked host type of the value at `layer` of a container
  ## chain (layer == chain.len is the leaf node type, or the
  ## higher-order leaf closure type).
  if layer >= chain.len:
    if hoTeleIsBool.len > 0:
      return containerHoLeafType(hoTeleIsBool, nodeType,
        nativeBool, hoTeleCarriers)
    return copyNimTree(nodeType)
  let inner = containerChainLayerType(chain, otherKinds,
    layer + 1, nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers)
  case chain[layer]
  of containerPayloadWrapper:
    let info = wrapperInfoAt(wrappers, layer)
    if info.name.len == 0 or info.mapping.isNil or info.mapping.eponymName.len == 0:
      raise newException(ValueError,
        "runtimeIndexedFamily nested-inductive wrapper layer " &
        "has no mapped wrapper family; declare " &
        "runtimeIndexedFamily for the wrapper before this family")
    wrapperLayerType(info, inner, nativeBool)
  of containerPayloadOption:
    newTree(nnkBracketExpr, bindSym"Option", inner)
  of containerPayloadList, containerPayloadVec:
    newTree(nnkBracketExpr, ident"seq", inner)
  of containerPayloadSigmaSecond:
    newTree(nnkTupleTy,
      newIdentDefs(ident"field0",
        containerOtherCarrier(otherKinds[layer], nativeBool),
        newEmptyNode()),
      newIdentDefs(ident"field1", inner, newEmptyNode()))
  of containerPayloadSigmaFirst:
    newTree(nnkTupleTy,
      newIdentDefs(ident"field0", inner, newEmptyNode()),
      newIdentDefs(ident"field1",
        containerOtherCarrier(otherKinds[layer], nativeBool),
        newEmptyNode()))
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $chain[layer])

proc containerChainIhType*(chain, otherKinds: seq[int],
    layer: int, nodeType, resultType: NimNode,
    nativeBool: bool, hoTeleIsBool: seq[bool] = @[],
    wrappers: seq[WrapperLayerInfo] = @[],
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Induction-hypothesis host type at `layer`: Option/List/Vec
  ## layers map over packages of the inner value and its
  ## hypothesis; a Sigma layer is the inner hypothesis; a
  ## higher-order leaf's hypothesis is a closure over the
  ## telescope producing the motive result.
  if layer >= chain.len:
    if hoTeleIsBool.len > 0:
      return containerHoLeafType(hoTeleIsBool, resultType,
        nativeBool, hoTeleCarriers)
    return copyNimTree(resultType)
  case chain[layer]
  of containerPayloadOption, containerPayloadList,
      containerPayloadVec, containerPayloadWrapper:
    let packageType = newTree(nnkTupleTy,
      newIdentDefs(ident"field0",
        containerChainLayerType(chain, otherKinds, layer + 1,
          nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
        newEmptyNode()),
      newIdentDefs(ident"field1",
        containerChainIhType(chain, otherKinds, layer + 1,
          nodeType, resultType, nativeBool, hoTeleIsBool,
          wrappers, hoTeleCarriers),
        newEmptyNode()))
    if chain[layer] == containerPayloadWrapper:
      let info = wrapperInfoAt(wrappers, layer)
      if info.name.len == 0 or info.mapping.isNil or info.mapping.eponymName.len == 0:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper layer " &
          "has no mapped wrapper family; declare " &
          "runtimeIndexedFamily for the wrapper before this family")
      wrapperLayerType(info, packageType, nativeBool)
    elif chain[layer] == containerPayloadOption:
      newTree(nnkBracketExpr, bindSym"Option", packageType)
    else:
      newTree(nnkBracketExpr, ident"seq", packageType)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    containerChainIhType(chain, otherKinds, layer + 1,
      nodeType, resultType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers)
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $chain[layer])

proc containerOtherCanonicalCode*(otherKind: int, nativeBool: bool,
    other: NimNode): NimNode =
  ## Canonical int form of a Sigma other component, validating
  ## its scalar domain.
  if otherKind == 1:
    if nativeBool:
      newCall(ident"ord", other)
    else:
      newCall(bindSym"runtimeBoolIndexValue", other)
  else:
    newCall(bindSym"natIndexAdd", other, newLit(0))

proc containerOtherFromCanonicalCode(otherKind: int,
    nativeBool: bool, canonical: NimNode): NimNode =
  ## Checked carrier from a boxed Sigma other component,
  ## rejecting a noncanonical forged value.
  let sym = genSym(nskLet, "containerSigmaOther")
  var body = newStmtList(newLetStmt(sym, canonical))
  let invalid = if otherKind == 1:
      newTree(nnkInfix, ident"notin", copyNimTree(sym),
        newTree(nnkCurly, newLit(0), newLit(1)))
    else:
      newTree(nnkInfix, ident"<", copyNimTree(sym), newLit(0))
  body.add(newTree(nnkIfStmt, newTree(nnkElifBranch, invalid,
    newStmtList(newTree(nnkRaiseStmt,
      newCall(bindSym"newException", ident"ValueError",
        newLit("runtime indexed-family nested container Sigma " &
          "other component is not canonical")))))))
  body.add(if otherKind == 1 and nativeBool:
      newTree(nnkInfix, ident"!=", copyNimTree(sym), newLit(0))
    else:
      copyNimTree(sym))
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerPayloadExtractChainCode*(chain, otherKinds: seq[int],
    raw: NimNode, nativeBool: bool,
    hoTeleIsBool: seq[bool] = @[],
    wrappers: seq[WrapperLayerInfo] = @[],
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Erase a checked deep container value into layout storage
  ## (#581): the outermost layer as `seq[RootRef]` (Sigma: a
  ## tuple of the other component and that seq), deeper layers
  ## boxed. `raw` is the container value in its checked
  ## representation.
  proc erased(layer: int, value: NimNode): NimNode =
    ## One element below the outermost layer, as RootRef.
    if layer >= chain.len:
      if hoTeleIsBool.len == 0:
        return newTree(nnkCast, ident"RootRef", value)
      # Higher-order leaf (#581): erase the produced node type
      # and box the closure for the shared layout.
      let rawSym = genSym(nskLet, "containerHoRaw")
      var teleSyms: seq[NimNode] = @[]
      var formal = newNimNode(nnkFormalParams)
      formal.add(ident"RootRef")
      for teleIx, teleIsBool in hoTeleIsBool:
        let teleSym = genSym(nskParam,
          "containerHoArg" & $teleIx)
        teleSyms.add(teleSym)
        formal.add(newIdentDefs(teleSym,
          hoTeleCarrierAt(hoTeleCarriers, hoTeleIsBool, teleIx,
            nativeBool),
          newEmptyNode()))
      var call = newCall(copyNimTree(rawSym))
      for teleSym in teleSyms: call.add(copyNimTree(teleSym))
      let boxType = containerHoBoxType(hoTeleIsBool, nativeBool, hoTeleCarriers)
      let boxSym = genSym(nskVar, "containerHoBox")
      return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
        newLetStmt(rawSym, value),
        newTree(nnkVarSection, newIdentDefs(boxSym,
          copyNimTree(boxType), newCall(copyNimTree(boxType)))),
        newAssignment(newDotExpr(boxSym, ident"fn"),
          newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
            newEmptyNode(), formal,
            newTree(nnkPragma, ident"closure"), newEmptyNode(),
            newStmtList(newTree(nnkCast, ident"RootRef", call)))),
        newTree(nnkCast, ident"RootRef", boxSym)))
    if chain[layer] == containerPayloadWrapper:
      # Nested-inductive wrapper (#581): the wrapper node is
      # stored as-is, type-erased; its member fields hold the
      # inner layer's checked representation.
      return newTree(nnkCast, ident"RootRef", value)
    let rawSym = genSym(nskLet, "containerChainRaw")
    var body = newStmtList(newLetStmt(rawSym, value))
    let boxSym = genSym(nskVar, "containerChainBox")
    body.add(newTree(nnkVarSection, newIdentDefs(boxSym,
      bindSym"EponymContainerBox",
      newCall(bindSym"EponymContainerBox"))))
    case chain[layer]
    of containerPayloadOption:
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newCall(ident"isSome", copyNimTree(rawSym)),
        newStmtList(newAssignment(
          newDotExpr(boxSym, ident"items"),
          newTree(nnkPrefix, ident"@",
            newTree(nnkBracket, erased(layer + 1,
              newCall(ident"get", copyNimTree(rawSym))))))))))
    of containerPayloadList, containerPayloadVec:
      let elemSym = genSym(nskForVar, "containerChainElement")
      body.add(newTree(nnkForStmt, elemSym, copyNimTree(rawSym),
        newStmtList(newCall(
          newDotExpr(newDotExpr(boxSym, ident"items"), ident"add"),
          erased(layer + 1, copyNimTree(elemSym))))))
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      let memberIx = if chain[layer] == containerPayloadSigmaSecond:
          1 else: 0
      body.add(newAssignment(newDotExpr(boxSym, ident"other"),
        containerOtherCanonicalCode(otherKinds[layer], nativeBool,
          newTree(nnkBracketExpr, copyNimTree(rawSym),
            newLit(1 - memberIx)))))
      body.add(newAssignment(newDotExpr(boxSym, ident"items"),
        newTree(nnkPrefix, ident"@", newTree(nnkBracket,
          erased(layer + 1, newTree(nnkBracketExpr,
            copyNimTree(rawSym), newLit(memberIx)))))))
    else:
      raise newException(ValueError,
        "unknown nested container payload kind " & $chain[layer])
    body.add(newTree(nnkCast, ident"RootRef", boxSym))
    newTree(nnkBlockExpr, newEmptyNode(), body)
  let rawSym = genSym(nskLet, "containerChainRaw")
  var body = newStmtList(newLetStmt(rawSym, raw))
  case chain[0]
  of containerPayloadWrapper:
    body.add(newTree(nnkPrefix, ident"@",
      newTree(nnkBracket,
        newTree(nnkCast, ident"RootRef", copyNimTree(rawSym)))))
  of containerPayloadOption:
    body.add(newTree(nnkIfExpr,
      newTree(nnkElifBranch,
        newCall(ident"isSome", copyNimTree(rawSym)),
        newTree(nnkPrefix, ident"@",
          newTree(nnkBracket, erased(1,
            newCall(ident"get", copyNimTree(rawSym)))))),
      newTree(nnkElse,
        newCall(newTree(nnkBracketExpr, ident"newSeq", ident"RootRef"),
          newLit(0)))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "containerChainElements")
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkVarSection, newIdentDefs(accSym,
      newTree(nnkBracketExpr, ident"seq", ident"RootRef"),
      newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(rawSym),
      newStmtList(newCall(newDotExpr(accSym, ident"add"),
        erased(1, copyNimTree(elemSym))))))
    body.add(accSym)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let memberIx = if chain[0] == containerPayloadSigmaSecond: 1
      else: 0
    var tupleExpr = newNimNode(nnkTupleConstr)
    let elements = newTree(nnkPrefix, ident"@",
      newTree(nnkBracket, erased(1, newTree(nnkBracketExpr,
        copyNimTree(rawSym), newLit(memberIx)))))
    let other = newTree(nnkBracketExpr, copyNimTree(rawSym),
      newLit(1 - memberIx))
    if memberIx == 0:
      tupleExpr.add(elements)
      tupleExpr.add(other)
    else:
      tupleExpr.add(other)
      tupleExpr.add(elements)
    body.add(tupleExpr)
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $chain[0])
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerWrongCountRaise(): NimNode =
  newTree(nnkRaiseStmt, newCall(bindSym"newException",
    ident"ValueError",
    newLit("runtime indexed-family nested container payload " &
      "has the wrong element count")))

proc containerPayloadReconstructChainCode*(chain,
    otherKinds: seq[int], stored, nodeType: NimNode,
    nativeBool: bool, hoTeleIsBool: seq[bool] = @[],
    wrapLeaf: proc(produced: NimNode,
      teleSyms: seq[NimNode]): NimNode = nil,
    wrappers: seq[WrapperLayerInfo] = @[],
    hoTeleCarriers: seq[NimNode] = @[],
    wrapWrapperHo: proc(info: WrapperLayerInfo, node: NimNode,
      ctorIndex, fieldIndex: int, field: NimNode): NimNode =
        nil): NimNode =
  ## Rebuild the checked deep container value from layout
  ## storage (#581), rejecting forged counts and noncanonical
  ## Sigma other components. Element family/index validation
  ## is the caller's walk (the fold's IH, the boundary
  ## validator, or the codec's expected index). A wrapper
  ## layer carrying higher-order payload fields (#581:
  ## `Nat -> A`, `Nat -> Nat`, `Nat -> Fam (suc zero)`)
  ## rebuilds its node with each closure presented as a
  ## validating closure -- the member closure's produced
  ## node through `wrapLeaf`, the scalar closure's produced
  ## scalar through its canonical-domain check, the external
  ## closure through the caller's `wrapWrapperHo` (its
  ## descriptor-index machinery); a nil stored closure
  ## rejects at rebuild.
  proc boxOf(erasedExpr: NimNode): tuple[sym: NimNode,
      body: NimNode] =
    let sym = genSym(nskLet, "containerChainBox")
    let body = newStmtList(
      newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"or",
          newCall(ident"isNil", copyNimTree(erasedExpr)),
          newTree(nnkPrefix, ident"not",
            newCall(bindSym"isContainerBox",
              copyNimTree(erasedExpr)))),
        newStmtList(newTree(nnkRaiseStmt,
          newCall(bindSym"newException", ident"ValueError",
            newLit("runtime indexed-family nested container " &
              "payload element is not a container box")))))),
      newLetStmt(sym, newTree(nnkCast,
        bindSym"EponymContainerBox", erasedExpr)))
    (sym, body)
  proc rebuilt(layer: int, erasedExpr: NimNode): NimNode =
    if layer >= chain.len:
      if hoTeleIsBool.len == 0:
        return newTree(nnkCast, copyNimTree(nodeType), erasedExpr)
      # Higher-order leaf (#581): unbox the erased closure and
      # wrap it so each invocation's produced node passes
      # through `wrapLeaf` (family/index validation).
      let erasedSym = genSym(nskLet, "containerHoErased")
      let boxType = containerHoBoxType(hoTeleIsBool, nativeBool, hoTeleCarriers)
      let fnSym = genSym(nskLet, "containerHoFn")
      var teleSyms: seq[NimNode] = @[]
      var formal = newNimNode(nnkFormalParams)
      formal.add(copyNimTree(nodeType))
      for teleIx, teleIsBool in hoTeleIsBool:
        let teleSym = genSym(nskParam,
          "containerHoArg" & $teleIx)
        teleSyms.add(teleSym)
        formal.add(newIdentDefs(teleSym,
          hoTeleCarrierAt(hoTeleCarriers, hoTeleIsBool, teleIx,
            nativeBool),
          newEmptyNode()))
      var call = newCall(copyNimTree(fnSym))
      for teleSym in teleSyms: call.add(copyNimTree(teleSym))
      let produced = newTree(nnkCast, copyNimTree(nodeType), call)
      let body = if wrapLeaf.isNil: produced
        else: wrapLeaf(produced, teleSyms)
      return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
        newLetStmt(erasedSym, erasedExpr),
        containerHoBoxCheckCode(hoTeleIsBool, nativeBool,
          erasedSym, hoTeleCarriers),
        newLetStmt(fnSym, newDotExpr(
          newTree(nnkCast, boxType, copyNimTree(erasedSym)),
          ident"fn")),
        newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
          newEmptyNode(), formal,
          newTree(nnkPragma, ident"closure"), newEmptyNode(),
          if body.kind == nnkStmtList: body
          else: newStmtList(body))))
    if chain[layer] == containerPayloadWrapper:
      # Nested-inductive wrapper (#581): the stored node is
      # the checked wrapper value itself -- unless the
      # wrapper carries higher-order payload fields, whose
      # stored closures must present as validating closures
      # before the method (or an escaping read) consumes
      # them, so the node rebuilds with wrapped fields and
      # recursively wrapped children.
      let info = wrapperInfoAt(wrappers, layer)
      let layerType = containerChainLayerType(chain,
        otherKinds, layer, nodeType, nativeBool, hoTeleIsBool,
        wrappers, hoTeleCarriers)
      if info.mapping.isNil or
          not wrapperHasHoFields(info.mapping):
        return newTree(nnkCast, layerType, erasedExpr)
      let mapping = info.mapping
      let helperSym = genSym(nskProc, "containerWrapperWrapHo")
      let nodeSym = genSym(nskParam, "containerWrapperNode")
      var helperBody = newStmtList(wrapperShallowCheckCode(
        info, copyNimTree(nodeSym)))
      var dispatch = newNimNode(nnkCaseStmt)
      dispatch.add(newCall(
        bindSym"runtimeIndexedFamilyConstructor",
        copyNimTree(nodeSym)))
      for ctorIndex in 0 ..<
          mapping.runtimeIndexedFamilyConstructorNames.len:
        var branch = newStmtList()
        let payload = wrapperPayloadBranchCode(
          copyNimTree(nodeSym), ctorIndex,
          mapping.runtimeIndexedFamilyConstructorNames.len)
        var payloadFields: seq[NimNode] = @[]
        for fieldIndex in 0 ..< mapping
            .runtimeIndexedFamilyPayloadArgumentPositions[
              ctorIndex].len:
          let field = newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
          let shape = wrapperFieldShape(mapping, ctorIndex,
            fieldIndex, info.member)
          let hoInfo = wrapperHoFieldInfo(mapping, ctorIndex,
            fieldIndex)
          if shape.kind == "memberHo":
            if layer + 1 != chain.len or
                hoTeleIsBool.len > 0:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive " &
                "wrapper `" & info.name & "` higher-order " &
                "member field does not admit above a " &
                "container or higher-order leaf layer")
            if wrapLeaf.isNil:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive " &
                "wrapper `" & info.name & "` higher-order " &
                "member field cannot be validated at this " &
                "boundary")
            let leafType = containerChainLayerType(chain,
              otherKinds, layer + 1, nodeType, nativeBool,
              hoTeleIsBool, wrappers, hoTeleCarriers)
            payloadFields.add(hoPayloadPresentClosureCode(
              field, hoInfo.teleIsBool, hoInfo.teleDomains,
              nativeBool, leafType,
              proc(produced: NimNode,
                  teleSyms: seq[NimNode]): NimNode =
                wrapLeaf(produced, teleSyms)))
          elif hoInfo.hoIx >= 0 and
              hoInfo.tag == hoPayloadTargetScalar:
            let resultType = if hoInfo.targetName == "Bool" and
                nativeBool: ident"bool" else: ident"int"
            let targetName = hoInfo.targetName
            payloadFields.add(hoPayloadPresentClosureCode(
              field, hoInfo.teleIsBool, hoInfo.teleDomains,
              nativeBool, resultType,
              proc(produced: NimNode,
                  teleSyms: seq[NimNode]): NimNode =
                hoScalarResultCheckCode(targetName, produced,
                  nativeBool)))
          elif hoInfo.hoIx >= 0 and
              hoInfo.tag == hoPayloadTargetExternal:
            if wrapWrapperHo.isNil:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive " &
                "wrapper `" & info.name & "` external " &
                "higher-order payload field cannot be " &
                "validated at this boundary")
            let presented = wrapWrapperHo(info,
              copyNimTree(nodeSym), ctorIndex, fieldIndex,
              field)
            if presented.isNil:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive " &
                "wrapper `" & info.name & "` external " &
                "higher-order payload field cannot be " &
                "validated at this boundary")
            payloadFields.add(presented)
          elif hoInfo.hoIx >= 0:
            raise newException(ValueError,
              "runtimeIndexedFamily nested-inductive wrapper `" &
              info.name & "` higher-order payload target `" &
              hoInfo.targetName & "` does not admit inside " &
              "the wrapper")
          elif shape.kind == "recursiveContainer":
            # Uniform recursive occurrence under container
            # layers: map each wrapper node through this
            # helper so its higher-order fields wrap too,
            # then extract back into erased storage.
            let containerIx = mapping
              .runtimeIndexedFamilyContainerPayloadFieldIndices[
                ctorIndex].find(fieldIndex)
            if containerIx < 0:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive " &
                "wrapper `" & info.name & "` recursive " &
                "container field has no descriptor container " &
                "payload")
            var fieldChain = containerPayloadChainOf(
              mapping, ctorIndex, containerIx)
            var fieldOtherKinds =
              containerPayloadChainOtherKindsOf(mapping,
                ctorIndex, containerIx)
            if fieldChain.len == 0:
              fieldChain = @[mapping
                .runtimeIndexedFamilyContainerPayloadKinds[
                  ctorIndex][containerIx]]
              fieldOtherKinds = @[mapping
                .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
                  ctorIndex][containerIx]]
            let reconstructed =
              containerPayloadReconstructChainCode(fieldChain,
                fieldOtherKinds, field,
                copyNimTree(layerType), nativeBool)
            payloadFields.add(containerPayloadExtractChainCode(
              fieldChain, fieldOtherKinds,
              wrapperFieldMapCheckedCode(shape, 0,
                reconstructed, copyNimTree(layerType),
                nativeBool,
                proc(elem: NimNode): NimNode =
                  newCall(helperSym, elem)),
              nativeBool))
          else:
            payloadFields.add(field)
        var children: seq[NimNode] = @[]
        for childIndex in 0 ..< mapping
            .runtimeIndexedFamilyRecursiveArgumentPositions[
              ctorIndex].len:
          children.add(newCall(helperSym, newCall(
            bindSym"runtimeIndexedFamilyChild",
            copyNimTree(nodeSym), newLit(childIndex))))
        branch.add(wrapperNodeConstructCode(info,
          copyNimTree(layerType), ctorIndex, nodeSym,
          payloadFields, children))
        dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex),
          branch))
      dispatch.add(newTree(nnkElse, newStmtList(
        newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError",
          newLit("runtime indexed-family nested-inductive " &
            "wrapper payload has an unknown constructor"))))))
      helperBody.add(dispatch)
      var formal = newNimNode(nnkFormalParams)
      formal.add(copyNimTree(layerType))
      formal.add(newIdentDefs(nodeSym, copyNimTree(layerType),
        newEmptyNode()))
      return newTree(nnkBlockExpr, newEmptyNode(),
        newStmtList(
          newTree(nnkProcDef, helperSym, newEmptyNode(),
            newEmptyNode(), formal, newEmptyNode(),
            newEmptyNode(), helperBody),
          newCall(helperSym, newTree(nnkCast,
            copyNimTree(layerType), erasedExpr))))
    let (boxSym, boxBody) = boxOf(erasedExpr)
    var body = boxBody
    let items = newDotExpr(copyNimTree(boxSym), ident"items")
    case chain[layer]
    of containerPayloadOption:
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident">",
          newDotExpr(copyNimTree(items), ident"len"), newLit(1)),
        newStmtList(containerWrongCountRaise()))))
      body.add(newTree(nnkIfExpr,
        newTree(nnkElifBranch,
          newTree(nnkInfix, ident"==",
            newDotExpr(copyNimTree(items), ident"len"), newLit(0)),
          newCall(newTree(nnkBracketExpr, ident"none",
            containerChainLayerType(chain, otherKinds, layer + 1,
              nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers)))),
        newTree(nnkElse, newCall(ident"some",
          rebuilt(layer + 1, newTree(nnkBracketExpr,
            copyNimTree(items), newLit(0)))))))
    of containerPayloadList, containerPayloadVec:
      let accSym = genSym(nskVar, "containerChainRebuilt")
      let elemSym = genSym(nskForVar, "containerChainElement")
      body.add(newTree(nnkVarSection, newIdentDefs(accSym,
        containerChainLayerType(chain, otherKinds, layer,
          nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
        newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
      body.add(newTree(nnkForStmt, elemSym, copyNimTree(items),
        newStmtList(newCall(newDotExpr(accSym, ident"add"),
          rebuilt(layer + 1, copyNimTree(elemSym))))))
      body.add(accSym)
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"!=",
          newDotExpr(copyNimTree(items), ident"len"), newLit(1)),
        newStmtList(containerWrongCountRaise()))))
      var member = rebuilt(layer + 1, newTree(nnkBracketExpr,
        copyNimTree(items), newLit(0)))
      if chain[layer] == containerPayloadSigmaSecond and
          otherKinds[layer] >= 0:
        # Bind the placeholder so a higher-order leaf's
        # expected-index code can read it per invocation
        # (captured by the leaf closure).
        member = newTree(nnkBlockExpr, newEmptyNode(),
          newStmtList(newLetStmt(
            ident(containerSigmaPlaceholder(layer)),
            containerOtherCanonicalCode(otherKinds[layer], false,
              newDotExpr(copyNimTree(boxSym), ident"other"))),
            member))
      let other = containerOtherFromCanonicalCode(
        otherKinds[layer], nativeBool,
        newDotExpr(copyNimTree(boxSym), ident"other"))
      var tupleExpr = newNimNode(nnkTupleConstr)
      if chain[layer] == containerPayloadSigmaFirst:
        tupleExpr.add(member)
        tupleExpr.add(other)
      else:
        tupleExpr.add(other)
        tupleExpr.add(member)
      body.add(tupleExpr)
    else:
      raise newException(ValueError,
        "unknown nested container payload kind " & $chain[layer])
    newTree(nnkBlockExpr, newEmptyNode(), body)
  let storedSym = genSym(nskLet, "containerChainStored")
  var body = newStmtList(newLetStmt(storedSym, stored))
  case chain[0]
  of containerPayloadWrapper:
    body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=",
        newDotExpr(copyNimTree(storedSym), ident"len"), newLit(1)),
      newStmtList(containerWrongCountRaise()))))
    body.add(rebuilt(0, newTree(nnkBracketExpr,
      copyNimTree(storedSym), newLit(0))))
  of containerPayloadOption:
    body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident">",
        newDotExpr(copyNimTree(storedSym), ident"len"), newLit(1)),
      newStmtList(containerWrongCountRaise()))))
    body.add(newTree(nnkIfExpr,
      newTree(nnkElifBranch,
        newTree(nnkInfix, ident"==",
          newDotExpr(copyNimTree(storedSym), ident"len"), newLit(0)),
        newCall(newTree(nnkBracketExpr, ident"none",
          containerChainLayerType(chain, otherKinds, 1,
            nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers)))),
      newTree(nnkElse, newCall(ident"some",
        rebuilt(1, newTree(nnkBracketExpr, copyNimTree(storedSym),
          newLit(0)))))))
  of containerPayloadList, containerPayloadVec:
    let accSym = genSym(nskVar, "containerChainRebuilt")
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkVarSection, newIdentDefs(accSym,
      containerChainLayerType(chain, otherKinds, 0,
        nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
      newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(storedSym),
      newStmtList(newCall(newDotExpr(accSym, ident"add"),
        rebuilt(1, copyNimTree(elemSym))))))
    body.add(accSym)
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let memberIx = if chain[0] == containerPayloadSigmaSecond: 1
      else: 0
    let elements = newTree(nnkBracketExpr, copyNimTree(storedSym),
      newLit(memberIx))
    body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=",
        newDotExpr(copyNimTree(elements), ident"len"), newLit(1)),
      newStmtList(containerWrongCountRaise()))))
    var member = rebuilt(1, newTree(nnkBracketExpr,
      copyNimTree(elements), newLit(0)))
    if chain[0] == containerPayloadSigmaSecond and
        otherKinds[0] >= 0:
      member = newTree(nnkBlockExpr, newEmptyNode(),
        newStmtList(newLetStmt(
          ident(containerSigmaPlaceholder(0)),
          containerOtherCanonicalCode(otherKinds[0], nativeBool,
            newTree(nnkBracketExpr, copyNimTree(storedSym),
              newLit(0)))),
          member))
    let other = newTree(nnkBracketExpr, copyNimTree(storedSym),
      newLit(1 - memberIx))
    var tupleExpr = newNimNode(nnkTupleConstr)
    if memberIx == 0:
      tupleExpr.add(member)
      tupleExpr.add(other)
    else:
      tupleExpr.add(other)
      tupleExpr.add(member)
    body.add(tupleExpr)
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $chain[0])
  newTree(nnkBlockExpr, newEmptyNode(), body)

proc containerPayloadIhChainCode*(chain, otherKinds: seq[int],
    field, nodeType, resultType: NimNode, nativeBool: bool,
    foldLeaf: proc(elem: NimNode): NimNode,
    hoTeleIsBool: seq[bool] = @[],
    foldHoLeaf: proc(elem: NimNode,
      teleSyms: seq[NimNode]): NimNode = nil,
    wrappers: seq[WrapperLayerInfo] = @[],
    hoTeleCarriers: seq[NimNode] = @[]): NimNode =
  ## Induction hypothesis for a deep container payload (#581):
  ## each Option/List/Vec layer maps over packages of the inner
  ## value and its hypothesis; a Sigma layer binds its other
  ## component's placeholder and is the inner hypothesis at the
  ## member. `foldLeaf` validates the leaf's family and index
  ## (its expected-index code may read the placeholders), so
  ## computing the IH eagerly rejects a wrong-index or
  ## wrong-family element before the method consumes the field.
  proc ih(layer: int, value: NimNode): NimNode =
    if layer >= chain.len:
      if hoTeleIsBool.len == 0:
        return foldLeaf(value)
      # Higher-order leaf (#581): the hypothesis is a closure
      # folding each produced node at its expected index.
      let elemSym = genSym(nskLet, "containerHoIhElem")
      var teleSyms: seq[NimNode] = @[]
      var formal = newNimNode(nnkFormalParams)
      formal.add(copyNimTree(resultType))
      for teleIx, teleIsBool in hoTeleIsBool:
        let teleSym = genSym(nskParam,
          "containerHoIhArg" & $teleIx)
        teleSyms.add(teleSym)
        formal.add(newIdentDefs(teleSym,
          hoTeleCarrierAt(hoTeleCarriers, hoTeleIsBool, teleIx,
            nativeBool),
          newEmptyNode()))
      let body = foldHoLeaf(elemSym, teleSyms)
      return newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
        newLetStmt(elemSym, value),
        newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
          newEmptyNode(), formal,
          newTree(nnkPragma, ident"closure"), newEmptyNode(),
          if body.kind == nnkStmtList: body
          else: newStmtList(body))))
    let fieldSym = genSym(nskLet, "containerChainIhField")
    var body = newStmtList(newLetStmt(fieldSym, value))
    case chain[layer]
    of containerPayloadOption:
      let elemSym = genSym(nskLet, "containerChainIhElement")
      body.add(newTree(nnkIfExpr,
        newTree(nnkElifBranch,
          newDotExpr(copyNimTree(fieldSym), ident"isSome"),
          newTree(nnkBlockExpr, newEmptyNode(), newStmtList(
            newLetStmt(elemSym,
              newDotExpr(copyNimTree(fieldSym), ident"get")),
            newCall(ident"some", newTree(nnkTupleConstr,
              copyNimTree(elemSym),
              ih(layer + 1, copyNimTree(elemSym))))))),
        newTree(nnkElse,
          newCall(newTree(nnkBracketExpr, ident"none",
            newTree(nnkTupleTy,
              newIdentDefs(ident"field0",
                containerChainLayerType(chain, otherKinds,
                  layer + 1, nodeType, nativeBool, hoTeleIsBool,
                  wrappers, hoTeleCarriers),
                newEmptyNode()),
              newIdentDefs(ident"field1",
                containerChainIhType(chain, otherKinds, layer + 1,
                  nodeType, resultType, nativeBool, hoTeleIsBool,
                  wrappers, hoTeleCarriers),
                newEmptyNode())))))))
    of containerPayloadList, containerPayloadVec:
      let accSym = genSym(nskVar, "containerChainIhPackages")
      let elemSym = genSym(nskForVar, "containerChainIhElement")
      body.add(newTree(nnkVarSection, newIdentDefs(accSym,
        containerChainIhType(chain, otherKinds, layer,
          nodeType, resultType, nativeBool, hoTeleIsBool,
          wrappers, hoTeleCarriers),
        newTree(nnkPrefix, ident"@", newNimNode(nnkBracket)))))
      body.add(newTree(nnkForStmt, elemSym, copyNimTree(fieldSym),
        newStmtList(newCall(newDotExpr(accSym, ident"add"),
          newTree(nnkTupleConstr, copyNimTree(elemSym),
            ih(layer + 1, copyNimTree(elemSym)))))))
      body.add(accSym)
    of containerPayloadWrapper:
      # Nested-inductive wrapper (#581): map the wrapper node
      # over packages -- member fields package the inner value
      # with its hypothesis, recursive fields map recursively,
      # payload fields copy. The shallow check rejects a
      # forged tag/identity before the method consumes the IH.
      let info = wrapperInfoAt(wrappers, layer)
      if info.name.len == 0 or info.mapping.isNil or info.mapping.eponymName.len == 0:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper layer " &
          "has no mapped wrapper family; declare " &
          "runtimeIndexedFamily for the wrapper before this family")
      let mapping = info.mapping
      let packageType = newTree(nnkTupleTy,
        newIdentDefs(ident"field0",
          containerChainLayerType(chain, otherKinds, layer + 1,
            nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
          newEmptyNode()),
        newIdentDefs(ident"field1",
          containerChainIhType(chain, otherKinds, layer + 1,
            nodeType, resultType, nativeBool, hoTeleIsBool,
            wrappers, hoTeleCarriers),
          newEmptyNode()))
      let mappedType = wrapperLayerType(info, packageType, nativeBool)
      let helperSym = genSym(nskProc, "containerWrapperMap")
      let nodeSym = genSym(nskParam, "containerWrapperNode")
      var helperBody = newStmtList(wrapperShallowCheckCode(info,
        copyNimTree(nodeSym)))
      var dispatch = newNimNode(nnkCaseStmt)
      dispatch.add(newCall(
        bindSym"runtimeIndexedFamilyConstructor",
        copyNimTree(nodeSym)))
      for ctorIndex in 0 ..<
          mapping.runtimeIndexedFamilyConstructorNames.len:
        var branch = newStmtList()
        let payload = wrapperPayloadBranchCode(
          copyNimTree(nodeSym), ctorIndex,
          mapping.runtimeIndexedFamilyConstructorNames.len)
        var payloadFields: seq[NimNode] = @[]
        for fieldIndex in 0 ..< mapping
            .runtimeIndexedFamilyPayloadArgumentPositions[
              ctorIndex].len:
          let field = newDotExpr(copyNimTree(payload),
            ident("field" & $fieldIndex))
          let shape = wrapperFieldShape(mapping, ctorIndex,
            fieldIndex, info.member)
          if shape.kind == "member":
            payloadFields.add(newTree(nnkTupleConstr,
              copyNimTree(field),
              ih(layer + 1, copyNimTree(field))))
          elif shape.kind == "memberHo":
            # Higher-order member field (`k : Nat -> A`,
            # #581): the package field applies the (already
            # reconstruct-wrapped, validating) closure once
            # and pairs the produced node with its
            # hypothesis. A nil closure rejects here too, in
            # case this walk runs without reconstruct.
            let storedSym = genSym(nskLet, "wrapperMemberHo")
            var teleSyms: seq[NimNode] = @[]
            var formal = newNimNode(nnkFormalParams)
            formal.add(copyNimTree(packageType))
            for teleIx, teleIsBool in shape.hoTeleIsBool:
              let teleSym = genSym(nskParam,
                "wrapperMemberHoArg" & $teleIx)
              teleSyms.add(teleSym)
              formal.add(newIdentDefs(teleSym,
                if teleIsBool and nativeBool: ident"bool"
                else: ident"int",
                newEmptyNode()))
            var call = newCall(copyNimTree(storedSym))
            for teleSym in teleSyms:
              call.add(copyNimTree(teleSym))
            let producedSym = genSym(nskLet,
              "wrapperMemberHoProduced")
            let packageBody = newStmtList(
              newLetStmt(producedSym, call),
              newTree(nnkTupleConstr,
                copyNimTree(producedSym),
                ih(layer + 1, copyNimTree(producedSym))))
            payloadFields.add(newTree(nnkBlockExpr,
              newEmptyNode(), newStmtList(
                newLetStmt(storedSym, field),
                hoPayloadNilCheckCode(storedSym),
                newTree(nnkLambda, newEmptyNode(),
                  newEmptyNode(), newEmptyNode(), formal,
                  newTree(nnkPragma, ident"closure"),
                  newEmptyNode(), packageBody))))
          elif shape.kind == "memberContainer":
            # Parameter under container layers (#581): map
            # each element to its package.
            payloadFields.add(wrapperFieldMapCheckedCode(shape,
              0, field, packageType, nativeBool,
              proc(elem: NimNode): NimNode =
                newTree(nnkTupleConstr, copyNimTree(elem),
                  ih(layer + 1, copyNimTree(elem)))))
          elif shape.kind == "recursiveContainer":
            # Uniform recursive occurrence under container
            # layers (#581): reconstruct the checked container
            # from erased storage, mapping each wrapper node
            # through this helper.
            let containerIx = mapping
              .runtimeIndexedFamilyContainerPayloadFieldIndices[
                ctorIndex].find(fieldIndex)
            if containerIx < 0:
              raise newException(ValueError,
                "runtimeIndexedFamily nested-inductive wrapper `" &
                info.name & "` recursive container field has no " &
                "descriptor container payload")
            var fieldChain = containerPayloadChainOf(mapping,
              ctorIndex, containerIx)
            var fieldOtherKinds =
              containerPayloadChainOtherKindsOf(mapping,
                ctorIndex, containerIx)
            if fieldChain.len == 0:
              fieldChain = @[mapping
                .runtimeIndexedFamilyContainerPayloadKinds[
                  ctorIndex][containerIx]]
              fieldOtherKinds = @[mapping
                .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
                  ctorIndex][containerIx]]
            let wrapperCheckedType = containerChainLayerType(
              chain, otherKinds, layer, nodeType, nativeBool,
              hoTeleIsBool, wrappers, hoTeleCarriers)
            let reconstructed =
              containerPayloadReconstructChainCode(fieldChain,
                fieldOtherKinds, field, wrapperCheckedType,
                nativeBool)
            # The mapped node's field keeps the descriptor's
            # erased container storage, so extract the mapped
            # checked container back into it.
            payloadFields.add(containerPayloadExtractChainCode(
              fieldChain, fieldOtherKinds,
              wrapperFieldMapCheckedCode(shape, 0, reconstructed,
                mappedType, nativeBool,
                proc(elem: NimNode): NimNode =
                  newCall(helperSym, elem)),
              nativeBool))
          else:
            payloadFields.add(field)
        var children: seq[NimNode] = @[]
        for childIndex in 0 ..< mapping
            .runtimeIndexedFamilyRecursiveArgumentPositions[
              ctorIndex].len:
          children.add(newCall(helperSym, newCall(
            bindSym"runtimeIndexedFamilyChild",
            copyNimTree(nodeSym), newLit(childIndex))))
        branch.add(wrapperNodeConstructCode(info, mappedType,
          ctorIndex, nodeSym, payloadFields, children))
        dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex),
          branch))
      dispatch.add(newTree(nnkElse, newStmtList(
        newTree(nnkRaiseStmt, newCall(bindSym"newException",
          ident"ValueError",
          newLit("runtime indexed-family nested-inductive " &
            "wrapper payload has an unknown constructor"))))))
      helperBody.add(dispatch)
      var formal = newNimNode(nnkFormalParams)
      formal.add(copyNimTree(mappedType))
      formal.add(newIdentDefs(nodeSym,
        containerChainLayerType(chain, otherKinds, layer,
          nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
        newEmptyNode()))
      body.add(newTree(nnkProcDef, helperSym, newEmptyNode(),
        newEmptyNode(), formal, newEmptyNode(), newEmptyNode(),
        helperBody))
      body.add(newCall(helperSym, copyNimTree(fieldSym)))
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      let memberIx = if chain[layer] == containerPayloadSigmaSecond:
          1 else: 0
      if chain[layer] == containerPayloadSigmaSecond and
          otherKinds[layer] >= 0:
        body.add(newLetStmt(
          ident(containerSigmaPlaceholder(layer)),
          containerOtherCanonicalCode(otherKinds[layer],
            nativeBool, newTree(nnkBracketExpr,
              copyNimTree(fieldSym), newLit(0)))))
      body.add(ih(layer + 1, newTree(nnkBracketExpr,
        copyNimTree(fieldSym), newLit(memberIx))))
    else:
      raise newException(ValueError,
        "unknown nested container payload kind " & $chain[layer])
    newTree(nnkBlockExpr, newEmptyNode(), body)
  ih(0, field)

proc containerPayloadValidateChainCode*(chain,
    otherKinds: seq[int], stored: NimNode, nativeBool: bool,
    vecLengthCode: proc(layer: int): NimNode,
    validateLeaf: proc(elem: NimNode): NimNode,
    hoTeleIsBool: seq[bool] = @[],
    wrappers: seq[WrapperLayerInfo] = @[],
    nodeType: NimNode = nil,
    hoTeleCarriers: seq[NimNode] = @[],
    validateWrapperPayload: proc(info: WrapperLayerInfo,
      node: NimNode, ctorIndex: int): NimNode = nil): NimNode =
  ## Boundary walk of a deep container payload's erased storage
  ## (#581): forged counts, nil or non-box elements, Vec length
  ## mismatches, and noncanonical Sigma other components reject;
  ## each leaf validates through `validateLeaf` (its
  ## expected-index code may read the Sigma placeholders bound
  ## along the path). `vecLengthCode` evaluates a Vec layer's
  ## length expression in the placeholder scope.
  ## `validateWrapperPayload` validates one wrapper node's own
  ## payload fields (external/container/Vec/Mat/Sigma payloads,
  ## #581) for the constructor being walked; the caller owns the
  ## descriptor-index and external-family machinery. A wrapper
  ## carrying such a payload with no callback fails closed.
  proc countCheck(elements: NimNode, exact: int,
      atMost = false): NimNode =
    newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, if atMost: ident">" else: ident"!=",
        newDotExpr(copyNimTree(elements), ident"len"),
        newLit(exact)),
      newStmtList(containerWrongCountRaise())))
  proc vecLengthCheck(layer: int, elements: NimNode): NimNode =
    if vecLengthCode.isNil:
      raise newException(ValueError,
        "deep container Vec layer has no length code")
    let lengthCode = vecLengthCode(layer)
    if lengthCode.isNil:
      raise newException(ValueError,
        "deep container Vec layer length cannot be evaluated")
    newTree(nnkIfStmt, newTree(nnkElifBranch,
      newTree(nnkInfix, ident"!=",
        newDotExpr(copyNimTree(elements), ident"len"), lengthCode),
      newStmtList(newTree(nnkRaiseStmt,
        newCall(bindSym"newException", ident"ValueError",
          newLit("runtime indexed-family nested container Vec " &
            "payload length does not match its index"))))))
  proc validateWrapperNode(layer: int,
      nodeExpr: NimNode): NimNode
  proc validateChecked(layer: int, value: NimNode): NimNode =
    ## Walk a checked-representation value below a wrapper
    ## layer (#581): member fields hold the inner layer's
    ## checked value, not erased storage.
    if layer >= chain.len:
      if hoTeleIsBool.len > 0:
        return newStmtList(newTree(nnkIfStmt,
          newTree(nnkElifBranch,
            newCall(ident"isNil", copyNimTree(value)),
            newStmtList(newTree(nnkRaiseStmt,
              newCall(bindSym"newException", ident"ValueError",
                newLit("runtime indexed-family nested container " &
                  "higher-order payload element is nil")))))))
      return newStmtList(
        newTree(nnkIfStmt, newTree(nnkElifBranch,
          newCall(ident"isNil", copyNimTree(value)),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested container " &
                "payload element is nil")))))),
        validateLeaf(newTree(nnkCast, ident"RootRef", value)))
    let valueSym = genSym(nskLet, "containerCheckedValue")
    var body = newStmtList(newLetStmt(valueSym, value))
    case chain[layer]
    of containerPayloadWrapper:
      body.add(validateWrapperNode(layer, copyNimTree(valueSym)))
    of containerPayloadOption:
      body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
        newDotExpr(copyNimTree(valueSym), ident"isSome"),
        validateChecked(layer + 1,
          newDotExpr(copyNimTree(valueSym), ident"get")))))
    of containerPayloadList, containerPayloadVec:
      if chain[layer] == containerPayloadVec:
        body.add(vecLengthCheck(layer, copyNimTree(valueSym)))
      let elemSym = genSym(nskForVar, "containerCheckedElement")
      body.add(newTree(nnkForStmt, elemSym, copyNimTree(valueSym),
        validateChecked(layer + 1, copyNimTree(elemSym))))
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      let memberIx = if chain[layer] ==
          containerPayloadSigmaSecond: 1 else: 0
      if chain[layer] == containerPayloadSigmaSecond and
          otherKinds[layer] >= 0:
        body.add(newLetStmt(
          ident(containerSigmaPlaceholder(layer)),
          containerOtherCanonicalCode(otherKinds[layer],
            nativeBool, newTree(nnkBracketExpr,
              copyNimTree(valueSym), newLit(0)))))
      elif otherKinds[layer] >= 0:
        body.add(newTree(nnkDiscardStmt,
          containerOtherCanonicalCode(otherKinds[layer],
            nativeBool, newTree(nnkBracketExpr,
              copyNimTree(valueSym), newLit(1 - memberIx)))))
      body.add(validateChecked(layer + 1,
        newTree(nnkBracketExpr, copyNimTree(valueSym),
          newLit(memberIx))))
    else:
      raise newException(ValueError,
        "unknown nested container payload kind " & $chain[layer])
    newTree(nnkBlockStmt, newEmptyNode(), body)
  proc validateWrapperNode(layer: int,
      nodeExpr: NimNode): NimNode =
    ## Walk one wrapper node (#581): shallow identity/tag/
    ## index check, scalar argument and payload domains,
    ## member fields at the inner layer, recursive fields
    ## recursively.
    let info = wrapperInfoAt(wrappers, layer)
    if info.name.len == 0 or info.mapping.isNil or info.mapping.eponymName.len == 0:
      raise newException(ValueError,
        "runtimeIndexedFamily nested-inductive wrapper layer " &
        "has no mapped wrapper family; declare " &
        "runtimeIndexedFamily for the wrapper before this family")
    let mapping = info.mapping
    if nodeType.isNil:
      raise newException(ValueError,
        "runtimeIndexedFamily nested-inductive wrapper " &
        "validation needs the leaf node type")
    let helperSym = genSym(nskProc, "containerWrapperValidate")
    let nodeSym = genSym(nskParam, "containerWrapperNode")
    var helperBody = newStmtList(
      wrapperShallowCheckCode(info, copyNimTree(nodeSym)))
    proc validateMemberContainer(shape: WrapperFieldShape,
        fieldLayer: int, value: NimNode,
        ctorIndex: int): NimNode =
      ## Walk a checked member-container field (`Option A`,
      ## #581): container layers rebuild the walk, Vec lengths
      ## check against the node's stored scalar arguments and
      ## enclosing Sigma binders (bound in the wrapper
      ## placeholder namespace, so a dependent Sigma length
      ## `Sig(m: Nat, Vec A m)` reads its own binder and never
      ## captures an enclosing container Sigma placeholder the
      ## leaf expected index may read), Sigma other components
      ## check canonical, and each leaf validates at the inner
      ## layer.
      if fieldLayer >= shape.chain.len:
        return validateChecked(layer + 1, value)
      let valueSym = genSym(nskLet, "wrapperMemberContainer")
      var body = newStmtList(newLetStmt(valueSym, value))
      case shape.chain[fieldLayer]
      of containerPayloadOption:
        body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newDotExpr(copyNimTree(valueSym), ident"isSome"),
          validateMemberContainer(shape, fieldLayer + 1,
            newDotExpr(copyNimTree(valueSym), ident"get"),
            ctorIndex))))
      of containerPayloadList, containerPayloadVec:
        if shape.chain[fieldLayer] == containerPayloadVec:
          let lengthCode = wrapperFieldVecLengthCode(shape,
            fieldLayer, mapping, ctorIndex, nodeSym,
            wrapperSigmaPlaceholder)
          if lengthCode.isNil:
            raise newException(ValueError,
              "runtimeIndexedFamily nested-inductive wrapper `" &
              info.name & "` Vec member-container length cannot " &
              "be evaluated at this boundary")
          body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
            newTree(nnkInfix, ident"!=",
              newDotExpr(copyNimTree(valueSym), ident"len"),
              lengthCode),
            newStmtList(newTree(nnkRaiseStmt,
              newCall(bindSym"newException", ident"ValueError",
                newLit("runtime indexed-family nested-inductive " &
                  "wrapper Vec member-container length does not " &
                  "match its index")))))))
        let elemSym = genSym(nskForVar, "wrapperMemberElement")
        body.add(newTree(nnkForStmt, elemSym,
          copyNimTree(valueSym),
          validateMemberContainer(shape, fieldLayer + 1,
            copyNimTree(elemSym), ctorIndex)))
      of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
        let memberIx = if shape.chain[fieldLayer] ==
            containerPayloadSigmaSecond: 1 else: 0
        let other = newTree(nnkBracketExpr,
          copyNimTree(valueSym), newLit(1 - memberIx))
        if shape.otherKinds[fieldLayer] == 0:
          body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
            newTree(nnkInfix, ident"<", other, newLit(0)),
            newStmtList(newTree(nnkRaiseStmt,
              newCall(bindSym"newException", ident"ValueError",
                newLit("runtime indexed-family nested-inductive " &
                  "wrapper Sigma Nat component is negative")))))))
        elif shape.otherKinds[fieldLayer] == 1 and
            not nativeBool:
          body.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
            newTree(nnkInfix, ident"notin", other,
              newTree(nnkCurly, newLit(0), newLit(1))),
            newStmtList(newTree(nnkRaiseStmt,
              newCall(bindSym"newException", ident"ValueError",
                newLit("runtime indexed-family nested-inductive " &
                  "wrapper Sigma Bool component is not " &
                  "canonical")))))))
        if shape.chain[fieldLayer] ==
            containerPayloadSigmaSecond:
          # Bind the dependent-length placeholder (canonical
          # int: the checks above reject a negative Nat /
          # noncanonical Bool-as-int; a native Bool reads
          # through `ord`).
          let canonicalOther = if shape.otherKinds[fieldLayer] ==
                1 and nativeBool:
              newCall(ident"ord", copyNimTree(other))
            else:
              copyNimTree(other)
          body.add(newLetStmt(
            ident(wrapperSigmaPlaceholder(fieldLayer)),
            canonicalOther))
        body.add(validateMemberContainer(shape, fieldLayer + 1,
          newTree(nnkBracketExpr, copyNimTree(valueSym),
            newLit(memberIx)), ctorIndex))
      else:
        raise newException(ValueError,
          "unknown wrapper member-container kind " &
          $shape.chain[fieldLayer])
      newTree(nnkBlockStmt, newEmptyNode(), body)
    proc validateRecursiveContainer(shape: WrapperFieldShape,
        field: NimNode, ctorIndex, fieldIndex: int): NimNode =
      ## Walk a recursive-container field (`Option (Wrap A)`,
      ## #581) in its erased container storage, validating
      ## each wrapper node through this helper.
      let containerIx = mapping
        .runtimeIndexedFamilyContainerPayloadFieldIndices[
          ctorIndex].find(fieldIndex)
      if containerIx < 0:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper `" &
          info.name & "` recursive container field has no " &
          "descriptor container payload")
      var fieldChain = containerPayloadChainOf(mapping,
        ctorIndex, containerIx)
      var fieldOtherKinds = containerPayloadChainOtherKindsOf(
        mapping, ctorIndex, containerIx)
      if fieldChain.len == 0:
        fieldChain = @[mapping
          .runtimeIndexedFamilyContainerPayloadKinds[
            ctorIndex][containerIx]]
        fieldOtherKinds = @[mapping
          .runtimeIndexedFamilyContainerPayloadSigmaOtherKinds[
            ctorIndex][containerIx]]
      let wrapperCheckedType = containerChainLayerType(chain,
        otherKinds, layer, nodeType, nativeBool, hoTeleIsBool,
        wrappers, hoTeleCarriers)
      containerPayloadValidateChainCode(fieldChain,
        fieldOtherKinds, field, nativeBool,
        proc(fieldLayer: int): NimNode =
          wrapperFieldVecLengthCode(shape, fieldLayer, mapping,
            ctorIndex, nodeSym),
        proc(elem: NimNode): NimNode =
          newCall(helperSym, newTree(nnkCast,
            copyNimTree(wrapperCheckedType), elem)),
        nodeType = wrapperCheckedType)
    var dispatch = newNimNode(nnkCaseStmt)
    dispatch.add(newCall(
      bindSym"runtimeIndexedFamilyConstructor",
      copyNimTree(nodeSym)))
    for ctorIndex in 0 ..<
        mapping.runtimeIndexedFamilyConstructorNames.len:
      var branch = newStmtList()
      for position in mapping
          .runtimeIndexedFamilyNatArgumentPositions[ctorIndex]:
        let argument = newCall(
          bindSym"runtimeIndexedFamilyNatArgument",
          copyNimTree(nodeSym), newLit(position))
        if position in mapping
            .runtimeIndexedFamilyBoolArgumentPositions[ctorIndex]:
          branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
            newTree(nnkInfix, ident">", argument, newLit(1)),
            newStmtList(newTree(nnkRaiseStmt,
              newCall(bindSym"newException", ident"ValueError",
                newLit("runtime indexed-family nested-inductive " &
                  "wrapper Bool argument is not canonical")))))))
        else:
          branch.add(newTree(nnkDiscardStmt, argument))
      let payload = wrapperPayloadBranchCode(
        copyNimTree(nodeSym), ctorIndex,
        mapping.runtimeIndexedFamilyConstructorNames.len)
      for fieldIndex in 0 ..< mapping
          .runtimeIndexedFamilyPayloadArgumentPositions[
            ctorIndex].len:
        let field = newDotExpr(copyNimTree(payload),
          ident("field" & $fieldIndex))
        let shape = wrapperFieldShape(mapping, ctorIndex,
          fieldIndex, info.member)
        if shape.kind == "member":
          branch.add(validateChecked(layer + 1, field))
        elif shape.kind == "memberHo":
          # Higher-order member field (#581): only the
          # stored closure's nil-ness validates at the
          # boundary; the produced node validates per
          # invocation at read sites.
          branch.add(hoPayloadNilCheckCode(field))
        elif shape.kind == "memberContainer":
          branch.add(validateMemberContainer(shape, 0, field,
            ctorIndex))
        elif shape.kind == "recursiveContainer":
          branch.add(validateRecursiveContainer(shape, field,
            ctorIndex, fieldIndex))
        elif wrapperHoFieldInfo(mapping, ctorIndex,
            fieldIndex).hoIx >= 0:
          # Scalar/external higher-order payload (#581):
          # nil check only at the boundary, as above.
          branch.add(hoPayloadNilCheckCode(field))
        else:
          let fieldType = mapping
            .runtimeIndexedFamilyPayloadEponymTypes[ctorIndex][
              fieldIndex]
          if not fieldType.isNil and
              fieldType.kind in {nnkIdent, nnkSym} and
              $fieldType == "Nat":
            branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
              newTree(nnkInfix, ident"<", field, newLit(0)),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(bindSym"newException", ident"ValueError",
                  newLit("runtime indexed-family nested-inductive " &
                    "wrapper Nat payload is negative")))))))
          elif not fieldType.isNil and
              fieldType.kind in {nnkIdent, nnkSym} and
              $fieldType == "Bool" and not nativeBool:
            branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
              newTree(nnkInfix, ident"notin", field,
                newTree(nnkCurly, newLit(0), newLit(1))),
              newStmtList(newTree(nnkRaiseStmt,
                newCall(bindSym"newException", ident"ValueError",
                  newLit("runtime indexed-family nested-inductive " &
                    "wrapper Bool payload is not canonical")))))))
      if not validateWrapperPayload.isNil:
        let payloadValidation = validateWrapperPayload(info,
          copyNimTree(nodeSym), ctorIndex)
        if payloadValidation.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily nested-inductive wrapper `" &
            info.name & "` payload validation cannot be " &
            "threaded at this boundary")
        branch.add(payloadValidation)
      elif mapping
            .runtimeIndexedFamilyExternalPayloadFieldIndices[
              ctorIndex].len > 0 or
          mapping
            .runtimeIndexedFamilyContainerPayloadFieldIndices[
              ctorIndex].anyIt(
                wrapperFieldShape(mapping, ctorIndex, it,
                  info.member).kind !=
                  "recursiveContainer") or
          # Admitted higher-order payloads (member/scalar/
          # external, #581) validate above by nil check and
          # per invocation at read sites; a recursive or
          # other-parameter higher-order field still fails
          # closed without the payload callback.
          (0 ..< mapping
              .runtimeIndexedFamilyHoPayloadFieldIndices[
                ctorIndex].len).anyIt(
                mapping
                  .runtimeIndexedFamilyHoPayloadFamilies[
                    ctorIndex][it] >= 0 or
                (mapping
                    .runtimeIndexedFamilyHoPayloadFamilies[
                      ctorIndex][it] ==
                    hoPayloadTargetParameter and
                  hoPayloadTargetNameOf(mapping,
                    ctorIndex, it) !=
                    mapping
                      .runtimeIndexedFamilyParameterNames[
                        info.member])) or
          mapping.runtimeIndexedFamilyVectorPayloadArguments[
              ctorIndex].len > 0 or
          mapping.runtimeIndexedFamilyMatrixPayloadArguments[
              ctorIndex].len > 0:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper `" &
          info.name & "` carries a payload field this boundary " &
          "cannot validate")
      for childIndex in 0 ..< mapping
          .runtimeIndexedFamilyRecursiveArgumentPositions[
            ctorIndex].len:
        branch.add(newTree(nnkIfStmt, newTree(nnkElifBranch,
          newTree(nnkInfix, ident"!=",
            newCall(
              bindSym"runtimeIndexedFamilyChildExpectedIndex",
              copyNimTree(nodeSym), newLit(childIndex)),
            newLit(0)),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested-inductive " &
                "wrapper child index does not match its " &
                "descriptor")))))))
        branch.add(newCall(helperSym, newCall(
          bindSym"runtimeIndexedFamilyChild",
          copyNimTree(nodeSym), newLit(childIndex))))
      dispatch.add(newTree(nnkOfBranch, newLit(ctorIndex),
        branch))
    dispatch.add(newTree(nnkElse, newStmtList(
      newTree(nnkRaiseStmt, newCall(bindSym"newException",
        ident"ValueError",
        newLit("runtime indexed-family nested-inductive " &
          "wrapper payload has an unknown constructor"))))))
    helperBody.add(dispatch)
    var formal = newNimNode(nnkFormalParams)
    formal.add(newEmptyNode())
    formal.add(newIdentDefs(nodeSym,
      containerChainLayerType(chain, otherKinds, layer,
        nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
      newEmptyNode()))
    newTree(nnkBlockStmt, newEmptyNode(), newStmtList(
      newTree(nnkProcDef, helperSym, newEmptyNode(),
        newEmptyNode(), formal, newEmptyNode(), newEmptyNode(),
        helperBody),
      newCall(helperSym, nodeExpr)))
  proc walk(layer: int, erasedExpr: NimNode): NimNode =
    if layer >= chain.len:
      if hoTeleIsBool.len > 0:
        # Higher-order leaf (#581): only the stored closure's
        # shape validates here; the produced node validates
        # per invocation at read sites.
        return newStmtList(containerHoBoxCheckCode(hoTeleIsBool,
          nativeBool, erasedExpr, hoTeleCarriers))
      return newStmtList(
        newTree(nnkIfStmt, newTree(nnkElifBranch,
          newCall(ident"isNil", copyNimTree(erasedExpr)),
          newStmtList(newTree(nnkRaiseStmt,
            newCall(bindSym"newException", ident"ValueError",
              newLit("runtime indexed-family nested container " &
                "payload element is nil")))))),
        validateLeaf(erasedExpr))
    if chain[layer] == containerPayloadWrapper:
      # The erased element is the wrapper node itself.
      if nodeType.isNil:
        raise newException(ValueError,
          "runtimeIndexedFamily nested-inductive wrapper " &
          "validation needs the leaf node type")
      return validateWrapperNode(layer, newTree(nnkCast,
        containerChainLayerType(chain, otherKinds, layer,
          nodeType, nativeBool, hoTeleIsBool, wrappers, hoTeleCarriers),
        erasedExpr))
    let boxSym = genSym(nskLet, "containerChainBox")
    var body = newStmtList(
      newTree(nnkIfStmt, newTree(nnkElifBranch,
        newTree(nnkInfix, ident"or",
          newCall(ident"isNil", copyNimTree(erasedExpr)),
          newTree(nnkPrefix, ident"not",
            newCall(bindSym"isContainerBox",
              copyNimTree(erasedExpr)))),
        newStmtList(newTree(nnkRaiseStmt,
          newCall(bindSym"newException", ident"ValueError",
            newLit("runtime indexed-family nested container " &
              "payload element is not a container box")))))),
      newLetStmt(boxSym, newTree(nnkCast,
        bindSym"EponymContainerBox", erasedExpr)))
    let items = newDotExpr(copyNimTree(boxSym), ident"items")
    case chain[layer]
    of containerPayloadOption:
      body.add(countCheck(items, 1, atMost = true))
    of containerPayloadVec:
      body.add(vecLengthCheck(layer, items))
    of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
      body.add(countCheck(items, 1))
      if chain[layer] == containerPayloadSigmaSecond:
        # Bind the placeholder through the canonical check: a
        # forged noncanonical other rejects here even when the
        # leaf index does not mention the binder.
        body.add(newLetStmt(
          ident(containerSigmaPlaceholder(layer)),
          containerOtherCanonicalCode(otherKinds[layer], false,
            newDotExpr(copyNimTree(boxSym), ident"other"))))
      elif otherKinds[layer] >= 0:
        body.add(newTree(nnkDiscardStmt,
          containerOtherCanonicalCode(otherKinds[layer], false,
            newDotExpr(copyNimTree(boxSym), ident"other"))))
    of containerPayloadList:
      discard
    else:
      raise newException(ValueError,
        "unknown nested container payload kind " & $chain[layer])
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(items),
      walk(layer + 1, copyNimTree(elemSym))))
    newTree(nnkBlockStmt, newEmptyNode(), body)
  let storedSym = genSym(nskLet, "containerChainStored")
  var body = newStmtList(newLetStmt(storedSym, stored))
  case chain[0]
  of containerPayloadWrapper:
    if nodeType.isNil:
      raise newException(ValueError,
        "runtimeIndexedFamily nested-inductive wrapper " &
        "validation needs the leaf node type")
    body.add(countCheck(storedSym, 1))
    body.add(validateWrapperNode(0, newTree(nnkCast,
      containerChainLayerType(chain, otherKinds, 0,
        nodeType, nativeBool, hoTeleIsBool, wrappers,
        hoTeleCarriers),
      newTree(nnkBracketExpr, copyNimTree(storedSym),
        newLit(0)))))
  of containerPayloadOption:
    body.add(countCheck(storedSym, 1, atMost = true))
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(storedSym),
      walk(1, copyNimTree(elemSym))))
  of containerPayloadList, containerPayloadVec:
    if chain[0] == containerPayloadVec:
      body.add(vecLengthCheck(0, storedSym))
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(storedSym),
      walk(1, copyNimTree(elemSym))))
  of containerPayloadSigmaSecond, containerPayloadSigmaFirst:
    let memberIx = if chain[0] == containerPayloadSigmaSecond: 1
      else: 0
    let elements = newTree(nnkBracketExpr, copyNimTree(storedSym),
      newLit(memberIx))
    body.add(countCheck(elements, 1))
    if chain[0] == containerPayloadSigmaSecond and
        otherKinds[0] >= 0:
      body.add(newLetStmt(ident(containerSigmaPlaceholder(0)),
        containerOtherCanonicalCode(otherKinds[0], nativeBool,
          newTree(nnkBracketExpr, copyNimTree(storedSym),
            newLit(0)))))
    let elemSym = genSym(nskForVar, "containerChainElement")
    body.add(newTree(nnkForStmt, elemSym, copyNimTree(elements),
      walk(1, copyNimTree(elemSym))))
  else:
    raise newException(ValueError,
      "unknown nested container payload kind " & $chain[0])
  newTree(nnkBlockStmt, newEmptyNode(), body)

proc substIndexedFamilyParameters*(node: NimNode,
    replacements: seq[NimNode]): NimNode =
  ## Copy `node`, replacing each parameter placeholder ident with
  ## its instantiation carrier (itself copied at each occurrence).
  ## A placeholder with no replacement (or a nil one) is left in
  ## place, so the generated code fails closed by name.
  if node.isNil: return nil
  if node.kind in {nnkIdent, nnkSym}:
    for index, replacement in replacements:
      if not replacement.isNil and
          $node == indexedFamilyParameterPlaceholder(index):
        return copyNimTree(replacement)
  result = copyNimNode(node)
  for child in node:
    result.add(substIndexedFamilyParameters(child, replacements))

proc substIndexedFamilyParameterNames*(node: NimNode,
    parameterNames: seq[string],
    replacements: seq[NimNode]): NimNode =
  ## Copy a surface type AST, replacing each parameter name ident
  ## with its instantiation's surface type. A nil replacement
  ## leaves that parameter's name in place (no surface scalar
  ## domain is known for it).
  if node.isNil: return nil
  if node.kind in {nnkIdent, nnkSym}:
    for index, parameterName in parameterNames:
      if parameterName.len > 0 and index < replacements.len and
          not replacements[index].isNil and $node == parameterName:
        return copyNimTree(replacements[index])
  result = copyNimNode(node)
  for child in node:
    result.add(substIndexedFamilyParameterNames(child, parameterNames,
      replacements))

proc definedIndexFunction*(globals: Globals, head: Term,
    allowGeneric = false, allowPayload = false,
    allowPayloadResult = false):
    tuple[name: string, refId: int, arity: int,
      argIsBool: seq[bool], resultIsBool: bool,
      spineKinds: seq[int], resultKindCode: int] =
  ## Classify a descriptor index head as a defined function
  ## (#867, generic telescope #581): a checked definition (not a
  ## constructor, eliminator, or postulate) whose value binders
  ## and result are each Nat or Bool, possibly behind Univ binders
  ## (`gDbl (A : Univ) (n : Nat) : Nat`, `idLen (A : Univ) (x : A)
  ## : Nat` instantiated at Nat/Bool). `spineKinds` records one
  ## entry per telescope binder: -2 = Univ binder (its spine
  ## argument is the instantiation, not a runtime argument), -1 =
  ## erased binder (spine argument present, no runtime argument),
  ## 0/1 = Nat/Bool value binder, >= 2 = value binder whose type
  ## is the Univ binder at spine position `kind - 2`, resolved
  ## against the instantiation at the use site. `resultKindCode`
  ## uses the same encoding. Returns an empty name when the head
  ## is not a defined function at all; a defined function of an
  ## unsupported shape (payload-typed result, implemented binder)
  ## raises by name so the declaration diagnostic says which
  ## restriction bit. With `allowPayload`, a non-scalar value
  ## binder records spine kind -3: the descriptor argument must
  ## be a direct constructor payload field or a compound
  ## defined-function application over payload fields (#581).
  ## With `allowPayloadResult`, a non-scalar result records
  ## result kind -3 (the compound payload argument's callee).
  result = (name: "", refId: -1, arity: 0, argIsBool: @[],
    resultIsBool: false, spineKinds: @[], resultKindCode: -1)
  if head.isNil or head.kind != tR or not head.refIsDefn: return
  if "Nat" notin globals or globals["Nat"].tm.isNil: return
  let natId = globals["Nat"].tm.refId
  let boolId = if "Bool" in globals and not globals["Bool"].tm.isNil:
      globals["Bool"].tm.refId else: -1
  var calleeName = ""
  var calleeEntry: GEntry
  for candidateName, candidateEntry in globals.pairs:
    if not candidateEntry.tm.isNil and candidateEntry.tm.kind == tR and
        candidateEntry.tm.refId == head.refId:
      calleeName = candidateName
      calleeEntry = candidateEntry
      break
  if calleeName.len == 0 or calleeEntry.isDataConstructor or
      calleeEntry.isElim or calleeEntry.isPostulate:
    return (name: "", refId: -1, arity: 0, argIsBool: @[],
      resultIsBool: false, spineKinds: @[], resultKindCode: -1)
  if calleeName in ["add", "mul", "natMin", "not", "ifThenElse",
      "suc", "boolElim"]:
    # Index-language heads classify through their own descriptor
    # forms, never as calls: their bodies are outside the
    # representation fragment and must not enter the runtime closure.
    return (name: "", refId: -1, arity: 0, argIsBool: @[],
      resultIsBool: false, spineKinds: @[], resultKindCode: -1)
  proc scalarKind(term: Term): int =
    ## 0 = Nat, 1 = Bool, -1 = neither.
    if term.isNil or term.kind != tR: return -1
    if term.refId == natId: return 0
    if boolId >= 0 and term.refId == boolId: return 1
    -1
  proc isUnivDom(dom: Term): bool =
    not dom.isNil and (dom.kind == tType or
      (dom.kind == tR and "Univ" in globals and
       not globals["Univ"].tm.isNil and
       dom.refId == globals["Univ"].tm.refId))
  var ty = calleeEntry.ty
  var argIsBool: seq[bool] = @[]
  var spineKinds: seq[int] = @[]
  var univPositions: seq[int] = @[]
  while not ty.isNil and ty.kind == tPi:
    let position = spineKinds.len
    if isUnivDom(ty.dom):
      # A generic helper's Univ binders are not runtime arguments
      # (#581): the spine argument at this position is the type
      # instantiation, which resolves any later binder typed by
      # this parameter. The compiled representation proc is the
      # generic proc (#866) with phantom parameters dropped, so
      # evaluation calls it with the value arguments only.
      spineKinds.add(-2)
      univPositions.add(position)
      ty = ty.scope.bdy
      continue
    var kind = scalarKind(ty.dom)
    if kind < 0 and not ty.dom.isNil and ty.dom.kind == tV:
      # A binder typed by an earlier Univ parameter (`x : A`):
      # its scalar kind is whatever the instantiation at the use
      # site says, resolved there against Nat/Bool.
      let binderPosition = position - 1 - int(ty.dom.idx)
      if binderPosition in univPositions:
        kind = binderPosition + 2
    if kind < 0 and allowPayload and not allowGeneric:
      if ty.impl or ty.qty == q0:
        raise newException(ValueError,
          "runtimeIndexedFamily defined-function index `" & calleeName &
          "` has an implemented or erased payload binder; only plain " &
          "payload arguments behind Univ binders are supported")
      spineKinds.add(-3)
      argIsBool.add(false)
      ty = ty.scope.bdy
      continue
    if kind < 0 and allowGeneric:
      # A non-scalar value argument (a container of the generic
      # parameter) crosses as its representation; only Bool scalar
      # arguments need carrier conversion recorded.
      spineKinds.add(0)
      argIsBool.add(false)
      ty = ty.scope.bdy
      continue
    if kind < 0:
      raise newException(ValueError,
        "runtimeIndexedFamily defined-function index `" & calleeName &
        "` must take only Nat/Bool arguments and return Nat or " &
        "Bool (behind Univ binders instantiated at Nat/Bool); " &
        "payload-typed index arguments must be direct constructor " &
        "payload fields")
    if ty.impl:
      raise newException(ValueError,
        "runtimeIndexedFamily defined-function index `" & calleeName &
        "` has an implemented binder; only plain Nat/Bool " &
        "arguments behind Univ binders are supported")
    if ty.qty == q0:
      # Erased binder: present in the checked spine, absent from
      # the compiled representation proc.
      spineKinds.add(-1)
      ty = ty.scope.bdy
      continue
    spineKinds.add(kind)
    argIsBool.add(kind == 1)
    ty = ty.scope.bdy
  var resultKind = scalarKind(ty)
  if resultKind < 0 and not ty.isNil and ty.kind == tV:
    let binderPosition = spineKinds.len - 1 - int(ty.idx)
    if binderPosition in univPositions:
      resultKind = binderPosition + 2
  if resultKind < 0 and allowPayloadResult:
    resultKind = 0 - 3
  elif resultKind < 0:
    raise newException(ValueError,
      "runtimeIndexedFamily defined-function index `" & calleeName &
      "` must take only Nat/Bool arguments and return Nat or " &
      "Bool (behind Univ binders instantiated at Nat/Bool); " &
      "a payload-typed index result is not supported")
  result = (name: calleeName, refId: head.refId,
    arity: argIsBool.len, argIsBool: argIsBool,
    resultIsBool: resultKind == 1, spineKinds: spineKinds,
    resultKindCode: resultKind)

type RuntimeIndexedFamilyGroupShape* = object
  members*: seq[string]
  ## Per-member index kind (#867): a group may mix Nat- and
  ## Bool-indexed families; each member's index crosses as the
  ## canonical int carrier for its kind.
  memberIndexIsBool*: seq[bool]
  ## Per-member index presence (#867): a group may mix indexed
  ## and unindexed members; an unindexed member's node stores the
  ## fixed index 0, exactly as a standalone unindexed family.
  memberHasIndex*: seq[bool]
  ## Shared uniform Univ parameters (#867): every member declares
  ## the same parameter telescope, and cross-family fields carry
  ## those parameter variables unchanged, so one layout template
  ## substitution serves the whole group. Zero for parameter-free
  ## groups.
  parameterCount*: int
  parameterNames*: seq[string]
  constructors*: seq[RuntimeIndexedFamilyConstructorShape]
  maxChildren*: int

proc runtimeIndexedFamilyShape*(globals: Globals,
    familyName: string): RuntimeIndexedFamilyShape

proc runtimeIndexedFamilyGroupShape*(globals: Globals,
    familyNames: openArray[string]): RuntimeIndexedFamilyGroupShape =
  ## Derive one shared node descriptor for a bounded group of
  ## families (#867; members may mix Nat-indexed, Bool-indexed, and
  ## unindexed shapes). Direct fields of another member become
  ## typed recursive edges; all other payloads retain their
  ## ordinary family-specific codecs.
  if familyNames.len < 2:
    raise newException(ValueError,
      "runtimeIndexedFamilyGroup requires at least two families")
  var orderedMembers = @familyNames
  orderedMembers.sort(proc(a, b: string): int = cmp(a, b))
  for i in 1 ..< orderedMembers.len:
    if orderedMembers[i] == orderedMembers[i - 1]:
      raise newException(ValueError,
        "runtimeIndexedFamilyGroup members must be distinct")
  var sourcePath = ""
  var familyTags = initTable[string, int]()
  for tag, name in orderedMembers:
    if name notin globals:
      raise newException(ValueError,
        "runtimeIndexedFamilyGroup family `" & name & "` is not declared")
    let source = globals[name].loc.source
    if source.len > 0:
      if sourcePath.len == 0: sourcePath = source
      elif sourcePath != source:
        raise newException(ValueError,
          "runtimeIndexedFamilyGroup families must come from one source file")
    familyTags[name] = tag
  result.members = orderedMembers

  for name in orderedMembers:
    let familyShape = runtimeIndexedFamilyShape(globals, name)
    # A group may mix indexed and unindexed members (#867); an
    # unindexed member's node stores the fixed index 0 and its
    # constructors' result descriptor is that literal, so the
    # shared descriptor machinery needs no special case beyond
    # recording which members carry an index.
    if result.memberIndexIsBool.len == 0:
      result.parameterCount = familyShape.parameterCount
      result.parameterNames = familyShape.parameterNames
    elif familyShape.parameterCount != result.parameterCount or
        familyShape.parameterNames != result.parameterNames:
      # One shared layout template serves the group, so the
      # parameter telescope must be identical across members --
      # same count and same names, since payload surface types
      # spell the parameters by name (#867).
      raise newException(ValueError,
        "runtimeIndexedFamilyGroup members must share one uniform " &
        "Univ parameter telescope; `" & name & "` declares " &
        $familyShape.parameterCount & " parameter(s) where the " &
        "group declares " & $result.parameterCount)
    result.memberIndexIsBool.add(familyShape.indexIsBool)
    result.memberHasIndex.add(familyShape.hasIndex)
    for originalCtor in familyShape.constructors:
      var ctor = originalCtor
      ctor.familyTag = familyTags[name]
      var edgePositions = ctor.recursiveArgumentPositions
      var edgeIndices = ctor.recursiveArgumentIndices
      var edgeFamilies = newSeq[int](edgePositions.len)
      for i in 0 ..< edgeFamilies.len:
        edgeFamilies[i] = familyTags[name]

      var groupedExternal: seq[int] = @[]
      for i, externalName in ctor.externalIndexedFamilyNames:
        if externalName notin familyTags: continue
        let position = ctor.externalIndexedFamilyArguments[i]
        # A group edge shares the group's one layout template, so
        # a member payload must carry the shared uniform parameter
        # variables; a concrete instantiation (`GB Nat n` inside a
        # parameterized group) is an ordinary payload field of a
        # standalone family but cannot be a group edge (#867).
        let parameterArgs = ctor.externalIndexedFamilyParameterArgs[i]
        var uniform = parameterArgs.len == result.parameterCount
        if uniform:
          for parameterIndex, arg in parameterArgs:
            if arg.isNil or arg.kind != tV or
                int(arg.idx) != result.parameterCount + position - 1 -
                  parameterIndex:
              uniform = false
              break
        if not uniform:
          raise newException(ValueError,
            "runtimeIndexedFamilyGroup constructor `" & ctor.name &
            "` field of parameterized family `" & externalName &
            "` must carry the shared uniform Univ parameters")
        groupedExternal.add(position)
        edgePositions.add(position)
        edgeIndices.add(ctor.externalIndexedFamilyIndexExprs[i])
        edgeFamilies.add(familyTags[externalName])

      # Higher-order recursive payloads (#581): the stored closure
      # produces a node of the shared group layout, so its target
      # must be a group member carrying the uniform parameters
      # (parameter variables sit under the telescope binders).
      for i, hoName in ctor.hoPayloadFamilies:
        if hoName notin familyTags:
          raise newException(ValueError,
            "runtimeIndexedFamilyGroup constructor `" & ctor.name &
            "` higher-order payload target `" & hoName &
            "` is not a group member; parameter, scalar, and " &
            "external higher-order payloads do not admit in a " &
            "mutual group")
        let position = ctor.hoPayloadArguments[i]
        let parameterArgs = ctor.hoPayloadParameterArgs[i]
        var uniform = parameterArgs.len == result.parameterCount
        if uniform:
          for parameterIndex, arg in parameterArgs:
            if arg.isNil or arg.kind != tV or
                int(arg.idx) != result.parameterCount + position +
                  ctor.hoPayloadTeleIsBool[i].len - 1 - parameterIndex:
              uniform = false
              break
        if not uniform:
          raise newException(ValueError,
            "runtimeIndexedFamilyGroup constructor `" & ctor.name &
            "` higher-order payload of parameterized family `" &
            hoName & "` must carry the shared uniform Univ parameters")

      # Nested container payloads (#581): stored elements are
      # nodes of the shared group layout, so the target must be a
      # group member carrying the uniform parameters (parameter
      # variables sit under the Sigma binder for the dependent
      # member-second form).
      for i, containerName in ctor.containerPayloadFamilies:
        if containerName notin familyTags:
          raise newException(ValueError,
            "runtimeIndexedFamilyGroup constructor `" & ctor.name &
            "` nested container payload target `" & containerName &
            "` is not a group member")
        let position = ctor.containerPayloadArguments[i]
        let parameterArgs = ctor.containerPayloadParameterArgs[i]
        var uniform = parameterArgs.len == result.parameterCount
        if uniform:
          for parameterIndex, arg in parameterArgs:
            if arg.isNil or arg.kind != tV or
                int(arg.idx) != result.parameterCount + position +
                  ctor.containerPayloadChains[i].count(
                    containerPayloadSigmaSecond) +
                  ctor.containerPayloadHoTeleIsBool[i].len -
                  1 - parameterIndex:
              uniform = false
              break
        if not uniform:
          raise newException(ValueError,
            "runtimeIndexedFamilyGroup constructor `" & ctor.name &
            "` nested container payload of parameterized family `" &
            containerName &
            "` must carry the shared uniform Univ parameters")

      # Keep recursive edges in constructor argument order so generated
      # layouts, constructors, and validators share one stable ABI.
      var edgeOrder = newSeq[int](edgePositions.len)
      for i in 0 ..< edgeOrder.len: edgeOrder[i] = i
      edgeOrder.sort(proc(a, b: int): int =
        cmp(edgePositions[a], edgePositions[b]))
      var sortedPositions, sortedFamilies: seq[int]
      var sortedIndices: seq[RuntimeNatIndexExpr]
      for i in edgeOrder:
        sortedPositions.add(edgePositions[i])
        sortedIndices.add(edgeIndices[i])
        sortedFamilies.add(edgeFamilies[i])
      ctor.recursiveArgumentPositions = sortedPositions
      ctor.recursiveArgumentIndices = sortedIndices
      ctor.recursiveArgumentFamilies = sortedFamilies

      if groupedExternal.len > 0:
        # A scalar binder referenced only by a cross-family child
        # index was an ordinary payload in the single-family shape
        # (the referenced filter drops unreferenced Bool binders);
        # as a group recursive edge its value must be stored in the
        # node's scalar-argument array so validation, the codec,
        # and the fold can evaluate the child index (#867). Move
        # newly retained binders out of the payload layout.
        var edgeReferenced: seq[int] = @[]
        proc collectEdgeReferenced(expr: RuntimeNatIndexExpr) =
          case expr.kind
          of rnieArgument:
            if expr.argumentPosition notin edgeReferenced:
              edgeReferenced.add(expr.argumentPosition)
          of rnieSuc, rnieNot:
            if not expr.operand.isNil:
              collectEdgeReferenced(expr.operand[])
          of rnieAdd, rnieMul, rnieMin:
            if not expr.left.isNil: collectEdgeReferenced(expr.left[])
            if not expr.right.isNil: collectEdgeReferenced(expr.right[])
          of rnieIf:
            if not expr.condition.isNil:
              collectEdgeReferenced(expr.condition[])
            if not expr.thenIndex.isNil:
              collectEdgeReferenced(expr.thenIndex[])
            if not expr.elseIndex.isNil:
              collectEdgeReferenced(expr.elseIndex[])
          of rnieCall:
            for arg in expr.callArgs:
              if not arg.isNil: collectEdgeReferenced(arg[])
          of rnieElim:
            if not expr.elimZero.isNil:
              collectEdgeReferenced(expr.elimZero[])
            if not expr.elimStep.isNil:
              collectEdgeReferenced(expr.elimStep[])
            if not expr.elimScrut.isNil:
              collectEdgeReferenced(expr.elimScrut[])
            if not expr.elimLength.isNil:
              collectEdgeReferenced(expr.elimLength[])
          of rnieConstructor:
            for arg in expr.ctorArgs:
              if not arg.isNil: collectEdgeReferenced(arg[])
            if not expr.ctorLength.isNil:
              collectEdgeReferenced(expr.ctorLength[])
          of rnieLiteral, rniePayloadArgument, rniePlaceholder:
            discard
        for edgeIndex in ctor.recursiveArgumentIndices:
          collectEdgeReferenced(edgeIndex)
        var ctorBinders: seq[Term] = @[]
        if ctor.name in globals:
          var ctorTy = globals[ctor.name].ty
          while not ctorTy.isNil and ctorTy.kind == tPi:
            ctorBinders.add(ctorTy)
            ctorTy = ctorTy.scope.bdy
        var movedFromPayload: seq[int] = @[]
        for position in edgeReferenced:
          if position in ctor.natArgumentPositions: continue
          # Descriptor positions exclude the shared parameter
          # binders at the head of the constructor telescope (#867).
          let binderPosition = position + result.parameterCount
          if position < 0 or binderPosition >= ctorBinders.len: continue
          let dom = ctorBinders[binderPosition].dom
          var domName = ""
          if not dom.isNil and dom.kind == tR:
            for candidateName, candidateEntry in globals.pairs:
              if not candidateEntry.tm.isNil and
                  candidateEntry.tm.kind == tR and
                  candidateEntry.tm.refId == dom.refId:
                domName = candidateName
          if domName notin ["Nat", "Bool"]: continue
          ctor.natArgumentPositions.add(position)
          if domName == "Bool" and
              position notin ctor.boolArgumentPositions:
            ctor.boolArgumentPositions.add(position)
          if ctor.natArgumentBinderNames[position].len == 0:
            let binder = ctorBinders[binderPosition]
            ctor.natArgumentBinderNames[position] =
              if binder.scope.adv.len > 0 and binder.scope.adv != "_":
                binder.scope.adv
              else: "runtimeIndexedArg" & $position
          movedFromPayload.add(position)
        ctor.natArgumentPositions.sort()
        ctor.boolArgumentPositions.sort()
        if movedFromPayload.len > 0:
          var keptPayloadPositions: seq[int] = @[]
          var keptPayloadTypes: seq[Term] = @[]
          for i, position in ctor.payloadArgumentPositions:
            if position in movedFromPayload: continue
            keptPayloadPositions.add(position)
            keptPayloadTypes.add(ctor.payloadTypes[i])
          ctor.payloadArgumentPositions = keptPayloadPositions
          ctor.payloadTypes = keptPayloadTypes
        var keptPositions, keptExternalArguments: seq[int]
        var keptPayloadTypes: seq[Term]
        var keptExternalNames: seq[string]
        var keptExternalIndices: seq[Term]
        var keptExternalIndexExprs: seq[RuntimeNatIndexExpr]
        var keptExternalIndexIsBool: seq[bool]
        var keptExternalParameterArgs: seq[seq[Term]]
        for i, position in ctor.payloadArgumentPositions:
          if position in groupedExternal: continue
          keptPositions.add(position)
          keptPayloadTypes.add(ctor.payloadTypes[i])
        for i, position in ctor.externalIndexedFamilyArguments:
          if position in groupedExternal: continue
          keptExternalArguments.add(position)
          keptExternalNames.add(ctor.externalIndexedFamilyNames[i])
          keptExternalIndices.add(ctor.externalIndexedFamilyIndices[i])
          keptExternalIndexExprs.add(
            ctor.externalIndexedFamilyIndexExprs[i])
          keptExternalIndexIsBool.add(
            ctor.externalIndexedFamilyIndexIsBool[i])
          keptExternalParameterArgs.add(
            ctor.externalIndexedFamilyParameterArgs[i])
        ctor.payloadArgumentPositions = keptPositions
        ctor.payloadTypes = keptPayloadTypes
        ctor.externalIndexedFamilyArguments = keptExternalArguments
        ctor.externalIndexedFamilyNames = keptExternalNames
        ctor.externalIndexedFamilyIndices = keptExternalIndices
        ctor.externalIndexedFamilyIndexExprs = keptExternalIndexExprs
        ctor.externalIndexedFamilyIndexIsBool = keptExternalIndexIsBool
        ctor.externalIndexedFamilyParameterArgs =
          keptExternalParameterArgs

      result.maxChildren = max(result.maxChildren,
        ctor.recursiveArgumentPositions.len)
      result.constructors.add(ctor)
  result.constructors.sort(proc(a, b: RuntimeIndexedFamilyConstructorShape): int =
    cmp(a.refId, b.refId))

proc runtimeIndexedFamilyShape*(globals: Globals,
    familyName: string): RuntimeIndexedFamilyShape =
  ## Describe an unindexed, Nat-indexed, or Bool-indexed family --
  ## optionally with uniform Univ parameters before the index, or
  ## before Univ itself for a parameterized unindexed family
  ## (#867) -- with literal/variable/arithmetic result indices,
  ## scalar/Vec/opaque/parameter payloads, cross-family indexed
  ## payloads, and same-family recursive fields. A Bool index is
  ## stored in the node's int index field as the canonical carrier
  ## (false = 0, true = 1); its descriptor index language is the
  ## literal constructors, direct Bool constructor arguments, `not`,
  ## and conditionals. Nat descriptor indices additionally admit
  ## `natMin` and `boolElim` conditionals over Bool arguments.
  ## Descriptor argument positions exclude the parameter binders,
  ## so they align with the eliminator's constructor arity; payload
  ## types keep referencing the parameter variables.
  if familyName notin globals or "Nat" notin globals:
    raise newException(ValueError,
      "runtimeIndexedFamily requires family and Nat declarations")
  let family = globals[familyName]
  let natId = globals["Nat"].tm.refId
  let boolId = if "Bool" in globals and not globals["Bool"].tm.isNil:
      globals["Bool"].tm.refId else: -1
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      family.ty.isNil:
    raise newException(ValueError,
      "runtimeIndexedFamily supports data families only")
  var familyTy = family.ty
  var parameterNames: seq[string] = @[]
  while not familyTy.isNil and familyTy.kind == tPi and
      not familyTy.dom.isNil and familyTy.dom.kind == tType:
    # Uniform Univ parameters before the index, or before Univ
    # itself for a parameterized unindexed family (#867).
    # Duplicate parameter names fail closed by name (payload
    # surface types spell the parameters by name, so a duplicate
    # would be ambiguous).
    if familyTy.qty == q0 or familyTy.impl:
      raise newException(ValueError,
        "runtimeIndexedFamily does not support erased or implemented families")
    let parameterName = if familyTy.scope.adv.len > 0 and
        familyTy.scope.adv != "_": familyTy.scope.adv
      else: "EponymFamilyParameter" & $parameterNames.len
    if parameterName in parameterNames:
      raise newException(ValueError,
        "runtimeIndexedFamily parameter names must be distinct; `" &
        parameterName & "` is declared twice")
    parameterNames.add(parameterName)
    familyTy = familyTy.scope.bdy
  let parameterCount = parameterNames.len
  let indexedNat = not familyTy.isNil and familyTy.kind == tPi and
    not familyTy.dom.isNil and familyTy.dom.kind == tR and
    familyTy.dom.refId == natId and
    not familyTy.scope.bdy.isNil and familyTy.scope.bdy.kind == tType
  let indexedBool = boolId >= 0 and not familyTy.isNil and
    familyTy.kind == tPi and not familyTy.dom.isNil and
    familyTy.dom.kind == tR and familyTy.dom.refId == boolId and
    not familyTy.scope.bdy.isNil and familyTy.scope.bdy.kind == tType
  let indexed = indexedNat or indexedBool
  let unindexed = not familyTy.isNil and familyTy.kind == tType
  if indexed and (familyTy.qty == q0 or familyTy.impl):
    raise newException(ValueError,
      "runtimeIndexedFamily does not support erased or implemented families")
  if not indexed and not unindexed:
    raise newException(ValueError,
      "runtimeIndexedFamily supports unindexed, Nat -> Univ, " &
      "Bool -> Univ, or Univ parameters before Univ or a Nat/Bool index")
  result.hasIndex = indexed
  result.indexIsBool = indexedBool
  result.parameterCount = parameterCount
  result.parameterNames = parameterNames
  let offset = parameterCount

  proc args(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = args(term.fn)
      result.add(term.arg)
  proc familyAppliedTo(term: Term, expectedHead: int): seq[Term] =
    if term.isNil or opaqueTypeHeadId(term) != expectedHead: return @[]
    args(term)
  proc mentionsFamilyRef(term: Term): bool =
    ## Whether a field type mentions this family anywhere
    ## (recursive, container, or higher-order occurrence).
    if term.isNil: return false
    case term.kind
    of tR: term.refId == family.tm.refId
    of tApp:
      mentionsFamilyRef(term.fn) or mentionsFamilyRef(term.arg)
    of tPi, tSi, tLam:
      mentionsFamilyRef(term.dom) or
        mentionsFamilyRef(term.scope.bdy)
    of tPair:
      mentionsFamilyRef(term.pFst) or mentionsFamilyRef(term.pSnd)
    of tFst, tSnd, tAbsurd:
      mentionsFamilyRef(term.sub)
    of tLet:
      mentionsFamilyRef(term.letVal) or
        mentionsFamilyRef(term.letTy) or
        mentionsFamilyRef(term.letScope.bdy)
    else: false
  proc isPlainFamily(term: Term): bool =
    not term.isNil and term.kind == tR and term.refId == family.tm.refId
  proc globalNameForRef(refId: int): string =
    for candidateName, candidateEntry in globals.pairs:
      if not candidateEntry.tm.isNil and candidateEntry.tm.kind == tR and
          candidateEntry.tm.refId == refId:
        return candidateName
  proc indexExpr(term: Term, bindersInScope: int,
      placeholders: seq[DescriptorPlaceholder] = @[]):
      RuntimeNatIndexExpr
  proc boolIndexExpr(term: Term, bindersInScope: int,
      placeholders: seq[DescriptorPlaceholder] = @[]):
      RuntimeNatIndexExpr
  proc recordExternalIndexedFamily(ctor: var RuntimeIndexedFamilyConstructorShape,
      position: int, dom: Term) =
    ## Record a payload field whose type is another declared family
    ## -- indexed, unindexed, or parameterized either way (#867) --
    ## so group derivation can turn a member payload into a
    ## recursive edge and both boundary validators can recurse
    ## into the payload node. A parameterized payload family may
    ## be instantiated at this family's uniform parameter
    ## variables or concretely (`PTree Nat`): the layout
    ## derivation substitutes the child template per instantiation,
    ## so a concrete payload is an ordinary payload field. Only a
    ## group edge still demands the uniform variables, because the
    ## shared group node template is substituted once for the
    ## whole group; group derivation checks that from the recorded
    ## parameter arguments.
    var payloadHead = dom
    var payloadArgs: seq[Term] = @[]
    while not payloadHead.isNil and payloadHead.kind == tApp:
      payloadArgs.add(payloadHead.arg)
      payloadHead = payloadHead.fn
    payloadArgs.reverse()
    if payloadHead.isNil or payloadHead.kind != tR or
        payloadHead.refId == family.tm.refId:
      return
    # A Vec payload matches the parameterized indexed shape but is
    # owned by the vector-payload recording, not this one. Nat and
    # Bool are scalar payloads (their binders may move into the
    # node's scalar-argument array), and List/Option payloads are
    # owned by the container scalar validation; none is a node
    # payload even though each has constructors.
    if payloadHead.refId == natId or
        (boolId >= 0 and payloadHead.refId == boolId):
      return
    for containerName in ["Vec", "List", "Option"]:
      if containerName in globals and
          not globals[containerName].tm.isNil and
          payloadHead.refId == globals[containerName].tm.refId:
        return
    let payloadName = globalNameForRef(payloadHead.refId)
    if payloadName.len == 0: return
    let payloadEntry = globals[payloadName]
    if payloadEntry.tm.isNil or payloadEntry.tm.refIsDefn:
      return
    var payloadTy = payloadEntry.ty
    var payloadParameterCount = 0
    while not payloadTy.isNil and payloadTy.kind == tPi and
        not payloadTy.dom.isNil and payloadTy.dom.kind == tType:
      inc payloadParameterCount
      payloadTy = payloadTy.scope.bdy
    let payloadUnindexed = not payloadTy.isNil and
      payloadTy.kind == tType
    let payloadIndexedNat = not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == natId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    let payloadIndexedBool = boolId >= 0 and not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == boolId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    if not payloadUnindexed and not payloadIndexedNat and
        not payloadIndexedBool:
      return
    if payloadArgs.len != payloadParameterCount +
        (if payloadUnindexed: 0 else: 1):
      return
    # Only a family with constructors is a node payload; a plain
    # mapped type (Nat, Bool, an opaque runtimeType) keeps its
    # ordinary payload handling.
    var hasConstructors = false
    for _, candidate in globals.pairs:
      if candidate.isDataConstructor and not candidate.ty.isNil:
        var ret = candidate.ty
        while not ret.isNil and ret.kind == tPi:
          ret = ret.scope.bdy
        if not ret.isNil and
            opaqueTypeHeadId(ret) == payloadHead.refId:
          hasConstructors = true
          break
    if not hasConstructors:
      return
    ctor.externalIndexedFamilyArguments.add(position)
    ctor.externalIndexedFamilyNames.add(payloadName)
    ctor.externalIndexedFamilyParameterArgs.add(
      payloadArgs[0 ..< payloadParameterCount])
    if payloadUnindexed:
      ctor.externalIndexedFamilyIndices.add(nil)
      ctor.externalIndexedFamilyIndexExprs.add(RuntimeNatIndexExpr(
        kind: rnieLiteral, literal: 0))
      ctor.externalIndexedFamilyIndexIsBool.add(false)
    else:
      ctor.externalIndexedFamilyIndices.add(payloadArgs[^1])
      ctor.externalIndexedFamilyIndexExprs.add(
        if payloadIndexedBool: boolIndexExpr(payloadArgs[^1], position)
        else: indexExpr(payloadArgs[^1], position))
      ctor.externalIndexedFamilyIndexIsBool.add(payloadIndexedBool)
  proc isNat(term: Term): bool =
    not term.isNil and term.kind == tR and term.refId == natId
  proc isBool(term: Term): bool =
    boolId >= 0 and not term.isNil and term.kind == tR and
      term.refId == boolId
  proc classifyTeleDomain(term: Term, bindersInScope: int,
      path: string,
      placeholders: seq[DescriptorPlaceholder] = @[],
      inFunc = false): TeleDomainDesc =
    ## Classify one higher-order telescope binder domain (#581)
    ## into its kind tree. Leaves are Nat/Bool/unit, a uniform
    ## family parameter, or a mapped record/datatype application;
    ## List/Vec/Option/Sigma/function domains compose. A domain
    ## mentioning the family itself, an erased/implicit binder,
    ## or a bare binder variable fails closed by name. Vec
    ## lengths classify in the descriptor index language against
    ## the constructor telescope plus earlier telescope binders
    ## (`bindersInScope`), with Sigma binders as placeholders.
    if term.isNil:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload telescope " &
        "domain is missing")
    if isNat(term):
      return TeleDomainDesc(tree: "nat")
    if isBool(term):
      return TeleDomainDesc(tree: "bool")
    if term.kind == tV:
      let idx = int(term.idx)
      let paramBase = placeholders.len + bindersInScope
      if idx >= paramBase and
          idx < paramBase + parameterCount:
        let k = parameterCount - 1 - (idx - paramBase)
        return TeleDomainDesc(tree: "param(" & $k & ")")
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload telescope " &
        "domain must not be a bare binder variable")
    if term.kind == tSi:
      if term.qty == q0 or term.impl:
        raise newException(ValueError,
          "runtimeIndexedFamily higher-order payload telescope " &
          "Sigma binder must be explicit and unerased")
      let first = classifyTeleDomain(term.dom, bindersInScope,
        path & "a", placeholders, inFunc)
      let placeholder: DescriptorPlaceholder = (
        name: "eponymTeleSigma" & path,
        isBool: first.tree == "bool",
        isPayload: false, forbiddenReason: if inFunc:
            "runtimeIndexedFamily higher-order payload " &
            "telescope Vec length under a function domain " &
            "mentions a Sigma binder"
          elif first.tree notin ["nat", "bool"]:
            "runtimeIndexedFamily higher-order payload " &
            "telescope Vec length mentions a Sigma binder " &
            "whose type is not Nat or Bool"
          else: "")
      let second = classifyTeleDomain(term.scope.bdy,
        bindersInScope, path & "b",
        @[placeholder] & placeholders, inFunc)
      return TeleDomainDesc(
        tree: "sigma(" & first.tree & "," & second.tree & ")",
        vecLengths: first.vecLengths & second.vecLengths)
    if term.kind == tPi:
      if term.qty == q0 or term.impl:
        raise newException(ValueError,
          "runtimeIndexedFamily higher-order payload telescope " &
          "function domain binder must be explicit and unerased")
      let dom = classifyTeleDomain(term.dom, bindersInScope,
        path & "a", placeholders, inFunc)
      # The codomain binder is not materialized for validation;
      # a Vec length mentioning it records unchecked.
      let codPlaceholder: DescriptorPlaceholder = (
        name: "", isBool: false,
        isPayload: false, forbiddenReason: "runtimeIndexedFamily higher-order " &
          "payload telescope Vec length under a function " &
          "domain mentions its binder")
      var cod: TeleDomainDesc
      try:
        cod = classifyTeleDomain(term.scope.bdy, bindersInScope,
          path & "b", @[codPlaceholder] & placeholders, true)
      except ValueError:
        # A codomain mentioning its binder as a type (dependent
        # function domain) has no descriptor carrier yet.
        raise newException(ValueError,
          "runtimeIndexedFamily higher-order payload telescope " &
          "function domain must not be dependent")
      return TeleDomainDesc(
        tree: "func(" & dom.tree & "," & cod.tree & ")",
        vecLengths: dom.vecLengths & cod.vecLengths)
    var head = term
    var appArgs: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      appArgs.add(head.arg)
      head = head.fn
    appArgs.reverse()
    if head.isNil or head.kind != tR:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload telescope " &
        "domains must be Nat, Bool, List, Vec, Option, Sigma, " &
        "function, parameter, or mapped record types")
    if head.refId == family.tm.refId:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload telescope " &
        "domain must not mention the family itself")
    let headName = globalNameForRef(head.refId)
    if headName == "unitTy" and appArgs.len == 0:
      return TeleDomainDesc(tree: "unit")
    if headName in ["List", "Option"] and appArgs.len == 1:
      let elem = classifyTeleDomain(appArgs[0], bindersInScope,
        path & "e", placeholders, inFunc)
      return TeleDomainDesc(
        tree: (if headName == "List": "list(" else: "option(") &
          elem.tree & ")",
        vecLengths: elem.vecLengths)
    if headName == "Vec" and appArgs.len == 2:
      let elem = classifyTeleDomain(appArgs[0], bindersInScope,
        path & "e", placeholders, inFunc)
      var lengthExpr = RuntimeNatIndexExpr(kind: rnieLiteral,
        literal: -1)
      if not inFunc:
        lengthExpr = indexExpr(appArgs[1], bindersInScope,
          placeholders)
      return TeleDomainDesc(
        tree: "vec(" & elem.tree & ")",
        vecLengths: @[lengthExpr] & elem.vecLengths)
    if headName.len == 0:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload telescope " &
        "domain head is not a declared type")
    # Mapped record / datatype application: children classify
    # where they are types; index arguments record as unit.
    var tree = "app(" & headName
    var lengths: seq[RuntimeNatIndexExpr] = @[]
    for i, arg in appArgs:
      var child = TeleDomainDesc(tree: "unit")
      if not arg.isNil and arg.kind in {tR, tApp, tPi, tSi, tV}:
        try:
          child = classifyTeleDomain(arg, bindersInScope,
            path & $i, placeholders, inFunc)
        except ValueError:
          child = TeleDomainDesc(tree: "unit")
      tree.add("," & child.tree)
      lengths.add(child.vecLengths)
    tree.add(")")
    TeleDomainDesc(tree: tree, vecLengths: lengths)
  proc checkTeleScalarLeaves(expr: RuntimeNatIndexExpr,
      position: int, teleDomains: seq[TeleDomainDesc]) =
    ## A compound telescope binder has no scalar carrier: an
    ## index (or Vec length) mentioning it directly as a Nat/Bool
    ## leaf fails closed by name; `length xs`-style payload
    ## mentions are the admitted form.
    case expr.kind
    of rnieArgument:
      let teleIx = expr.argumentPosition - position
      if teleIx >= 0 and teleIx < teleDomains.len and
          not teleDomainIsScalar(teleDomains[teleIx]):
        raise newException(ValueError,
          "runtimeIndexedFamily higher-order payload index " &
          "mentions a compound telescope argument as a scalar; " &
          "mention it through a defined function such as length")
    of rnieSuc, rnieNot:
      if not expr.operand.isNil:
        checkTeleScalarLeaves(expr.operand[], position,
          teleDomains)
    of rnieAdd, rnieMul, rnieMin:
      if not expr.left.isNil:
        checkTeleScalarLeaves(expr.left[], position, teleDomains)
      if not expr.right.isNil:
        checkTeleScalarLeaves(expr.right[], position,
          teleDomains)
    of rnieIf:
      for child in [expr.condition, expr.thenIndex,
          expr.elseIndex]:
        if not child.isNil:
          checkTeleScalarLeaves(child[], position, teleDomains)
    of rnieCall:
      for arg in expr.callArgs:
        if not arg.isNil:
          checkTeleScalarLeaves(arg[], position, teleDomains)
    of rnieElim:
      for child in [expr.elimZero, expr.elimStep, expr.elimScrut,
          expr.elimLength]:
        if not child.isNil:
          checkTeleScalarLeaves(child[], position, teleDomains)
    else: discard
  proc recordHoPayload(ctor: var RuntimeIndexedFamilyConstructorShape,
      position: int, dom: Term) =
    ## Record a higher-order payload (#581): a field
    ## `Pi tele. Target` with classified telescope domains and
    ## Target this family or a group member (recursive; group
    ## derivation / the declaration site rejects a target
    ## outside the shared layout), a uniform Univ parameter
    ## (`Nat -> A`), a scalar (`Nat -> Nat` / `Nat -> Bool`),
    ## or another declared unparameterized family
    ## (`Nat -> Fam (suc zero)`). A non-recursive target's
    ## telescope is scalar-only (Nat/Bool/unit domains
    ## mentioning no parameter); its produced value validates
    ## per invocation at read sites. The child index may
    ## mention earlier constructor arguments and telescope
    ## binders; binder i encodes as argument position
    ## `position + i`.
    if dom.isNil or dom.kind != tPi: return
    var teleIsBool: seq[bool] = @[]
    var teleDomains: seq[TeleDomainDesc] = @[]
    var head = dom
    while not head.isNil and head.kind == tPi:
      if head.qty == q0 or head.impl:
        raise newException(ValueError,
          "runtimeIndexedFamily higher-order payload telescope " &
          "binders must be explicit and unerased")
      let desc = classifyTeleDomain(head.dom,
        position + teleDomains.len, "")
      teleDomains.add(desc)
      teleIsBool.add(desc.tree == "bool")
      head = head.scope.bdy
    proc checkNonRecursiveTele(targetKind: string) =
      for desc in teleDomains:
        if desc.tree notin ["nat", "bool", "unit"]:
          raise newException(ValueError,
            "runtimeIndexedFamily higher-order payload " &
            "telescope domain `" & desc.tree & "` does not " &
            "admit for a " & targetKind & " target; " &
            "non-recursive higher-order payload telescopes " &
            "must be Nat, Bool, or unit domains mentioning " &
            "no family parameter")
    if not head.isNil and head.kind == tV:
      # Parameter codomain (`Nat -> A`): the parameter
      # variables sit under the telescope binders and the
      # earlier constructor arguments.
      let idx = int(head.idx)
      let paramBase = teleDomains.len + position
      if idx >= paramBase and idx < paramBase + parameterCount:
        let parameterIndex = parameterCount - 1 - (idx - paramBase)
        checkNonRecursiveTele("parameter")
        ctor.hoPayloadArguments.add(position)
        ctor.hoPayloadFamilies.add(
          parameterNames[parameterIndex])
        ctor.hoPayloadParameterArgs.add(@[])
        ctor.hoPayloadTeleIsBool.add(teleIsBool)
        ctor.hoPayloadTeleDomains.add(teleDomains)
        ctor.hoPayloadIndices.add(RuntimeNatIndexExpr(
          kind: rnieLiteral, literal: 0))
        ctor.hoPayloadIndexIsBool.add(false)
        return
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload must return " &
        "a declared family, a family parameter, or a scalar")
    var payloadHead = head
    var payloadArgs: seq[Term] = @[]
    while not payloadHead.isNil and payloadHead.kind == tApp:
      payloadArgs.add(payloadHead.arg)
      payloadHead = payloadHead.fn
    payloadArgs.reverse()
    if payloadHead.isNil or payloadHead.kind != tR:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload must return a " &
        "declared family")
    let payloadName = globalNameForRef(payloadHead.refId)
    if payloadName.len == 0 or payloadName notin globals or
        globals[payloadName].tm.isNil or
        globals[payloadName].tm.refIsDefn:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload must return a " &
        "declared family, a family parameter, or a scalar")
    if payloadName in ["Nat", "Bool"] and payloadArgs.len == 0:
      # Scalar codomain (`Nat -> Nat`, `Nat -> Bool`): the
      # produced scalar validates its canonical domain per
      # invocation at read sites.
      checkNonRecursiveTele("scalar")
      ctor.hoPayloadArguments.add(position)
      ctor.hoPayloadFamilies.add(payloadName)
      ctor.hoPayloadParameterArgs.add(@[])
      ctor.hoPayloadTeleIsBool.add(teleIsBool)
      ctor.hoPayloadTeleDomains.add(teleDomains)
      ctor.hoPayloadIndices.add(RuntimeNatIndexExpr(
        kind: rnieLiteral, literal: 0))
      ctor.hoPayloadIndexIsBool.add(false)
      return
    if payloadName == "unitTy":
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload target " &
        "`unitTy` does not admit yet")
    var payloadTy = globals[payloadName].ty
    var payloadParameterCount = 0
    while not payloadTy.isNil and payloadTy.kind == tPi and
        not payloadTy.dom.isNil and payloadTy.dom.kind == tType:
      inc payloadParameterCount
      payloadTy = payloadTy.scope.bdy
    let payloadUnindexed = not payloadTy.isNil and
      payloadTy.kind == tType
    let payloadIndexedNat = not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == natId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    let payloadIndexedBool = boolId >= 0 and not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == boolId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    if not payloadUnindexed and not payloadIndexedNat and
        not payloadIndexedBool:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload target must be " &
        "unindexed or Nat/Bool-indexed")
    if payloadArgs.len != payloadParameterCount +
        (if payloadUnindexed: 0 else: 1):
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload target " &
        "application has the wrong arity")
    var hasConstructors = false
    for _, candidate in globals.pairs:
      if candidate.isDataConstructor and not candidate.ty.isNil:
        var ret = candidate.ty
        while not ret.isNil and ret.kind == tPi:
          ret = ret.scope.bdy
        if not ret.isNil and
            opaqueTypeHeadId(ret) == payloadHead.refId:
          hasConstructors = true
          break
    if not hasConstructors:
      raise newException(ValueError,
        "runtimeIndexedFamily higher-order payload target has no " &
        "constructors")
    ctor.hoPayloadArguments.add(position)
    ctor.hoPayloadFamilies.add(payloadName)
    ctor.hoPayloadParameterArgs.add(
      payloadArgs[0 ..< payloadParameterCount])
    ctor.hoPayloadTeleIsBool.add(teleIsBool)
    ctor.hoPayloadTeleDomains.add(teleDomains)
    if payloadUnindexed:
      ctor.hoPayloadIndices.add(RuntimeNatIndexExpr(
        kind: rnieLiteral, literal: 0))
      ctor.hoPayloadIndexIsBool.add(false)
    else:
      let indexDescriptor =
        if payloadIndexedBool:
          boolIndexExpr(payloadArgs[^1], position + teleIsBool.len)
        else:
          indexExpr(payloadArgs[^1], position + teleIsBool.len)
      checkTeleScalarLeaves(indexDescriptor, position,
        teleDomains)
      ctor.hoPayloadIndices.add(indexDescriptor)
      ctor.hoPayloadIndexIsBool.add(payloadIndexedBool)
  proc recordContainerPayload(ctor: var RuntimeIndexedFamilyConstructorShape,
      position: int, dom: Term) =
    ## Record a nested container payload (#581): a field built
    ## from Option/List/Vec/Sigma layers around a declared
    ## family (this family or a group member; the declaration
    ## site rejects a target outside the shared layout, like
    ## higher-order payloads), at arbitrary depth. The element
    ## index may mention earlier constructor arguments and
    ## enclosing Sigma binders (placeholder leaves named by
    ## layer for a deep chain; the one-level Sigma form keeps
    ## the telescope-leaf encoding, binder = field position).
    ## A Sigma other component below the outermost layer must
    ## be Nat or Bool (it boxes in canonical int form); the
    ## outermost may be any mapped carrier, stored beside the
    ## element sequence.
    if dom.isNil: return
    var wrapperNameCache = initTable[string, bool]()
    proc mentionsBinder(t: Term, depth: int): bool =
      if t.isNil: return false
      case t.kind
      of tV: int(t.idx) == depth
      of tApp: mentionsBinder(t.fn, depth) or
        mentionsBinder(t.arg, depth)
      of tPi, tSi, tLam:
        mentionsBinder(t.dom, depth) or
          mentionsBinder(t.scope.bdy, depth + 1)
      of tPair:
        mentionsBinder(t.pFst, depth) or
          mentionsBinder(t.pSnd, depth + 1)
      of tFst, tSnd, tAbsurd:
        mentionsBinder(t.sub, depth)
      of tLet:
        mentionsBinder(t.letVal, depth) or
          mentionsBinder(t.letTy, depth) or
          mentionsBinder(t.letScope.bdy, depth + 1)
      else: false
    proc familyHead(t: Term): tuple[name: string, args: seq[Term]] =
      var head = t
      var args: seq[Term] = @[]
      while not head.isNil and head.kind == tApp:
        args.add(head.arg)
        head = head.fn
      args.reverse()
      if head.isNil or head.kind != tR: return ("", @[])
      (globalNameForRef(head.refId), args)
    proc isFamilyName(name: string): bool =
      ## A declared data family head (not a container/scalar
      ## head, not a definition), with constructors.
      if name.len == 0 or name notin globals or
          globals[name].tm.isNil or globals[name].tm.refIsDefn:
        return false
      if name in ["Nat", "Bool", "Option", "List", "Vec"]:
        return false
      for _, candidate in globals.pairs:
        if candidate.isDataConstructor and not candidate.ty.isNil:
          var ret = candidate.ty
          while not ret.isNil and ret.kind == tPi:
            ret = ret.scope.bdy
          if not ret.isNil and
              opaqueTypeHeadId(ret) == globals[name].tm.refId:
            return true
      false
    proc mentionsRef(t: Term, refId: int, depth: int): bool =
      if t.isNil: return false
      case t.kind
      of tV: false
      of tR: t.refId == refId
      of tApp: mentionsRef(t.fn, refId, depth) or
        mentionsRef(t.arg, refId, depth)
      of tPi, tSi, tLam:
        mentionsRef(t.dom, refId, depth) or
          mentionsRef(t.scope.bdy, refId, depth + 1)
      of tPair:
        mentionsRef(t.pFst, refId, depth) or
          mentionsRef(t.pSnd, refId, depth + 1)
      of tFst, tSnd, tAbsurd:
        mentionsRef(t.sub, refId, depth)
      of tLet:
        mentionsRef(t.letVal, refId, depth) or
          mentionsRef(t.letTy, refId, depth) or
          mentionsRef(t.letScope.bdy, refId, depth + 1)
      else: false
    proc wrapperParamCount(name: string): int =
      ## Univ parameter count of a datatype head, or -1.
      if name.len == 0 or name notin globals:
        return -1
      var ty = globals[name].ty
      while not ty.isNil and ty.kind == tPi and
          not ty.dom.isNil and ty.dom.kind == tType and
          ty.qty != q0 and not ty.impl:
        inc result
        ty = ty.scope.bdy
      if ty.isNil or ty.kind != tType:
        return -1
    proc isWrapperNameUncached(name: string,
        memberPos: int): bool =
      ## A nested-inductive wrapper candidate (#581): an
      ## unindexed datatype with Univ parameters whose
      ## constructor fields are the member parameter (at
      ## `memberPos`), a uniform recursive application, either
      ## under Option/List/Vec/Sigma container layers, a
      ## higher-order member field `Pi tele. A` with scalar
      ## telescope domains, or a payload mentioning neither
      ## the member parameter nor the wrapper (other
      ## parameters may occur; strict positivity by
      ## construction).
      # Cheap rejects first: this runs per container layer, and
      # the constructor scan below is over every global.
      if name.len == 0 or name notin globals or
          name in ["Nat", "Bool", "Option", "List", "Vec"]:
        return false
      let entry = globals[name]
      if entry.tm.isNil or entry.tm.refIsDefn:
        return false
      let paramCount = wrapperParamCount(name)
      if paramCount <= 0 or memberPos < 0 or
          memberPos >= paramCount:
        return false
      var ctorCount = 0
      for _, candidate in globals.pairs:
        if not candidate.isDataConstructor or candidate.ty.isNil:
          continue
        var ret = candidate.ty
        var tele: seq[tuple[dom: Term, impl: bool,
            erased: bool]] = @[]
        while not ret.isNil and ret.kind == tPi:
          tele.add((ret.dom, ret.impl, ret.qty == q0))
          ret = ret.scope.bdy
        if ret.isNil or opaqueTypeHeadId(ret) != entry.tm.refId:
          continue
        inc ctorCount
        # Telescope: the parameter binders, then fields. In
        # field i's domain, parameter j's de Bruijn index is
        # i + (paramCount - 1 - j) (binders before it: the
        # parameters and the earlier fields).
        if tele.len < paramCount:
          return false
        for j in 0 ..< paramCount:
          if tele[j].dom.kind != tType or tele[j].impl or
              tele[j].erased:
            return false
        let fieldCount = tele.len - paramCount
        let (retHead, retArgs) = familyHead(ret)
        if retHead != name or retArgs.len != paramCount:
          return false
        for j in 0 ..< paramCount:
          if retArgs[j].kind != tV or
              int(retArgs[j].idx) !=
                fieldCount + paramCount - 1 - j:
            return false
        for i in paramCount ..< tele.len:
          let fieldTy = tele[i].dom
          let fieldIndex = i - paramCount
          let memberIndex = fieldIndex + paramCount - 1 -
            memberPos
          let isMember = fieldTy.kind == tV and
            int(fieldTy.idx) == memberIndex
          let (fieldHead, fieldArgs) = familyHead(fieldTy)
          var isRecursive = fieldHead == name and
            fieldArgs.len == paramCount
          if isRecursive:
            for j in 0 ..< paramCount:
              if fieldArgs[j].kind != tV or
                  int(fieldArgs[j].idx) !=
                    fieldIndex + paramCount - 1 - j:
                isRecursive = false
          proc isContainerField(t: Term, depth: int,
              recursive: bool): bool =
            ## The member parameter (or a uniform recursive
            ## `Wrap A B`) under Option/List/Vec/Sigma layers,
            ## mirroring the elaborator's wrapper
            ## classification: Sigma other components Nat/Bool,
            ## Vec lengths mentioning neither the member
            ## parameter nor the wrapper.
            if t.isNil:
              return false
            if recursive:
              let (head, args) = familyHead(t)
              if head == name and args.len == paramCount:
                var uniform = true
                for j in 0 ..< paramCount:
                  if args[j].kind != tV or
                      int(args[j].idx) !=
                        memberIndex + depth + memberPos - j:
                    uniform = false
                if uniform:
                  return true
            elif t.kind == tV and
                int(t.idx) == memberIndex + depth:
              return true
            if t.kind == tSi:
              if t.qty == q0 or t.impl:
                return false
              let firstOther = isNat(t.dom) or isBool(t.dom)
              let secondOther = isNat(t.scope.bdy) or
                isBool(t.scope.bdy)
              if firstOther and
                  isContainerField(t.scope.bdy, depth + 1,
                    recursive):
                return true
              if secondOther and not mentionsBinder(
                    t.scope.bdy, 0) and
                  isContainerField(t.dom, depth, recursive):
                return true
              return false
            let (head, args) = familyHead(t)
            if head in ["Option", "List"] and args.len == 1:
              return isContainerField(args[0], depth, recursive)
            if head == "Vec" and args.len == 2:
              return not mentionsBinder(args[1],
                  memberIndex + depth) and
                not mentionsRef(args[1], entry.tm.refId, 0) and
                isContainerField(args[0], depth, recursive)
            false
          proc isMemberHoField(t: Term): bool =
            ## Higher-order member field (`k : Nat -> A`,
            ## #581): scalar (Nat/Bool/unit) telescope
            ## domains, codomain the member parameter at the
            ## shifted depth.
            var head = t
            var teleLen = 0
            while not head.isNil and head.kind == tPi:
              if head.qty == q0 or head.impl:
                return false
              let (domHead, domArgs) = familyHead(head.dom)
              if domArgs.len > 0 or
                  domHead notin ["Nat", "Bool", "unitTy"]:
                return false
              inc teleLen
              head = head.scope.bdy
            teleLen > 0 and not head.isNil and
              head.kind == tV and
              int(head.idx) == memberIndex + teleLen
          if tele[i].erased:
            # Erased payload only (#581): dropped from the
            # carrier; an erased member/recursive/container/
            # higher-order field cannot form its induction
            # hypothesis.
            if mentionsBinder(fieldTy, memberIndex) or
                mentionsRef(fieldTy, entry.tm.refId, 0):
              return false
            continue
          if not isMember and not isRecursive and
              not isMemberHoField(fieldTy) and
              not isContainerField(fieldTy, 0, false) and
              not isContainerField(fieldTy, 0, true) and
              (mentionsBinder(fieldTy, memberIndex) or
                mentionsRef(fieldTy, entry.tm.refId, 0)):
            return false
      ctorCount > 0
    proc isWrapperName(name: string, memberPos: int): bool =
      ## Memoized: the constructor scan is over every global
      ## and this runs per container layer (macro VM budget).
      let key = name & "#" & $memberPos
      if key in wrapperNameCache:
        return wrapperNameCache[key]
      result = isWrapperNameUncached(name, memberPos)
      wrapperNameCache[key] = result
    proc mentionsAnyBinder(t: Term, depth: int = 0): bool =
      if t.isNil: return false
      case t.kind
      of tV: int(t.idx) >= depth
      of tApp: mentionsAnyBinder(t.fn, depth) or
        mentionsAnyBinder(t.arg, depth)
      of tPi, tSi, tLam:
        mentionsAnyBinder(t.dom, depth) or
          mentionsAnyBinder(t.scope.bdy, depth + 1)
      of tPair:
        mentionsAnyBinder(t.pFst, depth) or
          mentionsAnyBinder(t.pSnd, depth + 1)
      of tFst, tSnd, tAbsurd:
        mentionsAnyBinder(t.sub, depth)
      of tLet:
        mentionsAnyBinder(t.letVal, depth) or
          mentionsAnyBinder(t.letTy, depth) or
          mentionsAnyBinder(t.letScope.bdy, depth + 1)
      else: false
    proc isStructuralWrapperArg(t: Term): bool =
      ## A payload parameter instantiation the boundary can
      ## validate structurally (#581): Nat/Bool/unit leaves
      ## through Option/List/Vec/Sigma layers, mentioning no
      ## binder (a dependent length obligation is not
      ## recorded).
      if t.isNil or mentionsAnyBinder(t):
        return false
      if t.kind == tSi:
        return t.qty != q0 and not t.impl and
          isStructuralWrapperArg(t.dom) and
          isStructuralWrapperArg(t.scope.bdy)
      let (head, args) = familyHead(t)
      case head
      of "Nat", "Bool", "unitTy":
        args.len == 0
      of "Option", "List":
        args.len == 1 and isStructuralWrapperArg(args[0])
      of "Vec":
        args.len == 2 and isStructuralWrapperArg(args[0])
      else:
        false
    proc wrapperMemberPos(name: string, args: seq[Term],
        continues: proc(t: Term): bool): int =
      ## The member parameter position of a wrapper
      ## application (#581), or -1: exactly one argument
      ## continues the chain, the others are structural
      ## payload instantiations, and the wrapper classifies
      ## at that position.
      result = -1
      if args.len == 0 or wrapperParamCount(name) != args.len:
        return -1
      var continuesArgs: seq[bool] = @[]
      for arg in args:
        continuesArgs.add(continues(arg))
      for pos in 0 ..< args.len:
        if not continuesArgs[pos]:
          continue
        var othersOk = true
        for other in 0 ..< args.len:
          if other != pos and
              (continuesArgs[other] or
                not isStructuralWrapperArg(args[other])):
            othersOk = false
        if othersOk and isWrapperName(name, pos):
          if result >= 0:
            return -1
          result = pos
    proc continuesChain(t: Term): bool =
      ## Whether `t` is a container/wrapper occurrence ending
      ## in a family application.
      if t.isNil: return false
      if t.kind == tPi:
        var head = t
        while not head.isNil and head.kind == tPi:
          head = head.scope.bdy
        let (headName, _) = familyHead(head)
        return isFamilyName(headName)
      if t.kind == tSi:
        return continuesChain(t.dom) xor
          continuesChain(t.scope.bdy)
      let (headName, headArgs) = familyHead(t)
      if headName in ["Option", "List"] and headArgs.len == 1:
        return continuesChain(headArgs[0])
      if headName == "Vec" and headArgs.len == 2:
        return continuesChain(headArgs[0])
      if headArgs.len >= 1 and
          wrapperMemberPos(headName, headArgs,
            continuesChain) >= 0:
        return true
      isFamilyName(headName)
    # Strip container/wrapper layers outermost-first until the
    # element is a family application. A Sigma layer's member
    # side is the side that continues the chain (or is the
    # family); the other side must not continue it.
    var chain: seq[int] = @[]
    var chainVecLens: seq[Term] = @[]
    var chainSigmaOthers: seq[Term] = @[]
    var chainWrapperNames: seq[string] = @[]
    var chainWrapperMembers: seq[int] = @[]
    var chainWrapperArgs: seq[seq[Term]] = @[]
    var hoTeleIsBool: seq[bool] = @[]
    var hoTeleDomains: seq[TeleDomainDesc] = @[]
    var elem = dom
    while true:
      if elem.kind == tPi and chain.len > 0:
        # Higher-order leaf (#581 container-of-HO): strip the
        # Pi telescope, classifying domains like recordHoPayload;
        # the body must be a family application. Telescope
        # binder i encodes at argument position `position + i`
        # for Vec-length descriptor evaluation.
        var head = elem
        while not head.isNil and head.kind == tPi:
          if head.qty == q0 or head.impl:
            raise newException(ValueError,
              "runtimeIndexedFamily container higher-order leaf " &
              "telescope must not be erased or implemented")
          let desc = classifyTeleDomain(head.dom,
            position + hoTeleDomains.len, "")
          hoTeleDomains.add(desc)
          hoTeleIsBool.add(desc.tree == "bool")
          head = head.scope.bdy
        elem = head
        let (leafName, _) = familyHead(elem)
        if isFamilyName(leafName):
          break
        return
      let (headName, headArgs) = familyHead(elem)
      let wrapperPos = if headArgs.len >= 1:
          wrapperMemberPos(headName, headArgs, continuesChain)
        else: -1
      if wrapperPos >= 0:
        # Nested-inductive wrapper layer (#581).
        chain.add(containerPayloadWrapper)
        chainVecLens.add(nil)
        chainSigmaOthers.add(nil)
        chainWrapperNames.add(headName)
        chainWrapperMembers.add(wrapperPos)
        chainWrapperArgs.add(headArgs)
        elem = headArgs[wrapperPos]
        continue
      if isFamilyName(headName):
        break
      if elem.kind == tSi:
        let firstContinues = continuesChain(elem.dom)
        let secondContinues = continuesChain(elem.scope.bdy)
        if secondContinues and not firstContinues:
          chain.add(containerPayloadSigmaSecond)
          chainWrapperNames.add("")
          chainWrapperMembers.add(-1)
          chainWrapperArgs.add(@[])
          chainVecLens.add(nil)
          chainSigmaOthers.add(elem.dom)
          elem = elem.scope.bdy
        elif firstContinues and not secondContinues:
          if mentionsBinder(elem.scope.bdy, 0):
            return
          chain.add(containerPayloadSigmaFirst)
          chainWrapperNames.add("")
          chainWrapperMembers.add(-1)
          chainWrapperArgs.add(@[])
          chainVecLens.add(nil)
          chainSigmaOthers.add(elem.scope.bdy)
          elem = elem.dom
        else:
          return
      elif headName == "Option" and headArgs.len == 1:
        chain.add(containerPayloadOption)
        chainWrapperNames.add("")
        chainWrapperMembers.add(-1)
        chainWrapperArgs.add(@[])
        chainVecLens.add(nil)
        chainSigmaOthers.add(nil)
        elem = headArgs[0]
      elif headName == "List" and headArgs.len == 1:
        chain.add(containerPayloadList)
        chainWrapperNames.add("")
        chainWrapperMembers.add(-1)
        chainWrapperArgs.add(@[])
        chainVecLens.add(nil)
        chainSigmaOthers.add(nil)
        elem = headArgs[0]
      elif headName == "Vec" and headArgs.len == 2:
        chain.add(containerPayloadVec)
        chainWrapperNames.add("")
        chainWrapperMembers.add(-1)
        chainWrapperArgs.add(@[])
        chainVecLens.add(headArgs[1])
        chainSigmaOthers.add(nil)
        elem = headArgs[0]
      else:
        return
    if chain.len == 0:
      return
    let (payloadName, payloadArgs) = familyHead(elem)
    if not isFamilyName(payloadName):
      return
    var payloadTy = globals[payloadName].ty
    var payloadParameterCount = 0
    while not payloadTy.isNil and payloadTy.kind == tPi and
        not payloadTy.dom.isNil and payloadTy.dom.kind == tType:
      inc payloadParameterCount
      payloadTy = payloadTy.scope.bdy
    let payloadUnindexed = not payloadTy.isNil and
      payloadTy.kind == tType
    let payloadIndexedNat = not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == natId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    let payloadIndexedBool = boolId >= 0 and not payloadTy.isNil and
      payloadTy.kind == tPi and not payloadTy.dom.isNil and
      payloadTy.dom.kind == tR and payloadTy.dom.refId == boolId and
      not payloadTy.scope.bdy.isNil and
      payloadTy.scope.bdy.kind == tType
    if not payloadUnindexed and not payloadIndexedNat and
        not payloadIndexedBool:
      raise newException(ValueError,
        "runtimeIndexedFamily nested container payload target `" &
        payloadName & "` must be unindexed or Nat/Bool-indexed")
    if payloadArgs.len != payloadParameterCount +
        (if payloadUnindexed: 0 else: 1):
      raise newException(ValueError,
        "runtimeIndexedFamily nested container payload target " &
        "application has the wrong arity")
    var chainSigmaOtherKinds: seq[int] = @[]
    for layer, kind in chain:
      var otherKind = -1
      if kind in {containerPayloadSigmaSecond,
          containerPayloadSigmaFirst}:
        if isNat(chainSigmaOthers[layer]): otherKind = 0
        elif isBool(chainSigmaOthers[layer]): otherKind = 1
        elif layer > 0:
          raise newException(ValueError,
            "runtimeIndexedFamily nested container Sigma other " &
            "component below the outermost layer must be Nat " &
            "or Bool")
      chainSigmaOtherKinds.add(otherKind)
    proc sigmaPlaceholders(uptoLayer: int): seq[DescriptorPlaceholder] =
      ## Sigma-second binders scoping over a term at `uptoLayer`
      ## (the leaf when uptoLayer == chain.len), innermost
      ## first, as descriptor placeholders.
      for layer in countdown(min(uptoLayer, chain.len) - 1, 0):
        if chain[layer] == containerPayloadSigmaSecond:
          result.add((name: containerSigmaPlaceholder(layer),
            isBool: chainSigmaOtherKinds[layer] == 1,
            isPayload: false, forbiddenReason: ""))
    let deep = chain.len > 1
    ctor.containerPayloadArguments.add(position)
    ctor.containerPayloadKinds.add(chain[0])
    ctor.containerPayloadFamilies.add(payloadName)
    ctor.containerPayloadParameterArgs.add(
      payloadArgs[0 ..< payloadParameterCount])
    ctor.containerPayloadSigmaOtherKinds.add(chainSigmaOtherKinds[0])
    ctor.containerPayloadHoTeleIsBool.add(hoTeleIsBool)
    ctor.containerPayloadHoTeleDomains.add(hoTeleDomains)
    ctor.containerPayloadChains.add(chain)
    # Sparse: an all-empty name list records as empty, so
    # mapping copies stay cheap in the macro VM when no
    # wrapper layer is present.
    var hasWrapperName = false
    for wrapperName in chainWrapperNames:
      if wrapperName.len > 0: hasWrapperName = true
    ctor.containerPayloadWrapperNames.add(
      if hasWrapperName: chainWrapperNames else: @[])
    ctor.containerPayloadWrapperMembers.add(
      if hasWrapperName: chainWrapperMembers else: @[])
    ctor.containerPayloadWrapperArgs.add(
      if hasWrapperName: chainWrapperArgs else: @[])
    # A wrapper-headed field also matches the external-family
    # recording; the container recording owns it.
    let externalIx = ctor.externalIndexedFamilyArguments.find(
      position)
    if externalIx >= 0:
      ctor.externalIndexedFamilyArguments.delete(externalIx)
      ctor.externalIndexedFamilyNames.delete(externalIx)
      ctor.externalIndexedFamilyIndices.delete(externalIx)
      ctor.externalIndexedFamilyIndexExprs.delete(externalIx)
      ctor.externalIndexedFamilyIndexIsBool.delete(externalIx)
      ctor.externalIndexedFamilyParameterArgs.delete(externalIx)
    ctor.containerPayloadChainSigmaOtherKinds.add(
      chainSigmaOtherKinds)
    var vecLengthExprs: seq[RuntimeNatIndexExpr] = @[]
    for layer, kind in chain:
      vecLengthExprs.add(
        if kind == containerPayloadVec:
          if deep:
            indexExpr(chainVecLens[layer], position,
              sigmaPlaceholders(layer))
          else:
            indexExpr(chainVecLens[layer], position)
        else:
          RuntimeNatIndexExpr(kind: rnieLiteral, literal: 0))
    ctor.containerPayloadChainVecLengths.add(vecLengthExprs)
    ctor.containerPayloadVecLengths.add(vecLengthExprs[0])
    if payloadUnindexed:
      ctor.containerPayloadIndices.add(RuntimeNatIndexExpr(
        kind: rnieLiteral, literal: 0))
      ctor.containerPayloadIndexIsBool.add(false)
    else:
      let indexDescriptor =
        if deep:
          var placeholders: seq[DescriptorPlaceholder] = @[]
          for i in countdown(hoTeleIsBool.high, 0):
            placeholders.add((name: containerHoTelePlaceholder(i),
              isBool: hoTeleIsBool[i],
              isPayload: false, forbiddenReason: if i < hoTeleDomains.len and
                  not teleDomainIsScalar(hoTeleDomains[i]):
                  "runtimeIndexedFamily container higher-order " &
                  "leaf index mentions a compound telescope " &
                  "argument as a scalar"
                else: ""))
          placeholders.add(sigmaPlaceholders(chain.len))
          if payloadIndexedBool:
            boolIndexExpr(payloadArgs[^1], position, placeholders)
          else:
            indexExpr(payloadArgs[^1], position, placeholders)
        else:
          let bindersInScope = position +
            (if chain[0] == containerPayloadSigmaSecond: 1 else: 0) +
            hoTeleIsBool.len
          if payloadIndexedBool:
            boolIndexExpr(payloadArgs[^1], bindersInScope)
          else:
            indexExpr(payloadArgs[^1], bindersInScope)
      if not deep:
        checkTeleScalarLeaves(indexDescriptor,
          position + (if chain[0] ==
              containerPayloadSigmaSecond: 1 else: 0),
          hoTeleDomains)
      ctor.containerPayloadIndices.add(indexDescriptor)
      ctor.containerPayloadIndexIsBool.add(payloadIndexedBool)
  proc isZero(term: Term): bool =
    "zero" in globals and not globals["zero"].tm.isNil and
      term.kind == tR and term.refId == globals["zero"].tm.refId
  proc spineOf(term: Term): tuple[head: Term, args: seq[Term]] =
    var head = term
    var args: seq[Term] = @[]
    while not head.isNil and head.kind == tApp:
      args.add(head.arg)
      head = head.fn
    args.reverse()
    (head, args)
  proc headIs(head: Term, name: string): bool =
    name in globals and not globals[name].tm.isNil and
      not head.isNil and head.kind == tR and
      head.refId == globals[name].tm.refId
  proc boxed(expr: RuntimeNatIndexExpr): ref RuntimeNatIndexExpr =
    result = new RuntimeNatIndexExpr
    result[] = expr
  var descriptorElimCounter = 0
  proc resolveDefinedCall(head: Term, args: seq[Term],
      allowPayloadResult = false):
      tuple[name: string, refId: int, valueArgs: seq[Term],
        argIsBool: seq[bool], argIsPayload: seq[bool],
        resultIsBool: bool, resultIsPayload: bool] =
    ## Resolve a defined-function index spine against the callee
    ## telescope (#581): Univ spine arguments are instantiations
    ## and erased spine arguments drop out, leaving the value
    ## arguments the compiled representation proc takes. A binder
    ## typed by a Univ parameter takes its Nat/Bool kind from the
    ## instantiation; any other instantiation (a family parameter)
    ## fails closed by name. A payload-typed binder (#581) keeps
    ## its argument as a payload leaf, classified by the caller
    ## against the constructor telescope. Empty name when the head
    ## is not a defined function or the spine does not match the
    ## telescope.
    result = (name: "", refId: -1, valueArgs: @[], argIsBool: @[],
      argIsPayload: @[], resultIsBool: false, resultIsPayload: false)
    let callee = definedIndexFunction(globals, head,
      allowPayload = true, allowPayloadResult = allowPayloadResult)
    if callee.name.len == 0 or args.len != callee.spineKinds.len:
      return
    let payloadKind = 0 - 3
    proc instantiationKind(code: int): int =
      if code == 0 or code == 1: return code
      if code == payloadKind: return payloadKind
      let instantiation = args[code - 2]
      if isNat(instantiation): return 0
      if isBool(instantiation): return 1
      if allowPayloadResult: return payloadKind
      raise newException(ValueError,
        "runtimeIndexedFamily defined-function index `" &
        callee.name & "` is instantiated at a non-Nat/Bool type; " &
        "generic index functions admit only Nat/Bool " &
        "instantiations for their value binders and result")
    var valueArgs: seq[Term] = @[]
    var argIsBool: seq[bool] = @[]
    var argIsPayload: seq[bool] = @[]
    for i, code in callee.spineKinds:
      if code == -2 or code == -1: continue
      valueArgs.add(args[i])
      let kind = instantiationKind(code)
      argIsPayload.add(kind == -3)
      argIsBool.add(kind == 1)
    let resultKind = instantiationKind(callee.resultKindCode)
    result = (name: callee.name, refId: callee.refId,
      valueArgs: valueArgs, argIsBool: argIsBool,
      argIsPayload: argIsPayload,
      resultIsBool: resultKind == 1,
      resultIsPayload: resultKind == -3)
  proc payloadIndexArg(term: Term, bindersInScope: int,
      calleeName: string,
      placeholders: seq[DescriptorPlaceholder] = @[]):
      RuntimeNatIndexExpr =
    ## A payload-typed defined-function index argument (#581):
    ## a direct constructor payload field (descriptor evaluation
    ## reads that stored field), a compound defined-function
    ## application built from payload fields
    ## (`append Nat xs xs`), recorded as a nested payload-result
    ## call and evaluated through the callee's compiled
    ## representation proc over the stored carriers at every
    ## site, a built-in container constructor application
    ## (`cons Nat 1 xs`, #581 Gate 3) recorded as
    ## `rnieConstructor` and built over the stored carriers, or
    ## a payload eliminator-step binder (the seq tail value or a
    ## non-Nat/Bool element) whose carrier the fold lowering
    ## materializes. Anything else -- a lambda, a scalar step
    ## binder, a user-datatype constructor -- fails closed by
    ## name.
    if not term.isNil and term.kind == tV and
        int(term.idx) < placeholders.len:
      let placeholder = placeholders[int(term.idx)]
      if placeholder.forbiddenReason.len > 0:
        raise newException(ValueError, placeholder.forbiddenReason)
      if placeholder.isPayload:
        return RuntimeNatIndexExpr(kind: rniePlaceholder,
          placeholderName: placeholder.name,
          placeholderIsBool: false)
      raise newException(ValueError,
        "runtimeIndexedFamily defined-function index `" & calleeName &
        "` payload-typed argument is a scalar eliminator step " &
        "binder, not a payload carrier")
    if not term.isNil and term.kind == tV and
        int(term.idx) >= placeholders.len:
      let position = bindersInScope - 1 -
        (int(term.idx) - placeholders.len)
      if position < 0 or position >= bindersInScope:
        raise newException(ValueError,
          "runtimeIndexedFamily defined-function index `" & calleeName &
          "` payload-typed argument references a non-constructor field")
      return RuntimeNatIndexExpr(kind: rniePayloadArgument,
        argumentPosition: position)
    if not term.isNil and term.kind == tApp:
      let (head, args) = spineOf(term)
      let callee = resolveDefinedCall(head, args,
        allowPayloadResult = true)
      if callee.name.len > 0 and callee.resultIsPayload:
        var callArgs: seq[ref RuntimeNatIndexExpr] = @[]
        for i, arg in callee.valueArgs:
          callArgs.add(boxed(
            if callee.argIsPayload[i]:
              payloadIndexArg(arg, bindersInScope, callee.name,
                placeholders)
            elif callee.argIsBool[i]:
              boolIndexExpr(arg, bindersInScope, placeholders)
            else: indexExpr(arg, bindersInScope, placeholders)))
        return RuntimeNatIndexExpr(kind: rnieCall,
          calleeName: callee.name, calleeRefId: callee.refId,
          callArgs: callArgs, callArgIsBool: callee.argIsBool,
          callArgIsPayload: callee.argIsPayload,
          callResultIsBool: false, callResultIsPayload: true)
      # Built-in container constructor application (#581 Gate 3).
      if not head.isNil and head.kind == tR:
        var ctorName = ""
        var ctorEntry: GEntry
        var ctorFound = false
        for candidateName, candidateEntry in globals.pairs:
          if not candidateEntry.tm.isNil and
              candidateEntry.tm.kind == tR and
              candidateEntry.tm.refId == head.refId:
            ctorName = candidateName
            ctorEntry = candidateEntry
            ctorFound = true
            break
        if ctorFound and ctorEntry.isDataConstructor and
            ctorName in ["cons", "nil", "some", "none"] and
            args.len >= 1:
          var ret = ctorEntry.ty
          while not ret.isNil and ret.kind == tPi:
            ret = ret.scope.bdy
          var familyHead = ret
          while not familyHead.isNil and familyHead.kind == tApp:
            familyHead = familyHead.fn
          var familyName = ""
          if not familyHead.isNil and familyHead.kind == tR:
            for candidateName, candidateEntry in globals.pairs:
              if not candidateEntry.tm.isNil and
                  candidateEntry.tm.kind == tR and
                  candidateEntry.tm.refId == familyHead.refId:
                familyName = candidateName
                break
          let elemTy = args[0]
          let elemIsBool = isBool(elemTy)
          let elemIsPayload = not isNat(elemTy) and not elemIsBool
          proc elemExpr(value: Term): RuntimeNatIndexExpr =
            if elemIsPayload:
              payloadIndexArg(value, bindersInScope, calleeName,
                placeholders)
            elif elemIsBool:
              boolIndexExpr(value, bindersInScope, placeholders)
            else:
              indexExpr(value, bindersInScope, placeholders)
          proc ctorExpr(valueArgs: seq[RuntimeNatIndexExpr],
              argIsBool, argIsPayload: seq[bool],
              lengthExpr: ref RuntimeNatIndexExpr = nil):
              RuntimeNatIndexExpr =
            var boxedArgs: seq[ref RuntimeNatIndexExpr] = @[]
            for valueArg in valueArgs:
              boxedArgs.add(boxed(valueArg))
            RuntimeNatIndexExpr(kind: rnieConstructor,
              ctorFamilyName: familyName, ctorName: ctorName,
              ctorArgs: boxedArgs, ctorArgIsBool: argIsBool,
              ctorArgIsPayload: argIsPayload,
              ctorElemIsBool: elemIsBool,
              ctorElemIsPayload: elemIsPayload,
              ctorLength: lengthExpr)
          case familyName
          of "List":
            if ctorName == "cons" and args.len == 3:
              return ctorExpr(
                @[elemExpr(args[1]),
                  payloadIndexArg(args[2], bindersInScope,
                    calleeName, placeholders)],
                @[elemIsBool, false], @[elemIsPayload, true])
            if ctorName == "nil" and args.len == 1:
              return ctorExpr(@[], @[], @[])
          of "Vec":
            if ctorName == "cons" and args.len == 4:
              return ctorExpr(
                @[elemExpr(args[2]),
                  payloadIndexArg(args[3], bindersInScope,
                    calleeName, placeholders)],
                @[elemIsBool, false], @[elemIsPayload, true],
                boxed(indexExpr(args[1], bindersInScope,
                  placeholders)))
            if ctorName == "nil" and args.len == 1:
              return ctorExpr(@[], @[], @[])
          of "Option":
            if ctorName == "some" and args.len == 2:
              return ctorExpr(@[elemExpr(args[1])],
                @[elemIsBool], @[elemIsPayload])
            if ctorName == "none" and args.len == 1 and
                not elemIsPayload:
              return ctorExpr(@[], @[], @[])
          else:
            discard
    raise newException(ValueError,
      "runtimeIndexedFamily defined-function index `" & calleeName &
      "` payload-typed argument must be a direct constructor " &
      "payload field, a defined-function application over " &
      "constructor payload fields, or a built-in container " &
      "constructor application over them")
  proc placeholderLeaf(term: Term,
      placeholders: seq[DescriptorPlaceholder]):
      RuntimeNatIndexExpr =
    ## An eliminator-step binder leaf (#581). A payload binder
    ## (tail value, non-Nat/Bool element) mentioned as a scalar
    ## fails closed by name; payload positions classify through
    ## `payloadIndexArg`.
    let placeholder = placeholders[int(term.idx)]
    if placeholder.forbiddenReason.len > 0:
      raise newException(ValueError, placeholder.forbiddenReason)
    if placeholder.isPayload:
      raise newException(ValueError,
        "runtimeIndexedFamily eliminator index step mentions a " &
        "payload binder (tail value or non-Nat/Bool element) as " &
        "a scalar; mention it through a payload-typed defined " &
        "function instead")
    RuntimeNatIndexExpr(kind: rniePlaceholder,
      placeholderName: placeholder.name,
      placeholderIsBool: placeholder.isBool)
  proc elimIndexExpr(head: Term, args: seq[Term],
      bindersInScope: int,
      placeholders: seq[DescriptorPlaceholder],
      resultIsBool: bool): RuntimeNatIndexExpr =
    ## Descriptor eliminator index (#581 Gate 3): a fold computing
    ## the constructor index from a constructor argument. The
    ## motive is never evaluated (dependent/defined motives admit
    ## as constant ones); zero/step branches classify in the
    ## result kind's descriptor language with the step binders as
    ## uniquely named placeholders, and evaluation lowers through
    ## the shared index plan at every site. Container scrutinees
    ## must be direct constructor payload fields (the stored
    ## carrier is what every site holds); `eqElim` records only
    ## its base branch. Returns a literal -1 sentinel kind via
    ## `rnieLiteral` with literal -1 when the head is not an
    ## admitted eliminator shape; callers check `elimHead` on
    ## `rnieElim` only, so the sentinel is distinguished by kind.
    proc classifyResult(term: Term,
        env: seq[DescriptorPlaceholder]): RuntimeNatIndexExpr =
      if resultIsBool: boolIndexExpr(term, bindersInScope, env)
      else: indexExpr(term, bindersInScope, env)
    proc stepBodyOf(step: Term, binderCount: int,
        headName: string): Term =
      result = step
      for _ in 0 ..< binderCount:
        if result.isNil or result.kind != tLam:
          raise newException(ValueError,
            "runtimeIndexedFamily " & headName &
            " index step must be a lambda over its telescope")
        result = result.scope.bdy
    proc scrutPayload(term: Term,
        headName: string): RuntimeNatIndexExpr =
      ## Container scrutinee (#581 Gate 3): a direct constructor
      ## payload field, or a compound payload built from fields
      ## -- a defined-function application (`append Nat xs ys`),
      ## a built-in container constructor (`cons Nat 1 xs`), or
      ## an outer fold's payload binder (its tail/element) --
      ## classified exactly as a payload-typed defined-function
      ## argument, since every evaluation site holds the stored
      ## carriers the compound builds from.
      try:
        payloadIndexArg(term, bindersInScope,
          headName & " index scrutinee", placeholders)
      except ValueError as e:
        raise newException(ValueError,
          "runtimeIndexedFamily " & headName &
          " index scrutinee must be a direct constructor " &
          "payload field or a compound payload over constructor " &
          "payload fields (" & e.msg & ")")
    proc elemPlaceholder(elemTy: Term, name, headName: string):
        DescriptorPlaceholder =
      if isNat(elemTy):
        (name: name, isBool: false, isPayload: false, forbiddenReason: "")
      elif isBool(elemTy):
        (name: name, isBool: true, isPayload: false, forbiddenReason: "")
      else:
        # Non-Nat/Bool element (#581 Gate 3): the fold lowering
        # materializes the element carrier from the scrutinee
        # seq/Option, so the step may mention it in payload
        # position (`length Nat x`); scalar mention rejects by
        # name in `placeholderLeaf`.
        (name: name, isBool: false, isPayload: true,
          forbiddenReason: "")
    let elimId = descriptorElimCounter
    inc descriptorElimCounter
    proc placeholderName(role: string): string =
      "eponymDescriptorElim" & $elimId & role
    if headIs(head, "natElim") and args.len == 4:
      let kName = placeholderName("K")
      let ihName = placeholderName("Ih")
      let stepEnv = @[(name: ihName, isBool: resultIsBool,
          isPayload: false, forbiddenReason: ""),
        (name: kName, isBool: false, isPayload: false, forbiddenReason: "")] &
        placeholders
      return RuntimeNatIndexExpr(kind: rnieElim, elimHead: "natElim",
        elimZero: boxed(classifyResult(args[1], placeholders)),
        elimStep: boxed(classifyResult(
          stepBodyOf(args[2], 2, "natElim"), stepEnv)),
        elimScrut: boxed(indexExpr(args[3], bindersInScope,
          placeholders)),
        elimPlaceholderNames: @[kName, ihName])
    if headIs(head, "optionElim") and args.len == 5:
      let xName = placeholderName("X")
      let stepEnv = @[elemPlaceholder(args[0], xName,
        "optionElim")] & placeholders
      return RuntimeNatIndexExpr(kind: rnieElim,
        elimHead: "optionElim",
        elimZero: boxed(classifyResult(args[2], placeholders)),
        elimStep: boxed(classifyResult(
          stepBodyOf(args[3], 1, "optionElim"), stepEnv)),
        elimScrut: boxed(scrutPayload(args[4], "optionElim")),
        elimElemIsBool: isBool(args[0]),
        elimPlaceholderNames: @[xName])
    if headIs(head, "listElim") and args.len == 5:
      let xName = placeholderName("X")
      let ihName = placeholderName("Ih")
      let tailName = placeholderName("Tail")
      let stepEnv = @[(name: ihName, isBool: resultIsBool,
            isPayload: false, forbiddenReason: ""),
          (name: tailName, isBool: false, isPayload: true,
            forbiddenReason: ""),
          elemPlaceholder(args[0], xName, "listElim")] & placeholders
      return RuntimeNatIndexExpr(kind: rnieElim,
        elimHead: "listElim",
        elimZero: boxed(classifyResult(args[2], placeholders)),
        elimStep: boxed(classifyResult(
          stepBodyOf(args[3], 3, "listElim"), stepEnv)),
        elimScrut: boxed(scrutPayload(args[4], "listElim")),
        elimElemIsBool: isBool(args[0]),
        elimPlaceholderNames: @[xName, ihName, tailName])
    if headIs(head, "vecElim") and args.len == 6:
      let xName = placeholderName("X")
      let ihName = placeholderName("Ih")
      let iName = placeholderName("I")
      let tailName = placeholderName("Tail")
      let stepEnv = @[(name: ihName, isBool: resultIsBool,
            isPayload: false, forbiddenReason: ""),
          (name: tailName, isBool: false, isPayload: true,
            forbiddenReason: ""),
          elemPlaceholder(args[0], xName, "vecElim"),
          (name: iName, isBool: false, isPayload: false, forbiddenReason: "")] &
        placeholders
      return RuntimeNatIndexExpr(kind: rnieElim,
        elimHead: "vecElim",
        elimZero: boxed(classifyResult(args[2], placeholders)),
        elimStep: boxed(classifyResult(
          stepBodyOf(args[3], 4, "vecElim"), stepEnv)),
        elimScrut: boxed(scrutPayload(args[5], "vecElim")),
        elimLength: boxed(indexExpr(args[4], bindersInScope,
          placeholders)),
        elimElemIsBool: isBool(args[0]),
        elimPlaceholderNames: @[xName, ihName, iName, tailName])
    if headIs(head, "eqElim") and args.len == 6:
      return RuntimeNatIndexExpr(kind: rnieElim, elimHead: "eqElim",
        elimZero: boxed(classifyResult(args[3], placeholders)))
    RuntimeNatIndexExpr(kind: rnieLiteral, literal: -1)
  proc boolIndexExpr(term: Term, bindersInScope: int,
      placeholders: seq[DescriptorPlaceholder] = @[]):
      RuntimeNatIndexExpr =
    ## Bool descriptor subexpression (#867): literal constructors, a
    ## direct Bool constructor argument, `not`, `boolElim` /
    ## `ifThenElse` conditionals over those, and Bool-result defined
    ## functions (arguments classified by their own Nat/Bool kind),
    ## all stored/evaluated as the canonical 0/1 carrier. Anything
    ## else fails closed by name.
    if term.isNil:
      raise newException(ValueError,
        "runtimeIndexedFamily has a missing Bool index")
    if term.kind == tV:
      if int(term.idx) < placeholders.len:
        return placeholderLeaf(term, placeholders)
      let position = bindersInScope - 1 -
        (int(term.idx) - placeholders.len)
      if position < 0 or position >= bindersInScope:
        raise newException(ValueError,
          "runtimeIndexedFamily Bool index references a non-constructor argument")
      return RuntimeNatIndexExpr(kind: rnieArgument,
        argumentPosition: position)
    if term.kind == tR:
      for (ctorName, literal) in [("false", 0), ("true", 1)]:
        if headIs(term, ctorName):
          return RuntimeNatIndexExpr(kind: rnieLiteral, literal: literal)
    let (head, args) = spineOf(term)
    if headIs(head, "not") and args.len == 1:
      return RuntimeNatIndexExpr(kind: rnieNot,
        operand: boxed(boolIndexExpr(args[0], bindersInScope, placeholders)))
    if headIs(head, "boolElim") and args.len == 4:
      return RuntimeNatIndexExpr(kind: rnieIf,
        condition: boxed(boolIndexExpr(args[3], bindersInScope, placeholders)),
        thenIndex: boxed(boolIndexExpr(args[1], bindersInScope, placeholders)),
        elseIndex: boxed(boolIndexExpr(args[2], bindersInScope, placeholders)))
    if headIs(head, "ifThenElse") and args.len in {3, 4}:
      # The implicit type argument may or may not survive in the
      # checked spine; the last three arguments are condition/then/else.
      return RuntimeNatIndexExpr(kind: rnieIf,
        condition: boxed(boolIndexExpr(args[^3], bindersInScope, placeholders)),
        thenIndex: boxed(boolIndexExpr(args[^2], bindersInScope, placeholders)),
        elseIndex: boxed(boolIndexExpr(args[^1], bindersInScope, placeholders)))
    let elim = elimIndexExpr(head, args, bindersInScope,
      placeholders, true)
    if elim.kind == rnieElim:
      return elim
    let callee = resolveDefinedCall(head, args)
    if callee.name.len > 0 and callee.resultIsBool:
      var callArgs: seq[ref RuntimeNatIndexExpr] = @[]
      for i, arg in callee.valueArgs:
        callArgs.add(boxed(
          if callee.argIsPayload[i]:
            payloadIndexArg(arg, bindersInScope, callee.name, placeholders)
          elif callee.argIsBool[i]: boolIndexExpr(arg, bindersInScope, placeholders)
          else: indexExpr(arg, bindersInScope, placeholders)))
      return RuntimeNatIndexExpr(kind: rnieCall,
        calleeName: callee.name, calleeRefId: callee.refId,
        callArgs: callArgs, callArgIsBool: callee.argIsBool,
        callArgIsPayload: callee.argIsPayload,
        callResultIsBool: true)
    raise newException(ValueError,
      "runtimeIndexedFamily Bool index supports only true, false, " &
      "a direct Bool argument, not, a boolElim conditional, or a " &
      "Bool-result defined function, or an eliminator fold " &
      "(natElim/optionElim/listElim/vecElim/eqElim) over a " &
      "constructor argument")
  proc indexExpr(term: Term, bindersInScope: int,
      placeholders: seq[DescriptorPlaceholder] = @[]):
      RuntimeNatIndexExpr =
    ## Nat descriptor index (#867): literals, direct Nat arguments,
    ## suc/add/mul/natMin arithmetic, and `boolElim`/`ifThenElse`
    ## conditionals over a Bool constructor argument -- the same
    ## computed forms Vec length indices admit, evaluated with
    ## checked host arithmetic wherever the descriptor is consulted.
    if term.isNil:
      raise newException(ValueError, "runtimeIndexedFamily has a missing Nat index")
    if term.kind == tV:
      if int(term.idx) < placeholders.len:
        return placeholderLeaf(term, placeholders)
      let position = bindersInScope - 1 -
        (int(term.idx) - placeholders.len)
      if position < 0 or position >= bindersInScope:
        raise newException(ValueError,
          "runtimeIndexedFamily Nat index references a non-constructor argument")
      return RuntimeNatIndexExpr(kind: rnieArgument,
        argumentPosition: position)
    if isZero(term):
      return RuntimeNatIndexExpr(kind: rnieLiteral, literal: 0)
    if term.kind == tNatLit:
      return RuntimeNatIndexExpr(kind: rnieLiteral,
        literal: int(term.natLitVal))
    let (head, args) = spineOf(term)
    if headIs(head, "suc") and args.len == 1:
      return RuntimeNatIndexExpr(kind: rnieSuc,
        operand: boxed(indexExpr(args[0], bindersInScope, placeholders)))
    if (headIs(head, "add") or headIs(head, "mul") or
        headIs(head, "natMin")) and args.len == 2:
      let leftRef = boxed(indexExpr(args[0], bindersInScope, placeholders))
      let rightRef = boxed(indexExpr(args[1], bindersInScope, placeholders))
      if headIs(head, "add"):
        return RuntimeNatIndexExpr(kind: rnieAdd,
          left: leftRef, right: rightRef)
      if headIs(head, "mul"):
        return RuntimeNatIndexExpr(kind: rnieMul,
          left: leftRef, right: rightRef)
      return RuntimeNatIndexExpr(kind: rnieMin,
        left: leftRef, right: rightRef)
    if headIs(head, "boolElim") and args.len == 4:
      return RuntimeNatIndexExpr(kind: rnieIf,
        condition: boxed(boolIndexExpr(args[3], bindersInScope, placeholders)),
        thenIndex: boxed(indexExpr(args[1], bindersInScope, placeholders)),
        elseIndex: boxed(indexExpr(args[2], bindersInScope, placeholders)))
    if headIs(head, "ifThenElse") and args.len in {3, 4}:
      return RuntimeNatIndexExpr(kind: rnieIf,
        condition: boxed(boolIndexExpr(args[^3], bindersInScope, placeholders)),
        thenIndex: boxed(indexExpr(args[^2], bindersInScope, placeholders)),
        elseIndex: boxed(indexExpr(args[^1], bindersInScope, placeholders)))
    let elim = elimIndexExpr(head, args, bindersInScope,
      placeholders, false)
    if elim.kind == rnieElim:
      return elim
    let callee = resolveDefinedCall(head, args)
    if callee.name.len > 0 and not callee.resultIsBool:
      var callArgs: seq[ref RuntimeNatIndexExpr] = @[]
      for i, arg in callee.valueArgs:
        callArgs.add(boxed(
          if callee.argIsPayload[i]:
            payloadIndexArg(arg, bindersInScope, callee.name, placeholders)
          elif callee.argIsBool[i]: boolIndexExpr(arg, bindersInScope, placeholders)
          else: indexExpr(arg, bindersInScope, placeholders)))
      return RuntimeNatIndexExpr(kind: rnieCall,
        calleeName: callee.name, calleeRefId: callee.refId,
        callArgs: callArgs, callArgIsBool: callee.argIsBool,
        callArgIsPayload: callee.argIsPayload,
        callResultIsBool: false)
    raise newException(ValueError,
      "runtimeIndexedFamily supports only literal, direct Nat " &
      "argument, suc/add/mul/natMin, boolElim conditional, or " &
      "defined Nat-result function, or eliminator fold " &
      "(natElim/optionElim/listElim/vecElim/eqElim) indices")
  proc familyIndexExpr(term: Term, bindersInScope: int):
      RuntimeNatIndexExpr =
    ## The family index expression: Nat families use the arithmetic
    ## language above; Bool families (#867) use the Bool language
    ## (literals, direct argument, `not`, conditional), stored as
    ## the canonical 0/1 int.
    if indexedBool:
      boolIndexExpr(term, bindersInScope)
    else:
      indexExpr(term, bindersInScope)

  var ctors: seq[tuple[name: string, refId: int, entry: GEntry]] = @[]
  for name, entry in globals.pairs:
    if not entry.isDataConstructor or entry.ty.isNil: continue
    var ret = entry.ty
    while not ret.isNil and ret.kind == tPi: ret = ret.scope.bdy
    if not ret.isNil and opaqueTypeHeadId(ret) == family.tm.refId:
      ctors.add((name: name, refId: entry.tm.refId, entry: entry))
  ctors.sort(proc(a, b: tuple[name: string, refId: int,
      entry: GEntry]): int = cmp(a.refId, b.refId))
  if ctors.len == 0:
    raise newException(ValueError,
      "runtimeIndexedFamily declaration has no data constructors")

  for (name, refId, entry) in ctors:
    var binders: seq[Term] = @[]
    var ret = entry.ty
    while not ret.isNil and ret.kind == tPi:
      binders.add(ret)
      ret = ret.scope.bdy
    let resultArgs = familyAppliedTo(ret, family.tm.refId)
    if indexed and resultArgs.len != 1 + offset or
        unindexed and resultArgs.len != offset:
      raise newException(ValueError,
        "runtimeIndexedFamily constructor `" & name &
        "` must return the declared family at its supported index shape")
    if offset > 0:
      # The parameters must be uniform: every constructor returns
      # the family at its own parameter variables (#867). A
      # constructor returning `PFam Nat n` inside `PFam A`, or
      # swapping two parameters, would change the layout mid-tree
      # and fails closed by name.
      var uniform = binders.len >= offset
      if uniform:
        for parameterIndex in 0 ..< offset:
          if binders[parameterIndex].dom.isNil or
              binders[parameterIndex].dom.kind != tType or
              resultArgs[parameterIndex].kind != tV or
              resultArgs[parameterIndex].idx !=
                binders.len - 1 - parameterIndex:
            uniform = false
            break
      if not uniform:
        raise newException(ValueError,
          "runtimeIndexedFamily constructor `" & name &
          "` must return the family at its uniform Univ parameters")
      for binder in binders[offset .. ^1]:
        if binder.scope.adv in parameterNames:
          # Payload surface types spell parameters by name; a
          # constructor binder reusing a parameter name would make
          # that spelling ambiguous.
          raise newException(ValueError,
            "runtimeIndexedFamily constructor `" & name &
            "` binder `" & binder.scope.adv &
            "` shadows a family parameter name")
    for position, binder in binders:
      if binder.dom.isNil or
          (position < offset and
            (binder.qty == q0 or binder.impl)):
        raise newException(ValueError,
          "runtimeIndexedFamily constructor `" & name &
          "` has an erased or implemented parameter or an " &
          "unsupported field")
      if position >= offset and binder.qty == q0 and
          mentionsFamilyRef(binder.dom):
        # An erased recursive/container/higher-order field is
        # dropped from the carrier, so the fold could not form
        # its induction hypothesis; erased payload fields
        # (proofs, scalars, external data) drop soundly.
        raise newException(ValueError,
          "runtimeIndexedFamily constructor `" & name &
          "` has an erased recursive, container, or " &
          "higher-order field; erased fields must be payload " &
          "mentioning neither the family nor (for a wrapper) " &
          "the member parameter")
      if position >= offset and binder.qty == q0 and
          not binder.dom.isNil and binder.dom.kind == tPi:
        # An erased non-recursive higher-order field (#581:
        # `0 k : Nat -> A`, `0 h : Nat -> Nat`,
        # `0 g : Nat -> Fam (suc zero)`) likewise drops from
        # the carrier, so no read site could validate its
        # produced value per invocation; it fails closed by
        # name. An erased proof whose codomain is a
        # parameterized family application (`Nat -> Eq[...]`)
        # stays an erased payload.
        var teleLen = 0
        var codomain = binder.dom
        while not codomain.isNil and codomain.kind == tPi:
          inc teleLen
          codomain = codomain.scope.bdy
        var erasedHo = false
        if not codomain.isNil and codomain.kind == tV:
          let idx = int(codomain.idx)
          let paramBase = teleLen + (position - offset)
          erasedHo = idx >= paramBase and
            idx < paramBase + offset
        elif not codomain.isNil:
          var codHead = codomain
          var codArgs = 0
          while not codHead.isNil and codHead.kind == tApp:
            inc codArgs
            codHead = codHead.fn
          if not codHead.isNil and codHead.kind == tR:
            let codName = globalNameForRef(codHead.refId)
            if codName in ["Nat", "Bool"] and codArgs == 0:
              erasedHo = true
            elif codName.len > 0 and codName in globals and
                not globals[codName].tm.isNil and
                not globals[codName].tm.refIsDefn:
              var codTy = globals[codName].ty
              var codParams = 0
              while not codTy.isNil and codTy.kind == tPi and
                  not codTy.dom.isNil and
                  codTy.dom.kind == tType:
                inc codParams
                codTy = codTy.scope.bdy
              erasedHo = codParams == 0 and codArgs <= 1 and
                codName notin ["Option", "List", "Vec", "unitTy"]
        if erasedHo:
          raise newException(ValueError,
            "runtimeIndexedFamily constructor `" & name &
            "` has an erased higher-order field; erased " &
            "higher-order payloads do not admit")
    var ctor = RuntimeIndexedFamilyConstructorShape(name: name,
      refId: refId, argumentCount: binders.len - offset,
      indexArgumentPosition: -1, fixedIndex: -1)
    for position in offset ..< binders.len:
      if binders[position].qty == q0:
        ctor.erasedArgumentPositions.add(position - offset)
    for position in offset ..< binders.len:
      let binder = binders[position]
      let runtimePosition = position - offset
      if binder.qty != q0 and
          (isNat(binder.dom) or (indexed and isBool(binder.dom))):
        # Bool binders of an indexed family are candidate scalar
        # arguments: a computed index may reference one (`not b`, a
        # conditional condition) even in a Nat family (#867). The
        # referenced filter below drops unreferenced ones back to
        # ordinary payloads.
        ctor.natArgumentPositions.add(runtimePosition)
        if isBool(binder.dom):
          ctor.boolArgumentPositions.add(runtimePosition)
        ctor.natArgumentBinderNames.add(
          if binder.scope.adv.len > 0 and binder.scope.adv != "_":
            binder.scope.adv else: "runtimeIndexedArg" & $runtimePosition)
      else:
        ctor.natArgumentBinderNames.add("")
    proc checkIndexArguments(expr: RuntimeNatIndexExpr,
        expectBool: bool, scope: int, hoFieldPosition = -1,
        hoTeleIsBool: seq[bool] = @[],
        hoTeleDomains: seq[TeleDomainDesc] = @[],
        expectPayload = false) =
      ## Every descriptor leaf must be a constructor argument of the
      ## type its position demands: Nat leaves under arithmetic,
      ## Bool leaves under `not` and in conditional conditions
      ## (#867). The checker already guarantees this for well-typed
      ## constructors; the descriptor re-proves it because stored
      ## scalar arguments are read back without their checked types.
      case expr.kind
      of rnieLiteral:
        discard
      of rnieArgument:
        # Higher-order payload index (#581): positions at or after
        # the field position are telescope binders, classified by
        # the recorded tele kinds instead of constructor binders.
        let leafIsBool =
          if hoFieldPosition >= 0 and
              expr.argumentPosition >= hoFieldPosition:
            let teleIx = expr.argumentPosition - hoFieldPosition
            if teleIx < hoTeleIsBool.len: hoTeleIsBool[teleIx]
            else: not expectBool
          elif expr.argumentPosition >= 0 and
              expr.argumentPosition + offset < binders.len:
            isBool(binders[expr.argumentPosition + offset].dom)
          else: not expectBool
        if expr.argumentPosition < 0 or
            expr.argumentPosition >= scope or
            leafIsBool != expectBool:
          raise newException(ValueError,
            "runtimeIndexedFamily index arguments must have type " &
            (if expectBool: "Bool" else: "Nat"))
      of rniePayloadArgument:
        # Payload leaf (#581): a direct constructor payload field,
        # or a compound higher-order telescope binder (its carrier
        # is materialized at invocation, e.g. `length xs`); never
        # a scalar binder.
        let teleIx = if hoFieldPosition >= 0:
            expr.argumentPosition - hoFieldPosition else: -1
        let isCompoundTele = teleIx >= 0 and
          teleIx < hoTeleDomains.len and
          not teleDomainIsScalar(hoTeleDomains[teleIx])
        if expr.argumentPosition < 0 or
            expr.argumentPosition >= scope or
            (hoFieldPosition >= 0 and
              expr.argumentPosition >= hoFieldPosition and
              not isCompoundTele) or
            (not isCompoundTele and
              (expr.argumentPosition + offset >= binders.len or
              isNat(binders[expr.argumentPosition + offset].dom) or
              isBool(binders[expr.argumentPosition + offset]
                .dom))):
          raise newException(ValueError,
            "runtimeIndexedFamily payload-typed index argument must " &
            "be a direct constructor payload field")
      of rnieSuc:
        if expr.operand.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily has an incomplete suc index")
        checkIndexArguments(expr.operand[], false, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rnieNot:
        if expr.operand.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily has an incomplete not index")
        checkIndexArguments(expr.operand[], true, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rnieAdd, rnieMul, rnieMin:
        if expr.left.isNil or expr.right.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily has an incomplete arithmetic index")
        checkIndexArguments(expr.left[], false, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
        checkIndexArguments(expr.right[], false, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rnieIf:
        if expr.condition.isNil or expr.thenIndex.isNil or
            expr.elseIndex.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily has an incomplete conditional index")
        checkIndexArguments(expr.condition[], true, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
        checkIndexArguments(expr.thenIndex[], expectBool, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
        checkIndexArguments(expr.elseIndex[], expectBool, scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rnieCall:
        for i, arg in expr.callArgs:
          if arg.isNil:
            raise newException(ValueError,
              "runtimeIndexedFamily has an incomplete defined-function index")
          checkIndexArguments(arg[],
            i < expr.callArgIsBool.len and expr.callArgIsBool[i], scope,
            hoFieldPosition, hoTeleIsBool, hoTeleDomains,
            i < expr.callArgIsPayload.len and
              expr.callArgIsPayload[i])
      of rnieElim:
        if expr.elimZero.isNil:
          raise newException(ValueError,
            "runtimeIndexedFamily has an incomplete eliminator index")
        checkIndexArguments(expr.elimZero[], expectBool, scope,
          hoFieldPosition, hoTeleIsBool, hoTeleDomains)
        if expr.elimHead != "eqElim":
          if expr.elimStep.isNil or expr.elimScrut.isNil:
            raise newException(ValueError,
              "runtimeIndexedFamily has an incomplete eliminator index")
          checkIndexArguments(expr.elimStep[], expectBool, scope,
            hoFieldPosition, hoTeleIsBool, hoTeleDomains)
          checkIndexArguments(expr.elimScrut[],
            false, scope,
            hoFieldPosition, hoTeleIsBool, hoTeleDomains,
            expr.elimHead != "natElim")
          if not expr.elimLength.isNil:
            checkIndexArguments(expr.elimLength[], false, scope,
              hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rnieConstructor:
        for i, arg in expr.ctorArgs:
          if arg.isNil:
            raise newException(ValueError,
              "runtimeIndexedFamily has an incomplete constructor " &
              "payload index")
          checkIndexArguments(arg[],
            i < expr.ctorArgIsBool.len and expr.ctorArgIsBool[i],
            scope, hoFieldPosition, hoTeleIsBool, hoTeleDomains,
            i < expr.ctorArgIsPayload.len and
              expr.ctorArgIsPayload[i])
        if not expr.ctorLength.isNil:
          checkIndexArguments(expr.ctorLength[], false, scope,
            hoFieldPosition, hoTeleIsBool, hoTeleDomains)
      of rniePlaceholder:
        # A payload placeholder (tail/element) sits in payload
        # position; a scalar placeholder must match its
        # position's kind.
        if not expectPayload and
            expr.placeholderIsBool != expectBool:
          raise newException(ValueError,
            "runtimeIndexedFamily eliminator index step binder " &
            "must have type " & (if expectBool: "Bool" else: "Nat"))
    proc collectIndexReferenced(expr: RuntimeNatIndexExpr,
        referenced: var seq[int]) =
      ## Constructor argument positions a descriptor index
      ## expression reads; a scalar binder it references must be
      ## stored in the node's scalar-argument array so boundary
      ## validation can evaluate the expression (#867).
      case expr.kind
      of rnieArgument:
        if expr.argumentPosition notin referenced:
          referenced.add(expr.argumentPosition)
      of rnieSuc, rnieNot:
        if not expr.operand.isNil:
          collectIndexReferenced(expr.operand[], referenced)
      of rnieAdd, rnieMul, rnieMin:
        if not expr.left.isNil:
          collectIndexReferenced(expr.left[], referenced)
        if not expr.right.isNil:
          collectIndexReferenced(expr.right[], referenced)
      of rnieIf:
        if not expr.condition.isNil:
          collectIndexReferenced(expr.condition[], referenced)
        if not expr.thenIndex.isNil:
          collectIndexReferenced(expr.thenIndex[], referenced)
        if not expr.elseIndex.isNil:
          collectIndexReferenced(expr.elseIndex[], referenced)
      of rnieCall:
        for arg in expr.callArgs:
          if not arg.isNil:
            collectIndexReferenced(arg[], referenced)
      of rnieElim:
        if not expr.elimZero.isNil:
          collectIndexReferenced(expr.elimZero[], referenced)
        if not expr.elimStep.isNil:
          collectIndexReferenced(expr.elimStep[], referenced)
        if not expr.elimScrut.isNil:
          collectIndexReferenced(expr.elimScrut[], referenced)
        if not expr.elimLength.isNil:
          collectIndexReferenced(expr.elimLength[], referenced)
      of rnieConstructor:
        for arg in expr.ctorArgs:
          if not arg.isNil:
            collectIndexReferenced(arg[], referenced)
        if not expr.ctorLength.isNil:
          collectIndexReferenced(expr.ctorLength[], referenced)
      of rnieLiteral, rniePayloadArgument, rniePlaceholder:
        # A payload leaf reads the stored payload field, not the
        # scalar-argument array (#581); a placeholder reads the
        # fold's loop variable.
        discard
    proc checkErasedNotReferenced(
        ctor: RuntimeIndexedFamilyConstructorShape) =
      ## No descriptor expression may read an erased field
      ## (#581): it is dropped from the carrier, so an index,
      ## Vec/Mat dimension, or payload-typed index argument
      ## mentioning it has nothing to evaluate against at the
      ## boundary. Telescope/Sigma leaves at or after a
      ## higher-order/container field position are not
      ## constructor fields and are excluded by the caller
      ## bounds below.
      if ctor.erasedArgumentPositions.len == 0: return
      proc walk(expr: RuntimeNatIndexExpr, bound: int) =
        case expr.kind
        of rnieArgument, rniePayloadArgument:
          if expr.argumentPosition < bound and
              expr.argumentPosition in
                ctor.erasedArgumentPositions:
            raise newException(ValueError,
              "runtimeIndexedFamily constructor index or " &
              "dimension mentions an erased field; " &
              "erased fields are dropped from the carrier and " &
              "cannot be validated against")
        of rnieSuc, rnieNot:
          if not expr.operand.isNil:
            walk(expr.operand[], bound)
        of rnieAdd, rnieMul, rnieMin:
          if not expr.left.isNil: walk(expr.left[], bound)
          if not expr.right.isNil: walk(expr.right[], bound)
        of rnieIf:
          if not expr.condition.isNil:
            walk(expr.condition[], bound)
          if not expr.thenIndex.isNil:
            walk(expr.thenIndex[], bound)
          if not expr.elseIndex.isNil:
            walk(expr.elseIndex[], bound)
        of rnieCall:
          for arg in expr.callArgs:
            if not arg.isNil: walk(arg[], bound)
        of rnieConstructor:
          for arg in expr.ctorArgs:
            if not arg.isNil: walk(arg[], bound)
          if not expr.ctorLength.isNil:
            walk(expr.ctorLength[], bound)
        of rnieElim:
          if not expr.elimZero.isNil:
            walk(expr.elimZero[], bound)
          if not expr.elimStep.isNil:
            walk(expr.elimStep[], bound)
          if not expr.elimScrut.isNil:
            walk(expr.elimScrut[], bound)
          if not expr.elimLength.isNil:
            walk(expr.elimLength[], bound)
        of rnieLiteral, rniePlaceholder:
          discard
      let arity = ctor.argumentCount
      walk(ctor.resultIndex, arity)
      for expr in ctor.recursiveArgumentIndices: walk(expr, arity)
      for expr in ctor.vectorPayloadIndices: walk(expr, arity)
      for dims in ctor.matrixPayloadIndices:
        for expr in dims: walk(expr, arity)
      for expr in ctor.externalIndexedFamilyIndexExprs:
        walk(expr, arity)
      for i, expr in ctor.hoPayloadIndices:
        walk(expr, ctor.hoPayloadArguments[i])
      for i, expr in ctor.containerPayloadIndices:
        walk(expr, ctor.containerPayloadArguments[i])
        walk(ctor.containerPayloadVecLengths[i],
          ctor.containerPayloadArguments[i])
        for vecLength in ctor.containerPayloadChainVecLengths[i]:
          walk(vecLength, ctor.containerPayloadArguments[i])
    proc checkPayloadIndexFields(ctor: RuntimeIndexedFamilyConstructorShape) =
      ## Every payload leaf must name an ordinary stored payload
      ## field (#581): recursive children live in the child array,
      ## and higher-order / nested-container fields store erased
      ## carriers the callee's compiled proc does not take, so
      ## those fail closed by name at the declaration.
      proc walk(expr: RuntimeNatIndexExpr, teleBase = -1,
          teleDomains: seq[TeleDomainDesc] = @[]) =
        case expr.kind
        of rniePayloadArgument:
          let teleIx = if teleBase >= 0:
              expr.argumentPosition - teleBase else: -1
          if teleIx >= 0 and teleIx < teleDomains.len and
              not teleDomainIsScalar(teleDomains[teleIx]):
            discard # compound telescope binder carrier
          elif true:
            let fieldIndex = ctor.payloadArgumentPositions.find(
              expr.argumentPosition)
            if fieldIndex < 0 or
                expr.argumentPosition in ctor.hoPayloadArguments or
                expr.argumentPosition in
                  ctor.containerPayloadArguments:
              raise newException(ValueError,
                "runtimeIndexedFamily payload-typed index " &
                "argument must be an ordinary constructor " &
                "payload field (not a recursive child or an " &
                "erased higher-order/container field)")
        of rnieSuc, rnieNot:
          if not expr.operand.isNil: walk(expr.operand[], teleBase, teleDomains)
        of rnieAdd, rnieMul, rnieMin:
          if not expr.left.isNil: walk(expr.left[], teleBase, teleDomains)
          if not expr.right.isNil: walk(expr.right[], teleBase, teleDomains)
        of rnieIf:
          if not expr.condition.isNil: walk(expr.condition[], teleBase, teleDomains)
          if not expr.thenIndex.isNil: walk(expr.thenIndex[], teleBase, teleDomains)
          if not expr.elseIndex.isNil: walk(expr.elseIndex[], teleBase, teleDomains)
        of rnieCall:
          for arg in expr.callArgs:
            if not arg.isNil: walk(arg[], teleBase, teleDomains)
        of rnieConstructor:
          for arg in expr.ctorArgs:
            if not arg.isNil: walk(arg[], teleBase, teleDomains)
          if not expr.ctorLength.isNil:
            walk(expr.ctorLength[], teleBase, teleDomains)
        of rnieElim:
          if not expr.elimZero.isNil: walk(expr.elimZero[], teleBase, teleDomains)
          if not expr.elimStep.isNil: walk(expr.elimStep[], teleBase, teleDomains)
          if not expr.elimScrut.isNil: walk(expr.elimScrut[], teleBase, teleDomains)
          if not expr.elimLength.isNil: walk(expr.elimLength[], teleBase, teleDomains)
        of rnieArgument, rnieLiteral, rniePlaceholder:
          discard
      walk(ctor.resultIndex)
      for expr in ctor.recursiveArgumentIndices: walk(expr)
      for expr in ctor.vectorPayloadIndices: walk(expr)
      for dims in ctor.matrixPayloadIndices:
        for expr in dims: walk(expr)
      for expr in ctor.externalIndexedFamilyIndexExprs: walk(expr)
      for i, expr in ctor.hoPayloadIndices:
        walk(expr, ctor.hoPayloadArguments[i],
          ctor.hoPayloadTeleDomains[i])
      for i, expr in ctor.containerPayloadIndices:
        let sigmaOffset = if ctor.containerPayloadChains[i].len <= 1 and
            ctor.containerPayloadKinds[i] ==
              containerPayloadSigmaSecond: 1 else: 0
        walk(expr, ctor.containerPayloadArguments[i] + sigmaOffset,
          ctor.containerPayloadHoTeleDomains[i])
      for vecLengths in ctor.containerPayloadChainVecLengths:
        for expr in vecLengths: walk(expr)
    if unindexed:
      # Parameterized unindexed family (#867): descriptor positions
      # exclude the parameter binders exactly as for an indexed
      # family, recursive fields carry the uniform parameters, and
      # the stored index is the fixed literal 0. Nat binders are
      # already recorded as scalar arguments above; Bool and
      # parameter payloads are ordinary payload fields.
      ctor.resultIndex = RuntimeNatIndexExpr(kind: rnieLiteral, literal: 0)
      ctor.fixedIndex = 0
      for position in offset ..< binders.len:
        let runtimePosition = position - offset
        let dom = binders[position].dom
        if binders[position].qty == q0: continue
        if isNat(dom): continue
        let recursiveArgs = familyAppliedTo(dom, family.tm.refId)
        if recursiveArgs.len > 0 or isPlainFamily(dom):
          if recursiveArgs.len != offset:
            raise newException(ValueError,
              "runtimeIndexedFamily constructor `" & name &
              "` recursive field must carry the uniform Univ parameters")
          var uniform = true
          for parameterIndex in 0 ..< offset:
            if recursiveArgs[parameterIndex].kind != tV or
                recursiveArgs[parameterIndex].idx !=
                  position - 1 - parameterIndex:
              uniform = false
              break
          if not uniform:
            raise newException(ValueError,
              "runtimeIndexedFamily constructor `" & name &
              "` recursive field must carry the uniform Univ parameters")
          ctor.recursiveArgumentPositions.add(runtimePosition)
          ctor.recursiveArgumentIndices.add(RuntimeNatIndexExpr(
            kind: rnieLiteral, literal: 0))
          ctor.recursiveArgumentFamilies.add(0)
          continue
        let vectorArgs = if "Vec" in globals and
            not globals["Vec"].tm.isNil:
          familyAppliedTo(dom, globals["Vec"].tm.refId) else: @[]
        if vectorArgs.len > 0:
          if vectorArgs.len != 2:
            raise newException(ValueError,
              "runtimeIndexedFamily constructor `" & name &
              "` Vec payload must have a Nat index")
          ctor.vectorPayloadArguments.add(runtimePosition)
          ctor.vectorPayloadIndices.add(
            indexExpr(vectorArgs[1], runtimePosition))
        let matrixArgs = if "Mat" in globals and
            not globals["Mat"].tm.isNil:
          familyAppliedTo(dom, globals["Mat"].tm.refId) else: @[]
        if matrixArgs.len > 0:
          if matrixArgs.len != 2:
            raise newException(ValueError,
              "runtimeIndexedFamily Mat payload must have two Nat indices")
          ctor.matrixPayloadArguments.add(runtimePosition)
          ctor.matrixPayloadIndices.add(@[
            indexExpr(matrixArgs[0], runtimePosition),
            indexExpr(matrixArgs[1], runtimePosition)])
        ctor.payloadArgumentPositions.add(runtimePosition)
        ctor.payloadTypes.add(dom)
        recordExternalIndexedFamily(ctor, runtimePosition, dom)
        recordHoPayload(ctor, runtimePosition, dom)
        recordContainerPayload(ctor, runtimePosition, dom)
      for i, vectorIndex in ctor.vectorPayloadIndices:
        checkIndexArguments(vectorIndex, false,
          ctor.vectorPayloadArguments[i])
      for i, dims in ctor.matrixPayloadIndices:
        for dim in dims:
          checkIndexArguments(dim, false, ctor.matrixPayloadArguments[i])
      for i, externalIndex in ctor.externalIndexedFamilyIndexExprs:
        checkIndexArguments(externalIndex,
          ctor.externalIndexedFamilyIndexIsBool[i],
          ctor.externalIndexedFamilyArguments[i])
      for i, hoIndex in ctor.hoPayloadIndices:
        checkIndexArguments(hoIndex, ctor.hoPayloadIndexIsBool[i],
          ctor.hoPayloadArguments[i] + ctor.hoPayloadTeleIsBool[i].len,
          ctor.hoPayloadArguments[i], ctor.hoPayloadTeleIsBool[i],
          ctor.hoPayloadTeleDomains[i])
      for i, containerIndex in ctor.containerPayloadIndices:
        if ctor.containerPayloadChains[i].len > 1:
          # Deep chain: Sigma binder leaves are placeholders;
          # argument leaves are earlier constructor arguments.
          checkIndexArguments(containerIndex,
            ctor.containerPayloadIndexIsBool[i],
            ctor.containerPayloadArguments[i])
          for vecLength in ctor.containerPayloadChainVecLengths[i]:
            checkIndexArguments(vecLength, false,
              ctor.containerPayloadArguments[i])
        else:
          # Sigma binder leaf reuses the telescope-leaf encoding:
          # position = field position, kind from the other component.
          let otherKind = ctor.containerPayloadSigmaOtherKinds[i]
          checkIndexArguments(containerIndex,
            ctor.containerPayloadIndexIsBool[i],
            ctor.containerPayloadArguments[i] +
              (if ctor.containerPayloadKinds[i] ==
                  containerPayloadSigmaSecond: 1 else: 0) +
              ctor.containerPayloadHoTeleIsBool[i].len,
            ctor.containerPayloadArguments[i],
            (if ctor.containerPayloadKinds[i] ==
                containerPayloadSigmaSecond and otherKind >= 0:
              @[otherKind == 1] else: @[]) &
              ctor.containerPayloadHoTeleIsBool[i],
            (if ctor.containerPayloadKinds[i] ==
                containerPayloadSigmaSecond and otherKind >= 0:
              @[TeleDomainDesc(tree: if otherKind == 1: "bool"
                  else: "nat")] else: @[]) &
              ctor.containerPayloadHoTeleDomains[i])
          checkIndexArguments(ctor.containerPayloadVecLengths[i],
            false, ctor.containerPayloadArguments[i])
      # A Bool binder a descriptor expression references (an
      # external payload index, a Vec/Mat conditional) is stored
      # in the scalar-argument array like an indexed family's,
      # not as an ordinary payload field, so validation can
      # evaluate the expression (#867).
      var referenced: seq[int] = @[]
      for vectorIndex in ctor.vectorPayloadIndices:
        collectIndexReferenced(vectorIndex, referenced)
      for dims in ctor.matrixPayloadIndices:
        for dim in dims: collectIndexReferenced(dim, referenced)
      for externalIndex in ctor.externalIndexedFamilyIndexExprs:
        collectIndexReferenced(externalIndex, referenced)
      for i, hoIndex in ctor.hoPayloadIndices:
        var hoReferenced: seq[int] = @[]
        collectIndexReferenced(hoIndex, hoReferenced)
        for position in hoReferenced:
          if position < ctor.hoPayloadArguments[i] and
              position notin referenced:
            referenced.add(position)
      for i, containerIndex in ctor.containerPayloadIndices:
        var containerReferenced: seq[int] = @[]
        collectIndexReferenced(containerIndex, containerReferenced)
        for vecLength in ctor.containerPayloadChainVecLengths[i]:
          collectIndexReferenced(vecLength, containerReferenced)
        for position in containerReferenced:
          if position < ctor.containerPayloadArguments[i] and
              position notin referenced:
            referenced.add(position)
      var movedFromPayload: seq[int] = @[]
      for position in referenced:
        if position in ctor.natArgumentPositions: continue
        if position < 0 or position + offset >= binders.len: continue
        if not isBool(binders[position + offset].dom): continue
        ctor.natArgumentPositions.add(position)
        ctor.boolArgumentPositions.add(position)
        if ctor.natArgumentBinderNames[position].len == 0:
          let binder = binders[position + offset]
          ctor.natArgumentBinderNames[position] =
            if binder.scope.adv.len > 0 and binder.scope.adv != "_":
              binder.scope.adv
            else: "runtimeIndexedArg" & $position
        movedFromPayload.add(position)
      ctor.natArgumentPositions.sort()
      ctor.boolArgumentPositions.sort()
      if movedFromPayload.len > 0:
        var keptPositions: seq[int] = @[]
        var keptTypes: seq[Term] = @[]
        for i, position in ctor.payloadArgumentPositions:
          if position in movedFromPayload: continue
          keptPositions.add(position)
          keptTypes.add(ctor.payloadTypes[i])
        ctor.payloadArgumentPositions = keptPositions
        ctor.payloadTypes = keptTypes
      checkErasedNotReferenced(ctor)
      checkPayloadIndexFields(ctor)
      result.maxChildren = max(result.maxChildren,
        ctor.recursiveArgumentPositions.len)
      result.constructors.add(ctor)
      continue
    let resultIndex = resultArgs[offset]
    let resultDescriptor = familyIndexExpr(resultIndex,
      binders.len - offset)
    if resultDescriptor.kind == rnieLiteral:
      # A Nat family fixed-index constructor stays nullary; a Bool
      # family constructor at a literal index may carry payload and
      # recursive fields (`flagOn (x : Nat) : Flag true`, #867) --
      # the descriptor, guard, and codec already validate payloads
      # per constructor, so only the nullary restriction lifts. A
      # Nat fixed-index constructor whose fields are scalars and
      # higher-order recursive payloads (#581, `tDep (k : Pi(m,
      # Tree m)) : Tree zero`) likewise carries only descriptor-
      # validated fields.
      var hoOnlyFields = binders.len > offset
      for position in offset ..< binders.len:
        let dom = binders[position].dom
        if binders[position].qty == q0: continue
        if isNat(dom) or isBool(dom): continue
        # Head must be a declared family (self or group member);
        # recordHoPayload/recordContainerPayload validate it fully
        # during classification, and a non-family Pi/container
        # payload fails there or at layout derivation by name.
        if dom.isNil or (dom.kind notin {tPi, tSi} and
            not (dom.kind == tApp and
              globalNameForRef(opaqueTypeHeadId(dom)) in
                ["Option", "List", "Vec"])):
          hoOnlyFields = false
          break
      if binders.len != offset and not indexedBool and
          not hoOnlyFields:
        raise newException(ValueError,
          "runtimeIndexedFamily constructor `" & name &
          "` with a fixed index must be nullary")
      ctor.fixedIndex = resultDescriptor.literal
    checkIndexArguments(resultDescriptor, indexedBool,
      binders.len - offset)
    ctor.resultIndex = resultDescriptor
    if resultDescriptor.kind == rnieArgument:
      ctor.indexArgumentPosition = resultDescriptor.argumentPosition
    for position in offset ..< binders.len:
      let runtimePosition = position - offset
      if runtimePosition == ctor.indexArgumentPosition: continue
      if binders[position].qty == q0: continue
      let dom = binders[position].dom
      let recursiveArgs = familyAppliedTo(dom, family.tm.refId)
      if recursiveArgs.len > 0:
        if recursiveArgs.len != 1 + offset:
          raise newException(ValueError,
            "runtimeIndexedFamily constructor `" & name &
            "` recursive field must have one " &
            (if indexedBool: "Bool" else: "Nat") & " index")
        if offset > 0:
          var uniform = true
          for parameterIndex in 0 ..< offset:
            if recursiveArgs[parameterIndex].kind != tV or
                recursiveArgs[parameterIndex].idx !=
                  position - 1 - parameterIndex:
              uniform = false
              break
          if not uniform:
            raise newException(ValueError,
              "runtimeIndexedFamily constructor `" & name &
              "` recursive field must carry the uniform Univ parameters")
        ctor.recursiveArgumentPositions.add(runtimePosition)
        ctor.recursiveArgumentIndices.add(
          familyIndexExpr(recursiveArgs[offset], runtimePosition))
        ctor.recursiveArgumentFamilies.add(0)
        continue
      if isPlainFamily(dom):
        raise newException(ValueError,
          "runtimeIndexedFamily constructor `" & name &
          "` has an unindexed recursive field in an indexed family")
      let vectorArgs = if "Vec" in globals and
          not globals["Vec"].tm.isNil:
        familyAppliedTo(dom, globals["Vec"].tm.refId) else: @[]
      if vectorArgs.len > 0:
        if vectorArgs.len != 2:
          raise newException(ValueError,
            "runtimeIndexedFamily constructor `" & name &
            "` Vec payload must have a Nat index")
        ctor.vectorPayloadArguments.add(runtimePosition)
        ctor.vectorPayloadIndices.add(
          indexExpr(vectorArgs[1], runtimePosition))
      let matrixArgs = if "Mat" in globals and not globals["Mat"].tm.isNil:
        familyAppliedTo(dom, globals["Mat"].tm.refId) else: @[]
      if matrixArgs.len > 0:
        if matrixArgs.len != 2:
          raise newException(ValueError,
            "runtimeIndexedFamily Mat payload must have two Nat indices")
        ctor.matrixPayloadArguments.add(runtimePosition)
        ctor.matrixPayloadIndices.add(@[
          indexExpr(matrixArgs[0], runtimePosition),
          indexExpr(matrixArgs[1], runtimePosition)])
      ctor.payloadArgumentPositions.add(runtimePosition)
      ctor.payloadTypes.add(dom)
      # Record indexed-family payload metadata without treating a different
      # family's value as a recursive child of this family.
      recordExternalIndexedFamily(ctor, runtimePosition, dom)
      recordHoPayload(ctor, runtimePosition, dom)
      recordContainerPayload(ctor, runtimePosition, dom)
    for i, childIndex in ctor.recursiveArgumentIndices:
      checkIndexArguments(childIndex, indexedBool,
        ctor.recursiveArgumentPositions[i])
    for i, vectorIndex in ctor.vectorPayloadIndices:
      checkIndexArguments(vectorIndex, false,
        ctor.vectorPayloadArguments[i])
    for i, dims in ctor.matrixPayloadIndices:
      for dim in dims:
        checkIndexArguments(dim, false, ctor.matrixPayloadArguments[i])
    for i, externalIndex in ctor.externalIndexedFamilyIndexExprs:
      checkIndexArguments(externalIndex,
        ctor.externalIndexedFamilyIndexIsBool[i],
        ctor.externalIndexedFamilyArguments[i])
    for i, hoIndex in ctor.hoPayloadIndices:
      checkIndexArguments(hoIndex, ctor.hoPayloadIndexIsBool[i],
        ctor.hoPayloadArguments[i] + ctor.hoPayloadTeleIsBool[i].len,
        ctor.hoPayloadArguments[i], ctor.hoPayloadTeleIsBool[i],
        ctor.hoPayloadTeleDomains[i])
    for i, containerIndex in ctor.containerPayloadIndices:
      if ctor.containerPayloadChains[i].len > 1:
        checkIndexArguments(containerIndex,
          ctor.containerPayloadIndexIsBool[i],
          ctor.containerPayloadArguments[i])
        for vecLength in ctor.containerPayloadChainVecLengths[i]:
          checkIndexArguments(vecLength, false,
            ctor.containerPayloadArguments[i])
      else:
        # Sigma binder leaf reuses the telescope-leaf encoding:
        # position = field position, kind from the other component.
        let otherKind = ctor.containerPayloadSigmaOtherKinds[i]
        checkIndexArguments(containerIndex,
          ctor.containerPayloadIndexIsBool[i],
          ctor.containerPayloadArguments[i] +
            (if ctor.containerPayloadKinds[i] ==
                containerPayloadSigmaSecond: 1 else: 0) +
            ctor.containerPayloadHoTeleIsBool[i].len,
          ctor.containerPayloadArguments[i],
          (if ctor.containerPayloadKinds[i] ==
              containerPayloadSigmaSecond and otherKind >= 0:
            @[otherKind == 1] else: @[]) &
            ctor.containerPayloadHoTeleIsBool[i])
        checkIndexArguments(ctor.containerPayloadVecLengths[i],
          false, ctor.containerPayloadArguments[i])
    if ctor.boolArgumentPositions.len > 0:
      # A Bool binder the descriptor never references is an ordinary
      # payload field; only index-referenced Bool binders are stored
      # in the node's scalar-argument array. An external payload
      # index counts as a reference (#867): validation evaluates
      # it from the stored scalar arguments.
      var referenced: seq[int] = @[]
      collectIndexReferenced(resultDescriptor, referenced)
      for childIndex in ctor.recursiveArgumentIndices:
        collectIndexReferenced(childIndex, referenced)
      for vectorIndex in ctor.vectorPayloadIndices:
        collectIndexReferenced(vectorIndex, referenced)
      for dims in ctor.matrixPayloadIndices:
        for dim in dims: collectIndexReferenced(dim, referenced)
      for externalIndex in ctor.externalIndexedFamilyIndexExprs:
        collectIndexReferenced(externalIndex, referenced)
      for i, hoIndex in ctor.hoPayloadIndices:
        var hoReferenced: seq[int] = @[]
        collectIndexReferenced(hoIndex, hoReferenced)
        for position in hoReferenced:
          if position < ctor.hoPayloadArguments[i] and
              position notin referenced:
            referenced.add(position)
      for i, containerIndex in ctor.containerPayloadIndices:
        var containerReferenced: seq[int] = @[]
        collectIndexReferenced(containerIndex, containerReferenced)
        for vecLength in ctor.containerPayloadChainVecLengths[i]:
          collectIndexReferenced(vecLength, containerReferenced)
        for position in containerReferenced:
          if position < ctor.containerPayloadArguments[i] and
              position notin referenced:
            referenced.add(position)
      ctor.boolArgumentPositions =
        ctor.boolArgumentPositions.filterIt(it in referenced)
      ctor.natArgumentPositions = ctor.natArgumentPositions.filterIt(
        it in referenced or isNat(binders[it + offset].dom))
    checkErasedNotReferenced(ctor)
    checkPayloadIndexFields(ctor)
    result.maxChildren = max(result.maxChildren,
      ctor.recursiveArgumentPositions.len)
    result.constructors.add(ctor)

type RuntimeCExprShape* = object
  constructorNames*: seq[string]
  logSumConstructorName*: string
  addConstructorName*: string
  constantConstructorName*: string
  scaleConstructorName*: string

proc runtimeIndexedNatRecursiveShape*(globals: Globals,
    familyName: string): RuntimeIndexedNatRecursiveShape =
  ## The transparent recursive slices have three or four constructors:
  ## nullary-at-index `var(n)`, `data(n, Vec Float n)` or
  ## `data(n, VectorData[n])`, and binary
  ## same-index `minus(n, F[n], F[n])`, optionally followed by
  ## `matVec(m,n,Mat[m,n],F[n]):F[m]`. Keep the order explicit because it is
  ## also the host tag ABI. Broader constructor shapes are rejected here.
  if familyName notin globals or "Nat" notin globals:
    raise newException(ValueError,
      "runtimeIndexedNatRecursive requires family and Nat")
  let family = globals[familyName]
  let natId = globals["Nat"].tm.refId
  let dataId = if "VectorData" in globals:
    globals["VectorData"].tm.refId else: -1
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      globals["Nat"].tm.isNil or globals["Nat"].tm.kind != tR or
      family.ty.isNil or family.ty.kind != tPi or
      family.ty.dom.isNil or family.ty.dom.kind != tR or
      family.ty.dom.refId != natId or
      family.ty.scope.bdy.isNil or family.ty.scope.bdy.kind != tType or
      family.ty.qty == q0 or family.ty.impl:
    raise newException(ValueError,
      "runtimeIndexedNatRecursive family must have shape Nat -> Univ")

  var ctors: seq[tuple[name: string, refId: int, entry: GEntry]] = @[]
  for name, entry in globals.pairs:
    if not entry.isDataConstructor or entry.ty.isNil: continue
    var ret = entry.ty
    while not ret.isNil and ret.kind == tPi: ret = ret.scope.bdy
    if not ret.isNil and opaqueTypeHeadId(ret) == family.tm.refId:
      ctors.add((name: name, refId: entry.tm.refId, entry: entry))
  ctors.sort(proc(a, b: tuple[name: string, refId: int,
      entry: GEntry]): int = cmp(a.refId, b.refId))
  if ctors.len notin {3, 4}:
    raise newException(ValueError,
      "runtimeIndexedNatRecursive requires three same-index constructors " &
      "and may add one final index-changing Mat-vector constructor")
  if ctors.len == 4 and "Mat" notin globals:
    raise newException(ValueError,
      "runtimeIndexedNatRecursive Mat-vector constructor requires Mat")

  proc args(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = args(term.fn)
      result.add(term.arg)
  proc familyIndex(term: Term, headId, index: int): bool =
    if term.isNil or opaqueTypeHeadId(term) != headId: return false
    let parts = args(term)
    parts.len == 1 and parts[0].kind == tV and parts[0].idx == index
  proc indexedMatrix(term: Term, headId, firstIndex, secondIndex: int): bool =
    if term.isNil or opaqueTypeHeadId(term) != headId: return false
    let parts = args(term)
    parts.len == 2 and parts[0].kind == tV and
      parts[0].idx == firstIndex and parts[1].kind == tV and
      parts[1].idx == secondIndex
  proc isNat(term: Term): bool =
    not term.isNil and term.kind == tR and term.refId == natId
  proc isFloatVecIndex(term: Term, index: int): bool =
    if "Vec" notin globals or "Float" notin globals or
        globals["Vec"].tm.isNil or globals["Float"].tm.isNil or
        term.isNil or opaqueTypeHeadId(term) != globals["Vec"].tm.refId:
      return false
    let parts = args(term)
    parts.len == 2 and parts[0].kind == tR and
      parts[0].refId == globals["Float"].tm.refId and
      parts[1].kind == tV and parts[1].idx == index
  proc isNatIndexedResult(term: Term, index: int): bool =
    let parts = args(term)
    parts.len == 1 and parts[0].kind == tV and parts[0].idx == index

  for pos, (name, _, entry) in ctors:
    var binders: seq[Term] = @[]
    var ret = entry.ty
    while not ret.isNil and ret.kind == tPi:
      binders.add(ret)
      ret = ret.scope.bdy
    let resultIndex = binders.len - 1
    if ret.isNil or ret.kind != tApp or ret.fn.kind != tR or
        ret.fn.refId != family.tm.refId or
        not isNatIndexedResult(ret, resultIndex) or
        binders.len == 0 or not isNat(binders[0].dom) or
        binders[0].qty == q0 or binders[0].impl:
      raise newException(ValueError,
        "runtimeIndexedNatRecursive constructor `" & name &
        "` has an unsupported index or first field")
    for binder in binders:
      if binder.qty == q0 or binder.impl:
        raise newException(ValueError,
          "runtimeIndexedNatRecursive constructor fields must be computational")
    case pos
    of 0:
      if binders.len != 1:
        raise newException(ValueError,
          "runtimeIndexedNatRecursive first constructor must be nullary after n")
      result.varConstructorName = name
    of 1:
      if binders.len != 2:
        raise newException(ValueError,
          "runtimeIndexedNatRecursive second constructor must carry " &
          "VectorData[n] or Vec Float n")
      if dataId >= 0 and familyIndex(binders[1].dom, dataId, 0):
        result.dataHasVecPayload = false
      elif isFloatVecIndex(binders[1].dom, 0):
        result.dataHasVecPayload = true
      else:
        raise newException(ValueError,
          "runtimeIndexedNatRecursive second constructor must carry " &
          "VectorData[n] or Vec Float n")
      result.dataConstructorName = name
    of 2:
      if binders.len != 3 or
          not familyIndex(binders[1].dom, family.tm.refId, 0) or
          not familyIndex(binders[2].dom, family.tm.refId, 1):
        raise newException(ValueError,
          "runtimeIndexedNatRecursive third constructor must carry two F[n] fields")
      result.minusConstructorName = name
    of 3:
      let matId = globals["Mat"].tm.refId
      let matFamily = globals["Mat"]
      if matFamily.tm.isNil or matFamily.tm.kind != tR or
          matFamily.ty.isNil or matFamily.ty.kind != tPi or
          not isNat(matFamily.ty.dom) or
          matFamily.ty.scope.bdy.isNil or
          matFamily.ty.scope.bdy.kind != tPi or
          not isNat(matFamily.ty.scope.bdy.dom):
        raise newException(ValueError,
          "runtimeIndexedNatRecursive Mat must have shape Nat -> Nat -> Univ")
      if ctors.len != 4 or binders.len != 4 or
          not isNat(binders[1].dom) or
          not indexedMatrix(binders[2].dom, matId, 1, 0) or
          not familyIndex(binders[3].dom, family.tm.refId, 1):
        raise newException(ValueError,
          "runtimeIndexedNatRecursive fourth constructor must be " &
          "Mat-vector F[n] -> F[m]")
      result.matVecConstructorName = name
    else: discard
    result.constructorNames.add(name)

proc runtimeCExprShape*(globals: Globals, cexprName,
    vexprName: string): RuntimeCExprShape =
  ## Accept a log-sum leaf, optional recursive addition/scale nodes, and an
  ## optional scalar Float constant leaf.
  if cexprName notin globals or vexprName notin globals or
      "Nat" notin globals:
    raise newException(ValueError,
      "runtimeCExpr requires CExpr, VExpr, and Nat declarations")
  let cexpr = globals[cexprName]
  let vexpr = globals[vexprName]
  if cexpr.tm.isNil or cexpr.tm.kind != tR or cexpr.ty.isNil or
      cexpr.ty.kind != tType or vexpr.tm.isNil or vexpr.tm.kind != tR or
      globals["Nat"].tm.isNil:
    raise newException(ValueError,
      "runtimeCExpr requires an unindexed CExpr type")
  let natId = globals["Nat"].tm.refId
  var constructors: seq[string] = @[]
  for candidate, entry in globals.pairs:
    if not entry.isDataConstructor or entry.ty.isNil: continue
    var candidateResult = entry.ty
    while not candidateResult.isNil and candidateResult.kind == tPi:
      candidateResult = candidateResult.scope.bdy
    if opaqueTypeHeadId(candidateResult) == cexpr.tm.refId:
      constructors.add(candidate)
  constructors.sort(proc(a, b: string): int =
    cmp(globals[a].tm.refId, globals[b].tm.refId))
  if constructors.len notin {1, 2, 3, 4}:
    raise newException(ValueError,
      "runtimeCExpr supports vLogSum, optional cAdd/cScale, and optional " &
      "Float constant constructors only")
  proc args(term: Term): seq[Term] =
    var current = term
    while not current.isNil and current.kind == tApp:
      result.add(current.arg)
      current = current.fn
    result.reverse()
  for constructorName in constructors:
    var binders: seq[Term] = @[]
    var ret = globals[constructorName].ty
    while not ret.isNil and ret.kind == tPi:
      binders.add(ret)
      ret = ret.scope.bdy
    if ret.isNil or opaqueTypeHeadId(ret) != cexpr.tm.refId or
        binders.anyIt(it.dom.isNil or it.qty == q0 or it.impl):
      raise newException(ValueError,
        "runtimeCExpr constructor has an unsupported result or erased field")
    if binders.len == 2 and binders[0].dom.kind == tR and
        binders[0].dom.refId == natId and
        opaqueTypeHeadId(binders[1].dom) == vexpr.tm.refId:
      let indexedArgs = args(binders[1].dom)
      if indexedArgs.len != 1 or indexedArgs[0].kind != tV or
          indexedArgs[0].idx != 0 or
          result.logSumConstructorName.len > 0:
        raise newException(ValueError,
          "runtimeCExpr vLogSum must have shape " &
          "vLogSum(n: Nat, expr: VExpr[n]): CExpr")
      result.logSumConstructorName = constructorName
    elif binders.len == 2 and
        opaqueTypeHeadId(binders[0].dom) == cexpr.tm.refId and
        opaqueTypeHeadId(binders[1].dom) == cexpr.tm.refId and
        result.addConstructorName.len == 0:
      result.addConstructorName = constructorName
    elif binders.len == 1 and "Float" in globals and
        not globals["Float"].tm.isNil and
        globals["Float"].tm.kind == tR and
        binders[0].dom.kind == tR and
        binders[0].dom.refId == globals["Float"].tm.refId and
        result.constantConstructorName.len == 0:
      result.constantConstructorName = constructorName
    elif binders.len == 2 and "Float" in globals and
        not globals["Float"].tm.isNil and binders[0].dom.kind == tR and
        binders[0].dom.refId == globals["Float"].tm.refId and
        opaqueTypeHeadId(binders[1].dom) == cexpr.tm.refId and
        result.scaleConstructorName.len == 0:
      result.scaleConstructorName = constructorName
    else:
      raise newException(ValueError,
        "runtimeCExpr constructors must be vLogSum(n, VExpr[n]) or " &
        "cAdd(CExpr, CExpr) or cConst(Float) or cScale(Float, CExpr)")
  result.constructorNames = constructors
  if result.logSumConstructorName.len == 0 or
      constructors.len != 1 + (if result.addConstructorName.len == 0: 0 else: 1) +
        (if result.constantConstructorName.len == 0: 0 else: 1) +
        (if result.scaleConstructorName.len == 0: 0 else: 1):
    raise newException(ValueError,
      "runtimeCExpr requires vLogSum and at most one cAdd, cConst, and cScale")

proc runtimeCExprLogSumShape*(globals: Globals, cexprName,
    vexprName: string): string =
  ## Compatibility helper for callers that need the indexed leaf name.
  runtimeCExprShape(globals, cexprName, vexprName).logSumConstructorName

proc runtimeIndexedNatShape*(globals: Globals,
    familyName: string): RuntimeIndexedNatShape =
  if familyName notin globals or
      "Nat" notin globals:
    raise newException(ValueError,
      "runtimeIndexedNat requires family and Nat declarations")
  let family = globals[familyName]
  let natId = globals["Nat"].tm.refId
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn or
      globals["Nat"].tm.isNil or globals["Nat"].tm.kind != tR or
      family.ty.isNil or family.ty.kind != tPi or
      family.ty.dom.isNil or family.ty.dom.kind != tR or
      family.ty.dom.refId != natId or
      family.ty.scope.bdy.isNil or family.ty.scope.bdy.kind != tType or
      family.ty.qty == q0 or family.ty.impl:
    raise newException(ValueError,
      "runtimeIndexedNat family must have exactly the shape Nat -> Univ")

  # RefIds are allocated in declaration order. Sort explicitly so neither
  # codec nor eliminator method order depends on the Globals table iteration.
  var familyCtors: seq[tuple[name: string, refId: int, entry: GEntry]] = @[]
  for name, entry in globals.pairs:
    if not entry.isDataConstructor or entry.ty.isNil: continue
    var ret = entry.ty
    while not ret.isNil and ret.kind == tPi: ret = ret.scope.bdy
    if not ret.isNil and opaqueTypeHeadId(ret) == family.tm.refId:
      familyCtors.add((name: name, refId: entry.tm.refId, entry: entry))
  familyCtors.sort(proc(a, b: tuple[name: string, refId: int,
      entry: GEntry]): int = cmp(a.refId, b.refId))

  proc termArgs(term: Term): seq[Term] =
    if term.isNil: return
    if term.kind == tApp:
      result = termArgs(term.fn)
      result.add(term.arg)

  for (name, _, entry) in familyCtors:
    var piCount = 0
    var binder: Term = nil
    var resultType = entry.ty
    while not resultType.isNil and resultType.kind == tPi:
      inc piCount
      if piCount == 1: binder = resultType
      resultType = resultType.scope.bdy
    if resultType.isNil or resultType.kind != tApp or
        resultType.fn.kind != tR or resultType.fn.refId != family.tm.refId:
      raise newException(ValueError,
        "runtimeIndexedNat constructor result must be an application of " &
        familyName)
    if piCount in {1, 2}:
      if binder.dom.isNil or binder.dom.kind != tR or
          binder.dom.refId != natId or binder.qty == q0 or binder.impl or
          resultType.arg.kind != tV or
          resultType.arg.idx != (if piCount == 1: 0 else: 1) or
          result.dynamicConstructorName.len > 0:
        raise newException(ValueError,
          "runtimeIndexedNat supports one computational `at(n: Nat): F[n]`")
      if piCount == 2:
        let payloadBinder = entry.ty.scope.bdy
        let payloadArgs = termArgs(payloadBinder.dom)
        if payloadBinder.kind != tPi or payloadBinder.qty == q0 or
            payloadBinder.impl:
          raise newException(ValueError,
            "runtimeIndexedNat dynamic payload must be computational")
        if "Vec" in globals and "Float" in globals and
            not globals["Vec"].tm.isNil and not globals["Float"].tm.isNil and
            payloadArgs.len == 2 and payloadArgs[0].kind == tR and
            payloadArgs[0].refId == globals["Float"].tm.refId and
            payloadArgs[1].kind == tV and payloadArgs[1].idx == 0 and
            opaqueTypeHeadId(payloadBinder.dom) == globals["Vec"].tm.refId:
          result.dynamicHasVecPayload = true
        elif "VectorData" in globals and
            not globals["VectorData"].tm.isNil and payloadArgs.len == 1 and
            payloadArgs[0].kind == tV and payloadArgs[0].idx == 0 and
            opaqueTypeHeadId(payloadBinder.dom) ==
              globals["VectorData"].tm.refId:
          result.dynamicHasVectorDataPayload = true
        else:
          raise newException(ValueError,
            "runtimeIndexedNat dynamic payload supports only " &
            "`xs: Vec[Float, n]` or `xs: VectorData[n]`")
      result.dynamicConstructorName = name
    elif piCount == 0:
      if "zero" notin globals or globals["zero"].tm.isNil or
          resultType.arg.kind != tR or
          resultType.arg.refId != globals["zero"].tm.refId or
          result.fixedConstructorName.len > 0:
        raise newException(ValueError,
          "runtimeIndexedNat supports one nullary `base(): F[zero]`")
      result.fixedConstructorName = name
    else:
      raise newException(ValueError,
        "runtimeIndexedNat constructors must be `at(n: Nat): F[n]` or " &
        "nullary `base(): F[zero]`")
    result.constructorNames.add(name)

  if familyCtors.len != 2 or result.dynamicConstructorName.len == 0 or
      result.fixedConstructorName.len == 0:
    raise newException(ValueError,
      "runtimeIndexedNat supports exactly `at(n: Nat): F[n]` and " &
      "`base(): F[zero]`")

proc validateRuntimeIndexedNatShape*(globals: Globals,
    familyName, dynamicConstructorName, fixedConstructorName: string) =
  let shape = runtimeIndexedNatShape(globals, familyName)
  if shape.dynamicConstructorName != dynamicConstructorName or
      shape.fixedConstructorName != fixedConstructorName:
    raise newException(ValueError,
      "runtimeIndexedNat constructor mapping does not match " & familyName)

proc validateRuntimeIndexedNatVecShape(globals: Globals, familyName,
    dynamicConstructorName, fixedConstructorName: string) =
  let shape = runtimeIndexedNatShape(globals, familyName)
  if not (shape.dynamicHasVecPayload or shape.dynamicHasVectorDataPayload) or
      shape.dynamicConstructorName != dynamicConstructorName or
      shape.fixedConstructorName != fixedConstructorName:
    raise newException(ValueError,
      "runtimeIndexedNat Vec payload mapping does not match " & familyName)

proc validateRuntimeIndexedNatRecursiveShape*(globals: Globals,
    familyName, varConstructorName, dataConstructorName,
    minusConstructorName: string, matVecConstructorName = "") =
  let shape = runtimeIndexedNatRecursiveShape(globals, familyName)
  if shape.varConstructorName != varConstructorName or
      shape.dataConstructorName != dataConstructorName or
      shape.minusConstructorName != minusConstructorName or
      shape.matVecConstructorName != matVecConstructorName:
    raise newException(ValueError,
      "runtimeIndexedNatRecursive constructor mapping does not match " &
      familyName)

proc runtimeIndexedNatRecursiveToValue*[key: static[string]](
    value: RuntimeIndexedNatRecursiveVariant[key], globals: Globals,
    familyName: string, expectedIndex: int): Value =
  let shape = runtimeIndexedNatRecursiveShape(globals, familyName)
  validateRuntimeIndexedNatValue(value, expectedIndex)
  let index = runtimeIndexedNatIndex(value)
  let nat = natToValue(index, globals)
  case runtimeIndexedNatConstructor(value)
  of 0:
    result = callRuntimeValue(eval(globals[shape.varConstructorName].tm, @[]),
      @[nat])
  of 1:
    let dataType = callRuntimeValue(eval(globals["VectorData"].tm, @[]),
      @[nat])
    let data = toHostValueWithType(
      runtimeIndexedNatRecursivePayload(value), dataType)
    result = callRuntimeValue(eval(globals[shape.dataConstructorName].tm, @[]),
      @[nat, data])
  of 2:
    let left = runtimeIndexedNatRecursiveToValue(
      runtimeIndexedNatRecursiveLeft(value), globals, familyName, index)
    let right = runtimeIndexedNatRecursiveToValue(
      runtimeIndexedNatRecursiveRight(value), globals, familyName, index)
    result = callRuntimeValue(eval(globals[shape.minusConstructorName].tm, @[]),
      @[nat, left, right])
  of 3:
    if shape.matVecConstructorName.len == 0:
      raiseInvalidRuntimeIndexedNat()
    let inputIndex = runtimeIndexedNatRecursiveInputIndex(value)
    let inputNat = natToValue(inputIndex, globals)
    let matType = callRuntimeValue(eval(globals["Mat"].tm, @[]), @[nat, inputNat])
    let matrix = toHostValueWithType(
      runtimeIndexedNatRecursiveMatrix(value), matType)
    let child = runtimeIndexedNatRecursiveToValue(
      runtimeIndexedNatRecursiveLeft(value), globals, familyName, inputIndex)
    result = callRuntimeValue(eval(globals[shape.matVecConstructorName].tm,
      @[]), @[nat, inputNat, matrix, child])
  else:
    raiseInvalidRuntimeIndexedNat()
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]), @[nat])
  validateRuntimeValueAgainstType(result, expectedType, globals)

proc valueToRuntimeIndexedNatRecursive*[key: static[string]](
    value: Value, globals: Globals, familyName: string, expectedIndex: int):
    RuntimeIndexedNatRecursiveVariant[key] =
  let shape = runtimeIndexedNatRecursiveShape(globals, familyName)
  if expectedIndex < 0:
    raise newException(ValueError, "expected Nat index cannot be negative")
  let expectedNat = natToValue(expectedIndex, globals)
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]),
    @[expectedNat])
  validateRuntimeValueAgainstType(value, expectedType, globals)
  if value.whnfKind != wRef:
    raise newException(ValueError,
      "runtime value is not an indexed constructor of '" & familyName & "'")
  var ctorNames = @[shape.varConstructorName, shape.dataConstructorName,
    shape.minusConstructorName]
  if shape.matVecConstructorName.len > 0:
    ctorNames.add(shape.matVecConstructorName)
  for tag, ctorName in ctorNames:
    if value.whnfRefId != globals[ctorName].tm.refId: continue
    case tag
    of 0:
      if value.whnfSpineLen != 1 or value.whnfSpineKind(0) != eApp:
        break
      let index = valueToNat(value.whnfSpineArg(0), globals)
      if index != expectedIndex:
        raise newException(ValueError, "runtime value has the wrong Nat index")
      return initRuntimeIndexedNatRecursiveVariant[key](0, index, @[], nil, nil)
    of 1:
      if value.whnfSpineLen != 2 or value.whnfSpineKind(0) != eApp or
          value.whnfSpineKind(1) != eApp:
        break
      let index = valueToNat(value.whnfSpineArg(0), globals)
      if index != expectedIndex:
        raise newException(ValueError, "runtime value has the wrong Nat index")
      let dataType = callRuntimeValue(eval(globals["VectorData"].tm, @[]),
        @[expectedNat])
      let encodedData = value.whnfSpineArg(1)
      validateRuntimeValueAgainstType(encodedData, dataType, globals)
      let payload = valueToHost[seq[float64]](encodedData)
      validateRuntimeVectorDataLength(payload, expectedIndex)
      return initRuntimeIndexedNatRecursiveVariant[key](1, index, payload,
        nil, nil)
    of 2:
      if value.whnfSpineLen != 3 or value.whnfSpineKind(0) != eApp or
          value.whnfSpineKind(1) != eApp or
          value.whnfSpineKind(2) != eApp:
        break
      let index = valueToNat(value.whnfSpineArg(0), globals)
      if index != expectedIndex:
        raise newException(ValueError, "runtime value has the wrong Nat index")
      let left = valueToRuntimeIndexedNatRecursive[key](
        value.whnfSpineArg(1), globals, familyName, index)
      let right = valueToRuntimeIndexedNatRecursive[key](
        value.whnfSpineArg(2), globals, familyName, index)
      return initRuntimeIndexedNatRecursiveVariant[key](2, index, @[],
        left, right)
    of 3:
      if value.whnfSpineLen != 4 or value.whnfSpineKind(0) != eApp or
          value.whnfSpineKind(1) != eApp or
          value.whnfSpineKind(2) != eApp or
          value.whnfSpineKind(3) != eApp:
        break
      let index = valueToNat(value.whnfSpineArg(0), globals)
      let inputIndex = valueToNat(value.whnfSpineArg(1), globals)
      if index != expectedIndex:
        raise newException(ValueError, "runtime value has the wrong Nat index")
      let inputNat = natToValue(inputIndex, globals)
      let matType = callRuntimeValue(eval(globals["Mat"].tm, @[]),
        @[expectedNat, inputNat])
      let encodedMatrix = value.whnfSpineArg(2)
      validateRuntimeValueAgainstType(encodedMatrix, matType, globals)
      let matrix = valueToHost[seq[seq[float64]]](encodedMatrix)
      validateRuntimeMatrixDimensions(matrix, index, inputIndex)
      let child = valueToRuntimeIndexedNatRecursive[key](
        value.whnfSpineArg(3), globals, familyName, inputIndex)
      return initRuntimeIndexedNatRecursiveVariant[key](3, index,
        inputIndex, @[], matrix, child, nil)
    else:
      break
  raise newException(ValueError,
    "runtime value is not a supported recursive constructor of '" &
    familyName & "'")

proc valueToRuntimeIndexedNatRecursive*[key: static[string]](
    value: Value, prototype: RuntimeIndexedNatRecursiveVariant[key],
    globals: Globals, familyName: string, expectedIndex: int):
    RuntimeIndexedNatRecursiveVariant[key] =
  discard prototype
  valueToRuntimeIndexedNatRecursive[key](value, globals, familyName,
    expectedIndex)

proc runtimeCExprToValue*[key: static[string]](
    value: RuntimeCExpr[key], globals: Globals, familyName,
    logSumConstructorName, addConstructorName,
    indexedFamilyName: string,
    constantConstructorName = "", scaleConstructorName = ""): Value =
  let shape = runtimeCExprShape(globals, familyName, indexedFamilyName)
  if shape.logSumConstructorName != logSumConstructorName or
      shape.addConstructorName != addConstructorName or
      shape.constantConstructorName != constantConstructorName or
      shape.scaleConstructorName != scaleConstructorName:
    raise newException(ValueError,
      "runtime CExpr constructor mapping does not match " & familyName)
  validateRuntimeCExpr(value)
  proc encode(node: RuntimeCExpr[key]): Value =
    case runtimeCExprTag(node)
    of 0:
      let fields = runtimeCExprLogSumFieldsShallow(node)
      let indexValue = natToValue(fields.index, globals)
      let expression = runtimeIndexedNatRecursiveToValue(fields.expression,
        globals, indexedFamilyName, fields.index)
      callRuntimeValue(eval(globals[logSumConstructorName].tm, @[]),
        @[indexValue, expression])
    of 1:
      if addConstructorName.len == 0:
        raise newException(ValueError,
          "runtime CExpr add constructor is not mapped")
      let fields = runtimeCExprAddFieldsShallow(node)
      callRuntimeValue(eval(globals[addConstructorName].tm, @[]),
        @[encode(fields.left), encode(fields.right)])
    of 2:
      if constantConstructorName.len == 0:
        raise newException(ValueError,
          "runtime CExpr constant constructor is not mapped")
      callRuntimeValue(eval(globals[constantConstructorName].tm, @[]),
        @[toHostValueWithType(node.scalar, eval(globals["Float"].tm, @[]))])
    of 3:
      if scaleConstructorName.len == 0:
        raise newException(ValueError,
          "runtime CExpr scale constructor is not mapped")
      let fields = runtimeCExprScaleFieldsShallow(node)
      callRuntimeValue(eval(globals[scaleConstructorName].tm, @[]), @[
        toHostValueWithType(fields.factor, eval(globals["Float"].tm, @[])),
        encode(fields.child)])
    else:
      raise newException(ValueError, "invalid runtime CExpr constructor tag")
  result = encode(value)
  validateRuntimeValueAgainstType(result, eval(globals[familyName].tm, @[]),
    globals)

proc valueToRuntimeCExpr*[key: static[string]](value: Value,
    globals: Globals, familyName, logSumConstructorName,
    addConstructorName,
    indexedFamilyName: string,
    constantConstructorName = "", scaleConstructorName = ""):
    RuntimeCExpr[key] =
  let shape = runtimeCExprShape(globals, familyName, indexedFamilyName)
  if shape.logSumConstructorName != logSumConstructorName or
      shape.addConstructorName != addConstructorName or
      shape.constantConstructorName != constantConstructorName or
      shape.scaleConstructorName != scaleConstructorName:
    raise newException(ValueError,
      "runtime CExpr constructor mapping does not match " & familyName)
  validateRuntimeValueAgainstType(value, eval(globals[familyName].tm, @[]),
    globals)
  proc decode(node: Value): RuntimeCExpr[key] =
    if node.whnfKind != wRef:
      raise newException(ValueError, "runtime value is not a CExpr constructor")
    if node.whnfRefId == globals[logSumConstructorName].tm.refId:
      if node.whnfSpineLen != 2 or node.whnfSpineKind(0) != eApp or
          node.whnfSpineKind(1) != eApp:
        raise newException(ValueError, "malformed runtime CExpr vLogSum")
      let index = valueToNat(node.whnfSpineArg(0), globals)
      let expression = valueToRuntimeIndexedNatRecursive[key](
        node.whnfSpineArg(1), globals, indexedFamilyName, index)
      return initRuntimeCExprLogSum[key](index, expression)
    if addConstructorName.len > 0 and
        node.whnfRefId == globals[addConstructorName].tm.refId:
      if node.whnfSpineLen != 2 or node.whnfSpineKind(0) != eApp or
          node.whnfSpineKind(1) != eApp:
        raise newException(ValueError, "malformed runtime CExpr cAdd")
      return initRuntimeCExprAdd[key](decode(node.whnfSpineArg(0)),
        decode(node.whnfSpineArg(1)))
    if constantConstructorName.len > 0 and
        node.whnfRefId == globals[constantConstructorName].tm.refId:
      if node.whnfSpineLen != 1 or node.whnfSpineKind(0) != eApp:
        raise newException(ValueError, "malformed runtime CExpr cConst")
      return initRuntimeCExprConstant[key](
        valueToHost[float64](node.whnfSpineArg(0)))
    if scaleConstructorName.len > 0 and
        node.whnfRefId == globals[scaleConstructorName].tm.refId:
      if node.whnfSpineLen != 2 or node.whnfSpineKind(0) != eApp or
          node.whnfSpineKind(1) != eApp:
        raise newException(ValueError, "malformed runtime CExpr cScale")
      return initRuntimeCExprScale[key](
        valueToHost[float64](node.whnfSpineArg(0)),
        decode(node.whnfSpineArg(1)))
    raise newException(ValueError, "runtime value has an unsupported CExpr tag")
  decode(value)

proc runtimeCExprLogSumToValue*[key: static[string]](
    value: RuntimeCExpr[key], globals: Globals, familyName,
    constructorName, indexedFamilyName: string): Value =
  runtimeCExprToValue(value, globals, familyName, constructorName, "",
    indexedFamilyName)

proc valueToRuntimeCExprLogSum*[key: static[string]](value: Value,
    globals: Globals, familyName, constructorName,
    indexedFamilyName: string): RuntimeCExpr[key] =
  valueToRuntimeCExpr[key](value, globals, familyName, constructorName, "",
    indexedFamilyName)

proc runtimeIndexedNatToValue*[key: static[string]](
    value: RuntimeIndexedNatVariant[key], globals: Globals,
    familyName, dynamicConstructorName, fixedConstructorName: string,
    expectedIndex: int): Value =
  validateRuntimeIndexedNatShape(globals, familyName,
    dynamicConstructorName, fixedConstructorName)
  validateRuntimeIndexedNatValue(value, expectedIndex)
  if runtimeIndexedNatConstructor(value) == 0:
    result = callRuntimeValue(eval(globals[dynamicConstructorName].tm, @[]),
      @[natToValue(runtimeIndexedNatIndex(value), globals)])
  else:
    result = eval(globals[fixedConstructorName].tm, @[])
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]),
    @[natToValue(expectedIndex, globals)])
  validateRuntimeValueAgainstType(result, expectedType, globals)

proc valueToRuntimeIndexedNat*[key: static[string]](
    value: Value, globals: Globals, familyName, dynamicConstructorName,
    fixedConstructorName: string,
    expectedIndex: int): RuntimeIndexedNatVariant[key] =
  validateRuntimeIndexedNatShape(globals, familyName,
    dynamicConstructorName, fixedConstructorName)
  if expectedIndex < 0:
    raise newException(ValueError, "expected Nat index cannot be negative")
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]),
    @[natToValue(expectedIndex, globals)])
  validateRuntimeValueAgainstType(value, expectedType, globals)
  if value.whnfKind != wRef:
    raise newException(ValueError,
      "runtime value is not an indexed constructor of '" & familyName & "'")
  if value.whnfRefId == globals[dynamicConstructorName].tm.refId and
      value.whnfSpineLen == 1 and value.whnfSpineKind(0) == eApp:
    let index = valueToNat(value.whnfSpineArg(0), globals)
    if index == expectedIndex:
      return initRuntimeIndexedNatVariant[key](0, index)
    raise newException(ValueError, "runtime value has the wrong Nat index")
  if value.whnfRefId == globals[fixedConstructorName].tm.refId and
      value.whnfSpineLen == 0 and expectedIndex == 0:
    return initRuntimeIndexedNatVariant[key](1, 0)
  raise newException(ValueError,
    "runtime value is not an indexed constructor of '" & familyName & "'")

proc valueToRuntimeIndexedNat*[key: static[string]](
    value: Value, prototype: RuntimeIndexedNatVariant[key], globals: Globals,
    familyName, dynamicConstructorName, fixedConstructorName: string,
    expectedIndex: int): RuntimeIndexedNatVariant[key] =
  discard prototype
  valueToRuntimeIndexedNat[key](value, globals, familyName,
    dynamicConstructorName, fixedConstructorName,
    expectedIndex)

proc runtimeIndexedNatVecToValue*[key: static[string]](
    value: RuntimeIndexedNatVecVariant[key], globals: Globals,
    familyName, dynamicConstructorName, fixedConstructorName: string,
    expectedIndex: int): Value =
  validateRuntimeIndexedNatVecShape(globals, familyName,
    dynamicConstructorName, fixedConstructorName)
  validateRuntimeIndexedNatValue(value, expectedIndex)
  if runtimeIndexedNatConstructor(value) == 0:
    let shape = runtimeIndexedNatShape(globals, familyName)
    let payload = if shape.dynamicHasVectorDataPayload:
      let dataType = callRuntimeValue(eval(globals["VectorData"].tm, @[]),
        @[natToValue(expectedIndex, globals)])
      toHostValueWithType(runtimeIndexedNatVecPayload(value), dataType)
    else:
      let encodeFloat = proc(item: float64, globals: Globals): Value =
        toHostValueWithType(item, eval(globals["Float"].tm, @[]))
      seqToVecValue(runtimeIndexedNatVecPayload(value),
        expectedIndex, globals, "Vec", encodeFloat,
        eval(globals["Float"].tm, @[]))
    result = callRuntimeValue(eval(globals[dynamicConstructorName].tm, @[]),
      @[natToValue(expectedIndex, globals), payload])
  else:
    result = eval(globals[fixedConstructorName].tm, @[])
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]),
    @[natToValue(expectedIndex, globals)])
  validateRuntimeValueAgainstType(result, expectedType, globals)

proc valueToRuntimeIndexedNatVec*[key: static[string]](
    value: Value, globals: Globals, familyName, dynamicConstructorName,
    fixedConstructorName: string, expectedIndex: int):
    RuntimeIndexedNatVecVariant[key] =
  validateRuntimeIndexedNatVecShape(globals, familyName,
    dynamicConstructorName, fixedConstructorName)
  if expectedIndex < 0:
    raise newException(ValueError, "expected Nat index cannot be negative")
  let expectedType = callRuntimeValue(eval(globals[familyName].tm, @[]),
    @[natToValue(expectedIndex, globals)])
  validateRuntimeValueAgainstType(value, expectedType, globals)
  if value.whnfKind == wRef and
      value.whnfRefId == globals[dynamicConstructorName].tm.refId and
      value.whnfSpineLen == 2 and value.whnfSpineKind(0) == eApp and
      value.whnfSpineKind(1) == eApp:
    let index = valueToNat(value.whnfSpineArg(0), globals)
    if index != expectedIndex:
      raise newException(ValueError, "runtime value has the wrong Nat index")
    let decodeFloat = proc(item: Value, globals: Globals): float64 =
      valueToHost[float64](item)
    let shape = runtimeIndexedNatShape(globals, familyName)
    let payload = if shape.dynamicHasVectorDataPayload:
      let decoded = valueToHost[seq[float64]](value.whnfSpineArg(1))
      if decoded.len != expectedIndex:
        raise newException(ValueError,
          "runtime VectorData payload length does not match its index")
      decoded
    else:
      vecValueToSeq(value.whnfSpineArg(1), expectedIndex,
        globals, "Vec", decodeFloat)
    return initRuntimeIndexedNatVecVariant[key](0, index, payload)
  if value.whnfKind == wRef and
      value.whnfRefId == globals[fixedConstructorName].tm.refId and
      value.whnfSpineLen == 0 and expectedIndex == 0:
    return initRuntimeIndexedNatVecVariant[key](1, 0, @[])
  raise newException(ValueError,
    "runtime value is not an indexed constructor of '" & familyName & "'")

proc valueToRuntimeIndexedNatVec*[key: static[string]](
    value: Value, prototype: RuntimeIndexedNatVecVariant[key], globals: Globals,
    familyName, dynamicConstructorName, fixedConstructorName: string,
    expectedIndex: int): RuntimeIndexedNatVecVariant[key] =
  discard prototype
  valueToRuntimeIndexedNatVec[key](value, globals, familyName,
    dynamicConstructorName, fixedConstructorName, expectedIndex)

proc runtimeVariantArity(entry: GEntry): int =
  var ty = entry.ty
  while not ty.isNil and ty.kind == tPi:
    inc result
    ty = ty.scope.bdy

proc validateRuntimeVariantArguments(constructorName: string,
    arguments: openArray[Value], globals: Globals) =
  ## Check constructor payloads against each successive Pi domain. Applying
  ## each prior argument first preserves dependencies between constructor
  ## fields, such as an index field followed by a value indexed by it.
  var currentType = eval(globals[constructorName].ty, @[])
  for index, argument in arguments:
    if currentType.isNil or currentType.whnfKind != wPi:
      raise newException(ValueError,
        "runtime variant constructor '" & constructorName &
        "' has no domain for argument " & $index)
    try:
      validateRuntimeValueAgainstType(argument, currentType.whnfDom, globals)
    except ValueError as error:
      raise newException(ValueError,
        "runtime variant constructor '" & constructorName &
        "' argument " & $index & " has the wrong type: " & error.msg)
    currentType = whnfScopeApply(currentType, argument)

proc validateRuntimeConstructorValue(value, expectedType: Value,
    globals: Globals): bool =
  ## Runtime primitive terms do not carry their Eponym type in their syntax.
  ## Validate constructor applications through their checked Pi domains so
  ## those terms cannot be smuggled into an unrelated constructor field.
  if value.isNil or value.whnfKind != wRef: return false
  for name, entry in globals.pairs:
    if not entry.isDataConstructor or entry.tm.isNil or
        entry.tm.kind != tR or entry.tm.refId != value.whnfRefId:
      continue
    if value.whnfSpineLen != runtimeVariantArity(entry):
      raise newException(ValueError,
        "runtime constructor '" & name & "' has an invalid spine")
    var currentType = eval(entry.ty, @[])
    for index in 0 ..< value.whnfSpineLen:
      if value.whnfSpineKind(index) != eApp:
        raise newException(ValueError,
          "runtime constructor '" & name &
          "' spine contains a non-argument field")
      let argument = value.whnfSpineArg(index)
      if currentType.isNil or currentType.whnfKind != wPi:
        raise newException(ValueError,
          "runtime constructor '" & name &
          "' has no domain for argument " & $index)
      validateRuntimeValueAgainstType(argument, currentType.whnfDom, globals)
      currentType = whnfScopeApply(currentType, argument)
    var supply = Supply()
    for _, globalEntry in globals.pairs:
      if not globalEntry.tm.isNil and globalEntry.tm.kind == tR:
        reserveFreshIdsThrough(supply, globalEntry.tm.refId)
    areEqual(supply, vStar(), currentType, expectedType)
    return true
  false

proc validateRuntimeVariantConstructors*(globals: Globals,
    familyName: string, constructors: openArray[string]) =
  if familyName notin globals or constructors.len == 0:
    raise newException(ValueError,
      "runtimeVariant requires a declared family and constructors")
  let family = globals[familyName]
  if family.tm.isNil or family.tm.kind != tR or family.tm.refIsDefn:
    raise newException(ValueError,
      "runtimeVariant requires a declared data family")
  for name in constructors:
    if name notin globals:
      raise newException(ValueError,
        "runtimeVariant constructor '" & name & "' is not declared")
    let ctor = globals[name]
    if not ctor.isDataConstructor or ctor.ty.isNil:
      raise newException(ValueError,
        "runtimeVariant member '" & name & "' is not a data constructor")
    var resultType = ctor.ty
    while not resultType.isNil and resultType.kind == tPi:
      resultType = resultType.scope.bdy
    if resultType.isNil or opaqueTypeHeadId(resultType) != family.tm.refId:
      raise newException(ValueError,
        "runtimeVariant constructor '" & name &
        "' does not return family '" & familyName & "'")

proc runtimeVariantConstructorNames*(globals: Globals,
                                     familyName: string): seq[string] =
  if familyName notin globals:
    raise newException(ValueError,
      "runtimeVariant family '" & familyName & "' is not declared")
  let familyId = globals[familyName].tm.refId
  for name, entry in globals.pairs:
    if not entry.isDataConstructor or entry.ty.isNil: continue
    var resultType = entry.ty
    while not resultType.isNil and resultType.kind == tPi:
      resultType = resultType.scope.bdy
    if not resultType.isNil and opaqueTypeHeadId(resultType) == familyId:
      result.add(name)

proc runtimeVariantToValue*(variant: RuntimeVariant, globals: Globals,
    familyName: string, constructors: openArray[string]): Value =
  validateRuntimeVariantConstructors(globals, familyName, constructors)
  if variant.constructor notin constructors or
      variant.constructor notin globals:
    raise newException(ValueError,
      "runtime variant constructor is not a member of '" & familyName & "'")
  let ctor = globals[variant.constructor]
  let expectedArity = runtimeVariantArity(ctor)
  if variant.arguments.len != expectedArity:
    raise newException(ValueError,
      "runtime variant constructor '" & variant.constructor &
      "' expects " & $expectedArity & " arguments, got " &
      $variant.arguments.len)
  validateRuntimeVariantArguments(variant.constructor, variant.arguments,
    globals)
  result = callRuntimeValue(eval(ctor.tm, @[]), variant.arguments)
  if result.whnfKind != wRef or result.whnfRefId != ctor.tm.refId or
      result.whnfSpineLen != expectedArity:
    raise newException(ValueError,
      "runtime variant constructor application has an invalid spine")

proc valueToRuntimeVariant*(value: Value, globals: Globals,
    familyName: string, constructors: openArray[string]): RuntimeVariant =
  validateRuntimeVariantConstructors(globals, familyName, constructors)
  if value.whnfKind != wRef:
    raise newException(ValueError,
      "runtime value is not a constructor of '" & familyName & "'")
  for name in constructors:
    let ctor = globals[name]
    if value.whnfRefId != ctor.tm.refId: continue
    let expectedArity = runtimeVariantArity(ctor)
    if value.whnfSpineLen != expectedArity:
      raise newException(ValueError,
        "runtime variant constructor '" & name & "' has an invalid spine")
    result.constructor = name
    for i in 0 ..< value.whnfSpineLen:
      if value.whnfSpineKind(i) != eApp:
        raise newException(ValueError,
          "runtime variant constructor spine contains a non-argument field")
      result.arguments.add(value.whnfSpineArg(i))
    return
  raise newException(ValueError,
    "runtime value is not a constructor of '" & familyName & "'")

proc validateRuntimeValueType*(value: Value, globals: Globals,
                               typeName: string) =
  ## Check an unmapped generic Value against a named Eponym type. This is a
  ## runtime type check, not a host representation mapping.
  if typeName notin globals or value.isNil or value.syn.isNil:
    raise newException(ValueError,
      "cannot validate runtime Value against Eponym type '" & typeName & "'")
  let expected = eval(globals[typeName].tm, @[])
  validateRuntimeValueType(value, expected, globals)

proc runtimeGlobalValue*(globals: Globals, name: string): Value =
  if name notin globals or globals[name].tm.isNil:
    raise newException(ValueError,
      "runtime type expression refers to unknown Eponym name '" & name & "'")
  eval(globals[name].tm, @[])

proc runtimeDependentArrowType*(domain: Value, globals: Globals,
    codomainFn: proc(argument: Value): Value {.closure.},
    priorArguments: openArray[Value] = []): Value =
  ## Build a dependent Pi type, reserving IDs used by checked globals and
  ## earlier binders before introducing the new parameter.
  if domain.isNil or codomainFn.isNil:
    raise newException(ValueError, "cannot build an incomplete dependent Pi")
  var supply = Supply()
  for _, entry in globals.pairs:
    if not entry.tm.isNil and entry.tm.kind == tR:
      reserveFreshIdsThrough(supply, entry.tm.refId)
  for prior in priorArguments:
    if not prior.isNil and prior.whnfKind == wRef:
      reserveFreshIdsThrough(supply, prior.whnfRefId)
  let argument = freshPara(supply, domain)
  let codomain = codomainFn(argument)
  runtimeDependentPiType(domain, argument, codomain, codomainFn)

proc runtimeDependentSigmaType*(domain: Value, globals: Globals,
    codomainFn: proc(argument: Value): Value {.closure.},
    priorArguments: openArray[Value] = []): Value =
  ## Build a dependent Sigma type, reserving IDs used by checked globals and
  ## earlier binders before introducing the new field.
  if domain.isNil or codomainFn.isNil:
    raise newException(ValueError,
      "cannot build an incomplete dependent Sigma")
  var supply = Supply()
  for _, entry in globals.pairs:
    if not entry.tm.isNil and entry.tm.kind == tR:
      reserveFreshIdsThrough(supply, entry.tm.refId)
  for prior in priorArguments:
    if not prior.isNil and prior.whnfKind == wRef:
      reserveFreshIdsThrough(supply, prior.whnfRefId)
  let argument = freshPara(supply, domain)
  let codomain = codomainFn(argument)
  runtimeDependentSigmaType(domain, argument, codomain, codomainFn)

proc runtimeGlobalTypeWitness*(globals: Globals, name: string): Value =
  ## Return a generic type witness only for a named, unindexed Eponym type.
  ## A mapped indexed family needs its indices as well as its Nim type mapping.
  if name notin globals or globals[name].tm.isNil or
      globals[name].ty.isNil:
    return nil
  let declaredType = eval(globals[name].ty, @[])
  if declaredType.whnfKind != wType: return nil
  eval(globals[name].tm, @[])

proc runtimeTypeWitnessOrUniverse*(witness: Value): Value =
  if witness.isNil: vType(0) else: witness

proc runtimeValueTerm(value: Value, globals: Globals): Term =
  if value.isNil: return nil
  case value.whnfKind
  of wInt: return tmInt(value.whnfIntVal)
  of wNatLit: return tmNatLit(value.whnfNatLitVal)
  of wRef:
    for _, entry in globals.pairs:
      if not entry.tm.isNil and entry.tm.kind == tR and
          entry.tm.refId == value.whnfRefId:
        result = entry.tm
        for i in 0 ..< value.whnfSpineLen:
          if value.whnfSpineKind(i) != eApp: return value.syn
          let argument = runtimeValueTerm(value.whnfSpineArg(i), globals)
          if argument.isNil: return value.syn
          result = tmApp(result, argument)
        return
    return value.syn
  of wLam, wLam0:
    if not value.whnf.hostFunctionType.isNil:
      return Term(kind: tR, refId: -1,
        refTyp: value.whnf.hostFunctionType, refIsDefn: false, refVal: nil)
    if value.syn.isNil:
      raise newException(ValueError,
        "runtime Value has no syntax for type inference")
    return value.syn
  of wHost:
    if not value.whnf.hostEponymType.isNil:
      return Term(kind: tR, refId: -1,
        refTyp: value.whnf.hostEponymType, refIsDefn: false, refVal: nil)
    return value.syn
  else:
    value.syn

proc inferRuntimeValueType(value: Value, globals: Globals,
                          supply: var Supply): Value =
  if value.isNil:
    raise newException(ValueError, "cannot infer the type of a nil runtime Value")
  case value.whnfKind
  of wInt:
    if "Int" notin globals:
      raise newException(ValueError,
        "cannot infer an Int Value without the Int declaration")
    return eval(globals["Int"].tm, @[])
  of wNatLit:
    if "Nat" notin globals:
      raise newException(ValueError,
        "cannot infer a Nat Value without the Nat declaration")
    return eval(globals["Nat"].tm, @[])
  of wRef:
    let natConstructors = canonicalNatConstructorIds(globals)
    if natConstructors.valid and
        value.whnfRefId in [natConstructors.zeroId, natConstructors.sucId]:
      # `infer` recursively checks every `suc` argument. Recognize canonical
      # Nat constructor chains iteratively so large runtime indices do not
      # exhaust the Nim call stack just to recover their type.
      discard valueToNat(value, globals)
      return eval(globals["Nat"].tm, @[])
    var term: Term = nil
    for _, entry in globals.pairs:
      if not entry.tm.isNil and entry.tm.kind == tR and
          entry.tm.refId == value.whnfRefId:
        term = entry.tm
        break
    if term.isNil:
      raise newException(ValueError,
        "runtime Value reference is not present in checked globals")
    for i in 0 ..< value.whnfSpineLen:
      if value.whnfSpineKind(i) != eApp:
        raise newException(ValueError,
          "cannot infer runtime Value type through a non-application spine")
      let argument = runtimeValueTerm(value.whnfSpineArg(i), globals)
      if argument.isNil:
        raise newException(ValueError,
          "runtime Value argument has no syntax for type inference")
      term = tmApp(term, argument)
    return infer(supply, term)
  of wLam, wLam0:
    if not value.whnf.hostFunctionType.isNil:
      return value.whnf.hostFunctionType
    if value.syn.isNil:
      raise newException(ValueError,
        "runtime Value has no syntax for type inference")
    return infer(supply, value.syn)
  of wHost:
    if not value.whnf.hostEponymType.isNil:
      return value.whnf.hostEponymType
    if value.syn.isNil:
      raise newException(ValueError,
        "runtime Value has no syntax for type inference")
    return infer(supply, value.syn)
  else:
    if value.syn.isNil:
      raise newException(ValueError,
        "runtime Value has no syntax for type inference")
    infer(supply, value.syn)

proc runtimeValueTypeOf*(value: Value, globals: Globals): Value =
  ## Infer a runtime Value's Eponym type while keeping generated IDs clear of
  ## the checked globals in its environment.
  if value.isNil:
    raise newException(ValueError,
      "cannot infer the type of a nil runtime Value")
  var supply = Supply()
  for _, entry in globals.pairs:
    if not entry.tm.isNil and entry.tm.kind == tR:
      reserveFreshIdsThrough(supply, entry.tm.refId)
  result = inferRuntimeValueType(value, globals, supply)
  if result.isNil:
    raise newException(ValueError,
      "runtime Value has no inferable Eponym type witness")

proc validateRuntimeValueType*(value, expectedType: Value,
                               globals: Globals) =
  if value.isNil or expectedType.isNil:
    raise newException(ValueError, "cannot validate an incomplete runtime Value")
  var supply = Supply()
  for _, entry in globals.pairs:
    if not entry.tm.isNil and entry.tm.kind == tR:
      reserveFreshIdsThrough(supply, entry.tm.refId)
  let inferred = inferRuntimeValueType(value, globals, supply)
  # Runtime values produced by checked Eponym code may have a more precise
  # Pi quantity than the API contract. A q0/q1 implementation can satisfy a
  # qOmega contract through covariant Pi codomains, while domain quantities
  # remain exact; use the same directional relation as elaboration.
  areEqual(supply, vStar(), inferred, expectedType,
    qtySubsumption = true)

proc validateRuntimeValueAgainstType*(value, expectedType: Value,
    globals: Globals) =
  ## Validate pair values structurally against Sigma types. Other values use
  ## ordinary checked runtime type inference, including Pi-valued callbacks.
  if value.isNil or expectedType.isNil:
    raise newException(ValueError, "cannot validate an incomplete runtime Value")
  var expectedInt = false
  var expectedNat = false
  if expectedType.whnfKind == wRef and expectedType.whnfSpineLen == 0:
    if "Int" in globals:
      let intType = runtimeGlobalValue(globals, "Int")
      if intType.whnfKind == wRef and
          expectedType.whnfRefId == intType.whnfRefId:
        expectedInt = true
    if "Nat" in globals:
      let natType = runtimeGlobalValue(globals, "Nat")
      if natType.whnfKind == wRef and
          expectedType.whnfRefId == natType.whnfRefId:
        expectedNat = true
  if value.whnfKind == wInt:
    if expectedInt: return
    raise newException(ValueError,
      "runtime value type mismatch: Int does not match the expected Eponym type")
  if value.whnfKind == wNatLit:
    if expectedNat:
      discard valueToNat(value, globals)
      return
    raise newException(ValueError,
      "runtime value type mismatch: Nat does not match the expected Eponym type")
  if expectedInt:
    raise newException(ValueError, "runtime value type mismatch for Int")
  if expectedNat:
    discard valueToNat(value, globals)
    return
  if expectedType.whnfKind == wSi:
    if value.whnfKind != wPair:
      raise newException(ValueError,
        "runtime value is not a pair for the expected Sigma type")
    let first = runtimePairFirst(value)
    validateRuntimeValueAgainstType(first, expectedType.whnfDom, globals)
    let codomain = whnfScopeApply(expectedType, first)
    validateRuntimeValueAgainstType(runtimePairSecond(value), codomain, globals)
    return
  if validateRuntimeConstructorValue(value, expectedType, globals): return
  validateRuntimeValueType(value, expectedType, globals)

proc runtimePiDomainAfterArgs*(piType: Value,
    priorArguments: openArray[Value]): Value =
  ## Return the next argument domain after consuming preceding Pi arguments.
  var current = piType
  for argument in priorArguments:
    if current.isNil or current.whnfKind != wPi:
      raise newException(ValueError,
        "runtime callback Pi witness has fewer arguments than supplied")
    current = whnfScopeApply(current, argument)
  if current.isNil or current.whnfKind != wPi:
    raise newException(ValueError,
      "runtime callback Pi witness has no remaining argument domain")
  current.whnfDom

proc runtimePiResultAfterArgs*(piType: Value,
    arguments: openArray[Value]): Value =
  ## Apply a runtime Pi witness to all callback arguments to get its result.
  result = piType
  for argument in arguments:
    if result.isNil or result.whnfKind != wPi:
      raise newException(ValueError,
        "runtime callback Pi witness has fewer arguments than supplied")
    result = whnfScopeApply(result, argument)

proc prependErasedTypeArgs*(typeArgCount: int,
                            args: openArray[Value]): seq[Value] =
  ## Runtime computation does not inspect type-level generic binders. Supply
  ## one inert universe value for each such binder before the term arguments.
  result = newSeqOfCap[Value](typeArgCount + args.len)
  for _ in 0 ..< typeArgCount:
    result.add(vType(0))
  for arg in args:
    result.add(arg)

proc prependRuntimeArgs*(genericArgs: openArray[Value],
                         args: openArray[Value]): seq[Value] =
  ## Add explicitly represented generic arguments (type and static value
  ## indices) before the ordinary runtime values.
  result = newSeqOfCap[Value](genericArgs.len + args.len)
  for arg in genericArgs:
    result.add(arg)
  for arg in args:
    result.add(arg)

proc hostIntUnary*(implementation: proc(x: int): int): Value =
  ## Adapt a Nim Int -> Int procedure to a runtime postulate value. Nim
  ## checks the adapter's concrete signature; the implementation's behavior
  ## remains trusted relative to the Eponym postulate.
  vHostFunc(proc(value: Value): Value =
    intToValue(implementation(valueToInt(value))))

proc hostIntToNat*(implementation: proc(x: int): int,
                   globals: Globals): Value =
  ## Adapt a Nim `proc(int): int` to a checked `Int -> Nat` postulate.
  ## The imported Nat constructors are used to create the Value-level result;
  ## negative results are rejected by `natToValue` at this boundary.
  vHostFunc(proc(value: Value): Value =
    natToValue(implementation(valueToInt(value)), globals))

proc intToNatHost*(value: int): int =
  ## Default trusted adapter for `lib/int_to_nat.ep`.
  if value < 0:
    raise newException(ValueError, "cannot convert negative Int to Nat")
  value

proc hostOpaqueUnary*[T](implementation: proc(x: T): T): Value =
  ## Adapt an opaque Nim T -> T procedure. Eponym passes the value through
  ## without inspecting it; the callback and its adapter define its meaning.
  vHostFunc(proc(value: Value): Value =
    toHostValue(implementation(valueToHost[T](value))))

proc hostOpaqueIndexedNullary*[T](indexArity: int,
                                  implementation: proc(): T): Value =
  ## Adapt an opaque host constructor whose only Eponym arguments are static
  ## indices. The Value tier still applies those binders, so consume and
  ## ignore them before returning the index-independent host value.
  if indexArity <= 0:
    return toHostValue(implementation())
  vHostFunc(proc(index: Value): Value =
    hostOpaqueIndexedNullary[T](indexArity - 1, implementation))

proc hostOpaqueMapUnary*[A, B](implementation: proc(x: A): B): Value =
  ## Adapt a unary Nim callback between distinct opaque Eponym mappings.
  vHostFunc(proc(value: Value): Value =
    toHostValue(implementation(valueToHost[A](value))))

proc hostOpaqueBinary*[A, B, C](implementation: proc(x: A, y: B): C): Value =
  ## Adapt a two-argument Nim procedure to a curried Eponym runtime function.
  ## Values remain opaque and concrete Nim types are enforced when unboxing.
  vHostFunc(proc(first: Value): Value =
    vHostFunc(proc(second: Value): Value =
      toHostValue(implementation(valueToHost[A](first),
                                 valueToHost[B](second)))))

proc hostOpaqueTernary*[A, B, C, D](
    implementation: proc(x: A, y: B, z: C): D): Value =
  ## Adapt a three-argument Nim procedure to a curried Eponym runtime function.
  vHostFunc(proc(first: Value): Value =
    vHostFunc(proc(second: Value): Value =
      vHostFunc(proc(third: Value): Value =
        toHostValue(implementation(valueToHost[A](first),
          valueToHost[B](second), valueToHost[C](third))))))

proc hostOpaqueQuaternary*[A, B, C, D, E](
    implementation: proc(w: A, x: B, y: C, z: D): E): Value =
  ## Adapt four typed Nim arguments to a curried Eponym runtime function.
  vHostFunc(proc(first: Value): Value =
    vHostFunc(proc(second: Value): Value =
      vHostFunc(proc(third: Value): Value =
        vHostFunc(proc(fourth: Value): Value =
          toHostValue(implementation(valueToHost[A](first),
            valueToHost[B](second), valueToHost[C](third),
            valueToHost[D](fourth)))))))

proc hostOpaqueQuinary*[A, B, C, D, E, F](
    implementation: proc(v: A, w: B, x: C, y: D, z: E): F): Value =
  ## Adapt five typed Nim arguments to a curried Eponym runtime function.
  vHostFunc(proc(first: Value): Value =
    vHostFunc(proc(second: Value): Value =
      vHostFunc(proc(third: Value): Value =
        vHostFunc(proc(fourth: Value): Value =
          vHostFunc(proc(fifth: Value): Value =
            toHostValue(implementation(valueToHost[A](first),
              valueToHost[B](second), valueToHost[C](third),
              valueToHost[D](fourth), valueToHost[E](fifth))))))))

proc natToValue*(n: int): Value = vNatLit(n)

proc checkedNatSucc*(n: int): int =
  ## Successor for the Phase 2 `Nat -> int` representation. Do not rely on
  ## Nim's compiler overflow switch: a mathematical Nat above high(int) must
  ## fail consistently even when a client builds with overflow checks off.
  if n < 0:
    raise newException(ValueError, "runtime Nat cannot be negative")
  if n == high(int):
    raise newException(ValueError, "runtime Nat does not fit Nim int")
  n + 1

proc validateRuntimeNatPayload*(n: int) =
  ## Direct representation of a checked Nat uses Nim int. Revalidate its
  ## domain at the external RuntimeIndexedFamily boundary because a host
  ## value can be mutated after a generated constructor created it.
  if n < 0:
    raise newException(ValueError, "runtime Nat cannot be negative")

proc validateRuntimeBoolIntPayload*(value: int) =
  ## The compatibility representation for Bool-as-int uses 0/1 only.
  if value notin [0, 1]:
    raise newException(ValueError,
      "runtime Bool integer payload must be 0 or 1")

proc runtimeBoolIndexValue*(value: int): int =
  ## The Bool family index carrier (#867): canonical 0/1 only, so a
  ## noncanonical Bool-as-int value cannot become a node index.
  validateRuntimeBoolIntPayload(value)
  value

proc canonicalNatConstructorIds(globals: Globals):
    tuple[zeroId, sucId: int, valid: bool] =
  if "Nat" notin globals or "zero" notin globals or "suc" notin globals:
    return
  let natType = globals["Nat"]
  let zero = globals["zero"]
  let suc = globals["suc"]
  if natType.tm.isNil or natType.tm.kind != tR or zero.tm.isNil or
      suc.tm.isNil or not zero.isDataConstructor or
      not suc.isDataConstructor or zero.ty.isNil or suc.ty.isNil or
      zero.ty.kind != tR or zero.ty.refId != natType.tm.refId or
      suc.ty.kind != tPi or suc.ty.dom.kind != tR or
      suc.ty.dom.refId != natType.tm.refId or
      suc.ty.scope.bdy.kind != tR or
      suc.ty.scope.bdy.refId != natType.tm.refId:
    return
  (zero.tm.refId, suc.tm.refId, true)

proc natToValue*(n: int, globals: Globals): Value =
  ## Prefer checked zero/suc constructors when available so Eponym definitions
  ## that eliminate Nat values can compute; retain literals for opaque Nat.
  if n < 0:
    raise newException(ValueError, "Nat cannot be negative")
  let constructors = canonicalNatConstructorIds(globals)
  if not constructors.valid:
    return natToValue(n)
  result = eval(globals["zero"].tm, @[])
  for _ in 0 ..< n:
    result = callRuntimeValue(eval(globals["suc"].tm, @[]), @[result])

proc valueToNat*(v: Value): int =
  ## Convert a primitive Eponym Nat value to a Nim int.
  if v.whnf.kind == wNatLit:
    return v.whnf.natLitVal
  raise newException(ValueError, "value is not a canonical Nat literal")

proc valueToNat*(v: Value, globals: Globals): int =
  ## Decode either a canonical Nat literal or its checked zero/suc constructor
  ## representation using the constructor identities from the same module.
  if v.whnfKind == wNatLit:
    return v.whnfNatLitVal
  let constructors = canonicalNatConstructorIds(globals)
  if not constructors.valid:
    raise newException(ValueError, "runtime Nat constructors are unavailable")
  var current = v
  while true:
    case current.whnfKind
    of wNatLit:
      if current.whnfNatLitVal > high(int) - result:
        raise newException(ValueError, "runtime Nat does not fit Nim int")
      result += current.whnfNatLitVal
      return
    of wRef:
      let id = current.whnfRefId
      if id == constructors.zeroId:
        if current.whnfSpineLen != 0:
          raise newException(ValueError, "runtime value is not a Nat")
        return
      if id != constructors.sucId or current.whnfSpineLen != 1 or
          current.whnfSpineKind(0) != eApp:
        raise newException(ValueError, "runtime value is not a Nat")
      if result == high(int):
        raise newException(ValueError, "runtime Nat does not fit Nim int")
      inc result
      current = current.whnfSpineArg(0)
    else:
      raise newException(ValueError, "runtime value is not a Nat")

proc runtimeValueDebugString*(value: RuntimeValue,
                              globals: RuntimeGlobals): string =
  ## Render a checked runtime value for an explicitly bound debug postulate.
  ## Opaque Nim objects are identified by their mapped Nim type, without
  ## exposing their payload.
  if value.isNil:
    return "<nil runtime value>"
  if value.whnf.isNil:
    return "<runtime value without a weak-head form>"
  if value.whnf.kind == wHost:
    return "<opaque Nim " & value.whnf.hostTypeName & ">"
  var refNames = initTable[int, string]()
  for name, entry in globals:
    if not entry.tm.isNil and entry.tm.kind == tR:
      refNames[entry.tm.refId] = name
  if value.syn.isNil:
    return "<runtime value without syntax>"
  prettyTerm(value.syn, @[], refNames)

proc debugEchoRuntimeValue*(args: seq[RuntimeValue],
                            globals: RuntimeGlobals): RuntimeValue =
  ## Runtime adapter for the generic `debugEcho` postulate in `lib/debug.ep`.
  ## Its first argument is the explicit Eponym type parameter, followed by
  ## the value to display. The debug operation returns that value unchanged.
  if args.len != 2:
    raise newException(ValueError,
      "debugEcho runtime adapter expects a type and a value")
  echo runtimeValueDebugString(args[1], globals)
  args[1]

proc hostOpaqueNatUnary*[T](implementation: proc(x: T): int): Value =
  ## Adapt an opaque Nim argument and primitive Nat result to a unary Eponym
  ## runtime function.
  vHostFunc(proc(value: Value): Value =
    natToValue(implementation(valueToHost[T](value))))

proc hostNatOpaqueBinary*[T](implementation: proc(n: int, x: T): T): Value =
  ## Adapt primitive Nat and opaque Nim arguments to a curried Eponym function.
  vHostFunc(proc(natValue: Value): Value =
    vHostFunc(proc(opaqueValue: Value): Value =
      toHostValue(implementation(valueToNat(natValue),
                                 valueToHost[T](opaqueValue)))))

proc hostNatOpaqueBinary*[T](globals: Globals,
    implementation: proc(n: int, x: T): T): Value =
  ## Decode constructor-based Nat values using the bound module's constructors.
  vHostFunc(proc(natValue: Value): Value =
    vHostFunc(proc(opaqueValue: Value): Value =
      toHostValue(implementation(valueToNat(natValue, globals),
                                 valueToHost[T](opaqueValue)))))

proc hostNatOpaqueMapBinary*[A, B](
    implementation: proc(n: int, x: A): B): Value =
  ## Adapt a Nat and opaque argument to a potentially different opaque result.
  vHostFunc(proc(natValue: Value): Value =
    vHostFunc(proc(opaqueValue: Value): Value =
      toHostValue(implementation(valueToNat(natValue),
                                 valueToHost[A](opaqueValue)))))

proc hostNatOpaqueMapBinary*[A, B](globals: Globals,
    implementation: proc(n: int, x: A): B): Value =
  ## Decode constructor-based Nat arguments using the bound module's
  ## constructors.
  vHostFunc(proc(natValue: Value): Value =
    vHostFunc(proc(opaqueValue: Value): Value =
      toHostValue(implementation(valueToNat(natValue, globals),
                                 valueToHost[A](opaqueValue)))))

proc hostValueNary*(arity: int,
                    implementation: proc(args: seq[Value],
                                         globals: Globals): Value,
                    globals: Globals): Value =
  ## Explicit raw-Value escape hatch. Eponym checks callers against the full
  ## postulate, while the host adapter owns conversion and semantics.
  if arity < 1:
    raise newException(ValueError, "raw Value adapter arity must be positive")
  proc curry(args: seq[Value]): Value =
    if args.len == arity:
      return implementation(args, globals)
    vHostFunc(proc(arg: Value): Value = curry(args & @[arg]))
  curry(@[])

proc callRuntimeValue*(fn: Value, args: openArray[Value]): Value =
  ## Apply a checked runtime callback. A wLam retains the binding environment
  ## from its definition, including block-local postulate adapters.
  result = fn
  for arg in args:
    result = vAppWithBindings(result, arg, initRuntimeBindings())

proc callDefValueWithBindings*(d: ElabDef, args: openArray[Value],
                               bindings: RuntimeBindings): Value =
  ## Evaluate the runtime form of a checked definition with explicit host
  ## postulate bindings. Raw `evalWithBindings` remains available for tools
  ## that intentionally evaluate the unerased core term.
  let t = eraseQ0Arguments(d.tmTm)
  var fn = evalWithBindings(t, @[], bindings)
  for arg in args:
    fn = vAppWithBindings(fn, arg, bindings)
  fn

proc callDefValueWithBindings*(d: ElabDef, args: openArray[Value],
                               bindings: RuntimeBindings,
                               globals: Globals): Value =
  ## Binding-aware call with a named diagnostic when an unbound postulate
  ## leaves the result stuck at a neutral reference. A postulate that IS
  ## bound — even deliberately to a neutral value, as the #329 differential
  ## harness does — legitimately leaves a neutral-headed result, so the
  ## diagnostic only fires when the result's head is absent from `bindings`.
  result = callDefValueWithBindings(d, args, bindings)
  let refId = runtimeReferenceId(result)
  if refId >= 0 and refId notin bindings:
    for name, entry in globals.pairs:
      if not entry.tm.isNil and entry.tm.kind == tR and
          not entry.tm.refIsDefn and entry.tm.refId == refId and
          not entry.isDataConstructor:
        raise newException(ValueError,
          "unbound runtime postulate '" & name & "' while evaluating '" &
          d.name & "'")

proc callDefValue*(d: ElabDef, args: openArray[Value]): Value =
  ## Evaluate an elaborated definition with values from the ETT runtime.
  callDefValueWithBindings(d, args, initTable[int, Value]())

proc callValueFunc*(src: string, name: string,
                    args: openArray[Value]): Value =
  ## Low-level runtime entry point over ETT values.
  callDefValueWithBindings(findDef(getDefs(src), name), args,
                           initRuntimeBindings(), getGlobals(src))

proc defnValue*(baseDir, src: string, refId: int,
                bindings: RuntimeBindings): Value =
  ## Issue #329: interpreter-faithful value for a `tR` reference to a
  ## definition with no compiled proc in this block (an imported def, a
  ## synthetic def such as a record projection, or a block-local def outside
  ## the compilable fragment). Mirrors `evalWhnf`'s `tR`/defn case, resolving
  ## the definition by refId in the runtime globals: unlike the name-based
  ## `findDef`, this also resolves synthetic definitions that never appear
  ## in `allDefs` (e.g. `Pt.x`). Callers apply arguments themselves.
  if refId in bindings:
    let r = Term(kind: tR, refId: refId, refTyp: nil, refIsDefn: true,
                 refVal: nil)
    return Value(syn: r, whnf: bindings[refId].whnf)
  let g = getGlobalsDir(baseDir, src)
  for _, e in g.pairs:
    if e.tm != nil and e.tm.kind == tR and e.tm.refId == refId:
      let t = e.tm
      if not t.refIsDefn:
        return neutralRefValue(t, refId)
      if t.refVal.isNil:
        raise newException(ValueError,
          "codegen: no cached value for definition refId " & $refId)
      if bindings.len > 0 and t.refVal.whnf.kind != wRed:
        return evalWithBindings(eraseQ0Arguments(t.refVal.syn), @[], bindings)
      return t.refVal
  raise newException(ValueError,
    "codegen: unknown definition refId " & $refId & " in " & src)

proc callValueFuncDir*(baseDir, src: string, name: string,
                       args: openArray[Value]): Value =
  ## Directory-aware low-level runtime entry point over ETT values.
  callDefValueWithBindings(findDef(getDefsDir(baseDir, src), name), args,
                           initRuntimeBindings(), getGlobalsDir(baseDir, src))

proc callValueFuncDir*(baseDir, src: string, name: string,
                       args: openArray[Value],
                       bindings: RuntimeBindings): Value =
  ## Directory-aware Value call with block-local host postulate bindings.
  callDefValueWithBindings(findDef(getDefsDir(baseDir, src), name), args,
                           bindings, getGlobalsDir(baseDir, src))

proc callDefInt(d: ElabDef, args: seq[int]): int =
  ## Compatibility bridge for `Int -> ... -> Int` generated wrappers.
  let values = args.mapIt(intToValue(it))
  valueToInt(callDefValue(d, values))

proc callIntFunc*(src: string, name: string, args: seq[int]): int =
  ## Call an elaborated `def` of type `Int -> ... -> Int`.
  let defs = getDefs(src)
  let d = findDef(defs, name)
  let values = args.mapIt(intToValue(it))
  valueToInt(callDefValueWithBindings(d, values, initRuntimeBindings(),
                                      getGlobals(src)))

proc callIntFuncDir*(baseDir, src: string, name: string,
                     args: seq[int]): int =
  ## Issue #131: like callIntFunc, but `src` may contain `import`
  ## declarations resolved relative to `baseDir`.
  let defs = getDefsDir(baseDir, src)
  let d = findDef(defs, name)
  let values = args.mapIt(intToValue(it))
  valueToInt(callDefValueWithBindings(d, values, initRuntimeBindings(),
                                     getGlobalsDir(baseDir, src)))

proc callIntFuncDir*(baseDir, src: string, name: string,
                     args: seq[int], bindings: RuntimeBindings): int =
  ## Directory-aware integer wrapper with explicit host postulate bindings.
  let defs = getDefsDir(baseDir, src)
  let d = findDef(defs, name)
  let values = args.mapIt(intToValue(it))
  valueToInt(callDefValueWithBindings(d, values, bindings,
                                     getGlobalsDir(baseDir, src)))

