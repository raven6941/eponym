# Release notes

## Unreleased

- Macro VM budget headroom (#581). QTT erasure now processes a
  whole application spine at once, threading the function type
  through the arguments, instead of inferring the type of every
  prefix application and re-checking each earlier argument at
  every step. Erasure runs over every definition body during
  runtime-closure classification and again at emission, so the
  quadratic re-checking was a material share of large blocks'
  compile-time cost: the logistic_lbfgs block's Nim VM
  iteration requirement drops from ~8.0M to ~5.2M under the
  10M default limit, with no change to erased terms. Evidence:
  `tests/test_erasure.nim`, `tests/test_logistic_lbfgs.nim`.

- Nested Vec deep copies removed (#581 Gate 4). The typed
  wrapper now mirrors the direct entry's `sink` formal for an
  unadapted `seq` argument, so a temporary nested Vec moves
  through both entries instead of deep-copying (outer plus one
  per inner seq) at the wrapper; an lvalue still copies exactly
  once, matching a plain Nim identity proc. A read-only nested
  fold or `optionElim` binds each seq-carrying element with a
  `{.cursor.}` let instead of copying the inner buffer per
  step, under the same conservative ownership analysis that
  decides `sink` formals; an escaping, stored, or captured
  element keeps the owning copy. Measured: nested identity over
  a temporary 22 -> 11 allocations at m = 10 (construction
  included, matching plain `sink` identity), nested read-only
  scan m -> 0.

- Bool typed-wrapper conversion closure eliminated for scalar
  invoke-only callbacks (#581 Gate 4). A `Bool -> Bool`
  callback argument under the Bool-as-int mapping crossed the
  typed wrapper behind a conversion closure, allocating one
  environment per crossing; codegen now emits a private
  surface-callback entry taking the callback at its surface
  spelling with leaf conversions (and Nat-result validation)
  inlined at invoke sites, and the wrapper passes the host
  callback through unwrapped. Measured: `applyBool` typed
  1 -> 0 allocations per crossing, roughly plain cost. An
  escaping or passed-on callback keeps its closure. The
  `Vec[Bool]` typed rebuilds stay one allocation per
  direction: that is the `seq[bool]`/`seq[int]` carrier
  conversion itself, with no redundant copy.

- Callback adapter allocations reduced (#581 Gate 4). When the
  checked body only invokes a host callback and it never
  escapes, the direct entry inlines the invocation adapter's
  validation at each call site instead of allocating a closure
  environment per crossing; an unused callback drops its
  adapter, and an escaping callback keeps its validating
  closure. The validation-only checked argument is a
  `{.cursor.}` let, so a seq argument is no longer copied per
  invocation. Measured allocation counts per crossing:
  `Nat -> Nat` callback 1 -> 0, Bool typed 2 -> 1 (the typed
  wrapper's conversion closure), Vec-domain callback 3 -> 1
  (the `sink` copy protecting the caller's buffer).

- Read-only Vec/List arguments borrow at the boundary (#581
  Gate 4). A quantity-1 `seq` parameter whose generated body
  only reads the buffer (eliminator fold, length/index reads,
  validation scan) no longer takes the buffer `sink`: the
  formal is a plain `seq` and the fold scrutinee binding is a
  `{.cursor.}` let, so a read-only Vec crossing allocates and
  copies nothing instead of copying the buffer once at entry.
  Bodies that need ownership (returning or storing the buffer,
  passing it to a callee, mutable chain lift, closure capture,
  concatenation, host calls) keep the `sink` formal and the
  wrapper-boundary ownership rule unchanged.

- Vec length plans can now retain a runtime callback binder with a fully
  applied, explicit Nat-only telescope, including curried forms such as
  `Vec[Bool, f n m]` for `f: Nat -> Nat -> Nat`. Typed and direct boundaries
  evaluate the checked index through the same recorded plan; callback
  adapters validate Nat inputs/results and the direct Vec entry remains the
  single length-check authority. Unsupported callback domains/results stay
  outside this bounded form. See `tests/test_vec_callback_index_plan.nim`.

- Indexed-tree demonstration (#925) plus the generic
  clause-definition codegen gaps it exposed (#581): a generic
  clause definition over a parameterized indexed family whose
  motive result is a function of a rest argument
  (`Tree[A, n] -> (A -> B) -> Vec[B, n]`) now compiles standalone
  as one Nim generic proc. The indexed-family motive-result
  classification, the dependent-motive callback adapter, and the
  `vecElim` element-domain check now pad type-variable slots for
  the motive/method binders they classify under, local-binder
  padding counts from the definition body's runtime environment,
  and the Value tier applies an over-applied eliminator's extra
  spine arguments through the uniform fold instead of rejecting.
  The demo (`examples/indexed_tree/`) is a leaf-count-indexed tree
  library consumed by an ordinary Nim job-plan application, with
  adversarial boundary tests and recorded measurements.

- Higher-order payload fields admit (#581 Gate 3). A
  constructor field with a scalar (Nat/Bool/unit)
  telescope whose target is a wrapper's member parameter
  (`wFun (k : Nat -> A) : Wrap A` at
  `Tree tWrap (n) (p : Wrap (Tree n))`, only directly over
  the leaf), a scalar (`h : Nat -> Nat`, `h : Nat -> Bool` on
  the native bool carrier), or another declared
  unparameterized family
  (`g : Nat -> Fam (suc zero)`, declared
  `runtimeIndexedFamily` before the containing family) now
  elaborates and compiles under strict codegen, inside the
  wrapper (including under recursive and
  recursive-container wrapper fields) and in a plain
  family. The fold presents each stored closure as a
  validating closure: the member closure's produced node
  checks family and index per invocation through both the
  induction-hypothesis package and direct application in
  the method, the scalar closure's arguments and result
  check their canonical domains per invocation (including
  escaping closures), and the external closure's produced
  node validates through the target family's own walk at
  the descriptor index. A nil stored closure rejects at
  the typed and direct boundaries; forged wrong-index and
  negative-result closures reject at the typed and direct
  fold entries. A standalone `wrapElim` presents the
  member closure without produced-node validation (no
  expected leaf index there). The Value codec fails closed
  for such a field, as for a higher-order field. A
  container-of-higher-order field inside the wrapper
  (`Option (Nat -> A)`), a recursive higher-order field
  (`Nat -> Wrap A`), a member parameter in a Pi domain, an
  other-parameter target, a member-HO wrapper above a
  container layer, a parameterized external target, a
  compound telescope for a non-recursive target, an erased
  higher-order field, and a parameter/scalar/external
  higher-order field in a mutual group fail closed by
  name. Evidence:
  `tests/test_indexed_family_ho_scalar_external_payloads.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_ho_payloads.nim`,
  `tests/test_clause_wrapper_ho_payloads.nim`, error
  fixtures in `tests/test_embedded_error_path.nim`.

- Container-of-other-family payload fields admit (#581
  Gate 3). A constructor field that is a container of
  another indexed family -- `Option (Fam (suc zero))`,
  `List (Fam zero)`, `Vec (Fam k) (suc zero)` and
  `Vec (Fam (suc zero)) m` (element index and length from
  earlier fields), `Sig(m: Nat, Fam m)`,
  `Sig(q: Fam (suc zero), Nat)`, and deep
  `Option (List (Fam (suc zero)))` /
  `Option (Vec (Fam (suc zero)) (suc zero))` /
  `Option (Sig(m: Nat, Fam m))` forms -- now elaborates
  and compiles under strict codegen in a nested-inductive
  wrapper and in a plain family, when the target family is
  declared `runtimeIndexedFamily` before the containing
  family. Elements validate through the target family's
  own walk at the descriptor element index at typed and
  direct boundaries, the standalone wrapper boundary, and
  in folds (no induction hypothesis for the external
  container) and clause definitions; forged wrong-index
  elements, Option counts above one, and wrong Vec lengths
  reject. The Value codec fails closed for such a field,
  as for a higher-order field. A parameterized container
  target, a container of a higher-order leaf returning
  another family, a wrapper layer over another family, a
  mutual-group container target, and a target declared
  after the containing family fail closed by name.
  Evidence:
  `tests/test_indexed_family_nested_inductive_wrapper_external_containers.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_external_containers_fold.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_external_containers_clause.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_external_vec.nim`,
  `tests/test_indexed_family_plain_external_containers.nim`,
  error fixtures in `tests/test_embedded_error_path.nim`.

- Dependent-Sigma member Vec wrapper fields admit (#581
  Gate 3). A nested-inductive wrapper constructor field
  `Sig(m: Nat, Vec A m)` -- and the recursive
  `Sig(m: Nat, Vec (Wrap A) m)`, deep
  `Option (Sig(m: Nat, Vec A m))`, and multi-Sigma
  `Sig(m: Nat, Sig(k: Nat, Vec A (add m k)))` forms -- now
  elaborates and compiles under strict codegen. Boundary
  validation checks each Vec length against its own Sigma
  binder (never an enclosing Sigma binder) and walks leaves
  at the descriptor expected index, at typed and direct
  Tree boundaries, the standalone Wrap boundary, and in
  folds and clause definitions; forged lengths and
  wrong-index leaves reject. A plain dependent-Sigma
  payload with no member leaf (`Sig(m: Nat, Vec Nat m)`)
  still fails closed by name. Evidence:
  `tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold_deep.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_clause.nim`.

- Erased/implicit wrapper fields admit (#581 Gate 3).
  A nested-inductive wrapper (and, generally, a plain
  indexed family or mutual group) may declare erased
  payload fields (`(0 h : Eq[Nat, zero, zero])`,
  `(0 k : Nat)`, `(0 o : Option Nat)`) and implicit
  fields (`{m : Nat}`, `{x : A}`, `{w : Wrap A}`,
  `{x : Option A}`, `{m : Nat} (v : Vec Nat m)`).
  Erased fields are dropped from the carrier and bind a
  dummy in the fold under a quantity-0 method binder;
  implicit fields are stored and validated exactly like
  explicit ones, so wrong-index implicit member/container
  leaves reject at typed and direct boundaries. Folds and
  clause definitions compute through both. Erased
  member/recursive/container/higher-order fields and any
  index or dimension mentioning an erased field fail
  closed by name. Evidence:
  `tests/test_indexed_family_nested_inductive_wrapper_erased_implicit.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_erased_implicit_fold.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_erased_implicit_clause.nim`,
  `tests/test_indexed_family_erased_implicit_fields.nim`.

- Multi-parameter nested-inductive wrappers admit (#581
  Gate 3). A wrapper datatype with several Univ parameters
  (`WrapM (TreeM n) Nat`, `WrapM Bool (TreeS n)`,
  `Wrap3 Bool (Tree3 n) (List Nat)`) now elaborates and
  compiles under strict codegen when exactly one parameter
  position is instantiated by the member occurrence and the
  others by structural payload types (Nat/Bool/unit leaves
  through Option/List/Vec/Sigma layers, mentioning no
  binder). The chain encoding records the member position
  and the payload parameter instantiations, so boundary
  validation walks member fields at the descriptor expected
  index and payload-parameter fields against their
  instantiation; wrong-index leaves and forged
  payload-parameter values reject at typed and direct
  boundaries, and folds compute through the wrapper
  eliminator over existential packages. Two member
  parameters and non-structural payload instantiations fail
  closed by name. Evidence:
  `tests/test_indexed_family_nested_inductive_wrapper_multi_param.nim`.

- Wrapper parameter container positions admit (#581 Gate 3).
  A nested-inductive wrapper whose constructor fields put the
  parameter or a uniform recursive occurrence under
  Option/List/Vec/Sigma layers (`Option A`, `List A`,
  `Vec A m` with the length mentioning an earlier field,
  `Sig(m: Nat, A)`, deep `Option (List A)`, `Option (Wrap A)`,
  `Vec (Wrap A) m`) now elaborates and compiles under strict
  codegen for single families and mutual groups. Boundary
  validation walks member-container leaves at the descriptor
  expected index (Vec lengths check against the wrapper
  node's stored scalar arguments) and recursive-container
  wrapper nodes recursively in erased container storage; the
  induction hypothesis maps member elements to existential
  packages and recursive containers through the wrapper map,
  so folds compute through such fields and wrong-index leaves
  reject at typed and direct boundaries. A parameter in a Pi
  domain or codomain inside the wrapper and a higher-order
  payload still fail closed by name
  (container-of-other-family payloads admit as of the entry
  above).
  Evidence:
  `tests/test_indexed_family_nested_inductive_wrapper_containers.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_vec_containers.nim`, `test_indexed_family_nested_inductive_wrapper_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_vec_containers_fold.nim`, `test_indexed_family_nested_inductive_wrapper_containers_mutual.nim`.

- Clause recursion through nested container element patterns
  admits (#581 Gate 3). A clause matching `tOpt(m, some(t))` or
  `tList(m, cons(t, ts))` (deeper tail patterns included) now
  recurses on the element through the container field's package
  induction hypothesis: the nested split scrutinizes the
  package IH (`Option`/`List` of `Sig(q: Tree m, C m q)`), the
  element variable denotes the package's first projection, and
  the recursive call becomes its second projection. Rest
  arguments, joint mutual clause defs, and standalone `.ep`
  defs compose; a wrong-index node produced inside the element
  rejects at the typed and direct boundaries. Embedded nested
  container patterns spell `some(t)` / `cons(t, ts)` / `nil`
  exactly as in `.ep` source. A constructor pattern on the
  element matches, but recursion on that element's subterms
  rejects by name; other nested-pattern recursive calls
  (`clause([suc(suc(n))], f(n))`), which previously miscompiled
  through the nested match's induction hypothesis, now reject
  by name as well. Evidence:
  `tests/test_clause_container_element_patterns.nim`.

- Payload-index named rejections admit (#581 Gate 3). A seq
  eliminator step mentioning the tail value in payload
  position (`add (length Nat tl) ih`), a compound container
  scrutinee built from payload fields
  (`listElim ... (cons Nat 1 xs)`, `... (append Nat xs ys)`),
  a built-in container constructor application as the payload
  argument (`length Nat (cons Nat 1 xs)`), and a non-Nat/Bool
  element mentioned as a payload (`length Nat x` for
  `x : List Nat`) now admit in descriptor constructor indices
  and signature-side eliminator indices: descriptor evaluation
  materializes the tail/element carrier in the fold lowering
  and builds constructor carriers over the stored fields at
  construction, typed/direct validation, eliminator matching,
  and the Value codec, with wrong-index rejection at every
  boundary. A lambda scrutinee and a user-datatype constructor
  payload remain fail-closed by name. Evidence:
  `tests/test_indexed_family_payload_ctor_indices.nim`,
  `tests/test_indexed_family_elim_rejects.sh`.

- Imported generic equality elimination admits standalone
  (#581 Gate 3). An imported generic helper whose body
  eliminates an equality over its type parameter now emits
  one Nim generic proc at the direct entry, exactly as a
  block-local definition does; checked call sites still
  specialize, dependent motive results compose, and a
  wrong-length Vec rejects at the direct entry. The earlier
  imported exclusion was a macro-budget workaround for large
  blocks: the classify probe verdict is now recorded for
  emission instead of probing twice, an imported inline
  generic's dead private body entry is no longer compiled,
  and an imported eqElim helper whose erased body calls a
  generic helper with no standalone lowering (lib/vec.ep's
  `vzipWith` through `vzipWithAny`) keeps call-site
  specialization without a doomed probe. The logistic_lbfgs
  block's Nim VM iteration requirement stays in its previous
  9.5-9.8M bracket under the 10M default limit. Evidence:
  `tests/test_generic_eqelim.nim`,
  `tests/test_logistic_lbfgs.nim`.

- Body-only type parameter admits standalone (#581 Gate 3). A
  generic definition whose type parameter is mentioned only in
  the body (`ghide[A, B](x: A): A` with `none[B]()` discarded)
  now compiles standalone as one Nim generic proc instead of
  failing closed by name; instantiation is explicit
  (`ghide[int, string](x)`), the typed wrapper passing its own
  parameters explicitly. Phantom parameters still drop from
  the direct proc, a static bracket length composes, checked
  callers still specialize, and an index descriptor that
  cannot instantiate the parameter fails closed by name.
  Evidence: `tests/test_generic_body_only_type_param.nim`.

- Compound higher-order telescope domains admit (#581 Gate 3).
  A higher-order occurrence's telescope binders may be List, Vec
  (literal, constructor-argument, Sigma-dependent, and
  multi-binder dependent lengths), Option, Sigma, function,
  record, mapped datatype, and family-parameter domains, not
  only Nat/Bool -- for single families, mutual groups,
  parameterized families, and container-of-higher-order leaves.
  Invocation validates the argument's scalar leaves and Vec
  lengths; a dependent child index may read a compound binder
  through a defined function (`length xs`); a wrong-index node
  produced by the field rejects at typed, direct, clause, and
  callback boundaries. Evidence:
  `tests/test_indexed_family_ho_tele_domains.nim`.

- Explicit-index clause spelling admits (#581 Gate 3).
  `Pi(n: Nat, Tree[n] -> Nat)` with wildcard/variable patterns
  on the index binder lowers exactly like the implicit-index
  form -- the data argument is the scrutinee and the index or
  parameter binders are an explicit prefix recursive calls
  carry -- for single and joint mutual clause defs and
  standalone `.ep` defs, including explicit parameter prefixes
  (`Pi(A: Univ, Pi(n: Nat, PTree A n -> Nat))`). Previously the
  index was taken as the scrutinee and codegen rejected the
  resulting eliminator over-application. A wrong-index node
  produced by a higher-order field rejects at typed and direct
  boundaries. Evidence: `tests/test_clause_explicit_index.nim`.

- Generic group fold admits (#581 Gate 3). A generic
  Univ-parameter joint/mutual definition over a parameterized
  mutual group -- clause form or eliminator form, imported or
  block-local -- compiles standalone as one Nim generic proc
  per member under strict codegen, including motive results
  mentioning the parameter (rest argument `A -> A`, dependent
  `Vec[A, n]`) and container-of-higher-order fields. A
  wrong-index node produced by a higher-order field rejects at
  typed and direct boundaries. This also fixes the
  higher-order induction-hypothesis closure ABI when the motive
  result is function-valued (rest arguments threading through a
  higher-order field), which previously emitted ill-typed Nim
  even at a concrete instantiation. Evidence:
  `tests/test_generic_group_fold.nim`.

- Joint mutual clause compilation admits (#581 Gate 3). A
  `mutual` block with exactly one clause def per member of a
  mutual data group compiles jointly through the group
  eliminator under strict codegen: each member's motive is its
  def's clause motive (index-dependent motives, rest arguments,
  and identically instantiated shared parameters included),
  methods come from every member's clauses, and cross-family
  recursive calls -- direct field, higher-order application
  (`g (k a...)`), Sigma projection (`g (snd s)`), container
  package -- rewrite to the target member's induction
  hypothesis. A wrong-index node produced by a higher-order
  field rejects at typed and direct boundaries. A lone clause
  def over one member, incomplete or duplicated member
  coverage, and nested pattern splits over a mutual-group
  family reject by name. Evidence:
  `tests/test_clause_mutual_joint.nim`.

- Clause-style definitions over higher-order/container/wrapper
  datatypes admit (#581 Gate 3). A `def` clause definition over
  a single indexed family whose constructors carry
  higher-order (`Nat -> Tree n`), container
  (`Option`/`List`/`Sigma` of a member), or nested-inductive
  wrapper (`Wrap (Tree n)`) recursive fields compiles through
  the eliminator under strict codegen: method induction
  hypotheses take the eliminator's IH types at the clause
  motive, recursive calls `f (k a...)` and `f (snd s)` rewrite
  to IH applications, and a wrong-index produced node rejects
  at typed and direct boundaries. A lone clause definition
  over a mutual-group family rejects by name instead of a
  conversion error. Evidence:
  `tests/test_clause_ho_container_occurrences.nim`.

- Indirect (alias) occurrences of indexed family members admit
  (#581 Gate 3). A constructor field headed by a defined type
  alias -- parameterized (`OptOf (Tree n)`), higher-order
  (`FromNat (Tree n)`), identity, chained, imported, or nested
  in a container -- unfolds at data-declaration time to the
  direct/container/higher-order occurrence it denotes, for
  single families and mutual groups, with wrong-index
  rejection at typed and direct boundaries. A negative alias
  rejects as not strictly positive.
  Evidence: `tests/test_indexed_family_indirect_occurrences.nim`.

- Nested-inductive user datatype occurrences admit (#581
  Gate 3). A constructor field `Wrap (Tree n)` where `Wrap`
  is a previously declared unindexed datatype with one Univ
  parameter -- member fields, uniform recursive fields, and
  payload fields (scalar, container, non-dependent Sigma,
  Vec/Mat, external family; validated in the boundary walk,
  forged payload fields reject at typed and direct
  boundaries) -- elaborates and compiles under
  strict codegen, at any chain position
  (`Option (Wrap (Tree n))`, `Wrap (Option (Tree n))`), for
  single families and mutual groups. The descriptor recurses
  through the wrapper constructors, boundary validation walks
  the wrapped member at the descriptor expected index
  (wrong-index leaves reject at typed and direct boundaries),
  and the induction hypothesis maps the wrapper over
  existential packages. The Value codec fails closed for
  such a field, as for a higher-order field. Evidence:
  `tests/test_indexed_family_nested_inductive_occurrences.nim`,
  `tests/test_indexed_family_nested_inductive_fold.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_payloads.nim`,
  `tests/test_indexed_family_nested_inductive_wrapper_mat_payload.nim`.

- Container-of-higher-order occurrences admit (#581 Gate 3).
  A constructor field `Option (Nat -> Tree n)` -- and
  `List`/`Vec`/`Sigma` of a higher-order leaf at arbitrary
  depth, with dependent telescope or Sigma indices, for
  single families, mutual groups, and parameterized groups --
  elaborates and compiles under strict codegen. The stored
  closure boxes type-erased inside the erased element
  sequence; the induction hypothesis packages each function
  with its telescope-indexed hypothesis, and the produced
  node is validated for family and index on every invocation
  through the method field or the IH, so a wrong-index or
  wrong-family produced node rejects. The Value codec fails
  closed, as for a direct higher-order field. Evidence:
  `tests/test_indexed_family_container_ho_occurrences.nim`.

- Vec/List tail view (#581 Gate 4 follow-up). `vecElim`/`listElim`
  cons bodies that inspect the tail only as an eliminator scrutinee
  now bind a zero-copy borrowed suffix window instead of slicing
  (copying) the suffix at every step, and pure head-only cons bodies
  compile to the outermost step alone: an adjacent-head fold goes
  from quadratic (2.42 ms at n=1600) to linear (6.6 us), and a
  nested tail fold loses its suffix-copy term. Tail uses needing
  the `seq` carrier still materialize. Evidence:
  `tests/test_vec_tail_view.nim`; costs in `docs/boundary-costs.md`.

- Gate 2 closure cross-product (#581). The independent bounded
  generator now crosses eight specimen shapes with identity,
  construction, projection, fold, callback, and helper-chain
  operations in plain, nested-container, Sigma, and record-field
  contexts at typed and direct boundaries, with invalid-leaf
  rejection in every context; imported helper chains compose
  List/Option and Vec library helpers across producer/consumer
  modules. With this, the Gate 2 exit criterion is met for the
  declared grammar; coverage matrix in
  `docs/runtime-fragment-contract.md`.
- Generic equality elimination admits standalone (#581 Gate 3).
  A block-local generic definition eliminating an equality over its type
  parameter (`transportA[A: Univ](x: A): A` via `eqElim`) previously
  kept call-site specialization and failed closed standalone; it now
  emits one Nim generic proc, the erased proof passing the base value
  through at the abstract carrier, including dependent motive results
  (`Vec[A, i]`) with boundary validation intact. Evidence:
  `test_generic_eqelim.nim`.

- Gate 2 closure generator broadened (#581). The independent
  bounded generator now also crosses runtime-length/static Vec,
  dependent Sigma/record/callable shapes, helper chains, checked
  closures, accumulator folds, and an indexed family with
  container/higher-order occurrences and an eliminator-computed
  index, with wrong-length/wrong-index rejection at typed and
  direct boundaries; it asserts no evaluator/Value symbols in
  the generated strict artifact and pins the array-Vec-into-seq-
  callback rejected-form diagnostic. Coverage matrix in
  `docs/runtime-fragment-contract.md`.
- Compound payload index arguments admit (#581 Gate 3
  plumbing). A constructor index whose defined-function callee
  takes a compound payload argument --
  `CFam (length Nat (append Nat xs ys))`, where no stored field
  holds the argument's value -- previously rejected at the
  `runtimeIndexedFamily` declaration; the descriptor now records
  a nested payload-result call and construction, typed and
  direct validation, eliminator matching, and the Value codec
  evaluate it through the callee's compiled representation proc
  over the stored carriers, so a wrong index rejects at every
  boundary. Nested compounds and scalar arguments inside the
  compound classify recursively; a constructor application
  (`length Nat (cons Nat 1 xs)`) and erased higher-order/
  container fields inside the compound still fail closed by
  name. Evidence:
  `test_indexed_family_compound_payload_indices.nim`.

- Deeper nested container occurrences admit at arbitrary depth
  (#581 Gate 3 plumbing). A constructor field built from
  `Option`/`List`/`Vec`/`Sigma` layers around an indexed-family
  member -- `Option (List (Pattern n))`,
  `List (Option (Pattern n))`, `Sig(m: Nat, Vec (Pattern m) m)`,
  `Option (Option (List (Pattern n)))` -- previously rejected
  beyond one container level, now admits at elaboration and at
  runtime for mutual groups and single families. Deeper layers
  store boxed inside the erased element sequence (a Sigma other
  component below the outermost layer must be Nat or Bool);
  construction extracts, read sites reconstruct, and the typed
  boundary, direct entry, eliminator fold, and Value codec walk
  every leaf at the descriptor expected index, so a wrong-index
  or wrong-family leaf rejects. The induction hypothesis
  packages each layer's element with its hypothesis
  recursively. Indirect and negative occurrences still fail
  closed by name. Evidence:
  `test_indexed_family_deep_containers.nim`.

- Imported generic descriptor propagation (#581 Gate 3 plumbing).
  A `runtimeIndexedFamily` or `runtimeIndexedFamilyGroup`
  declaration for an import-origin (including parameterized
  generic) family now propagates to later eponymBlocks in the
  same module importing the same source: the later block
  re-derives the descriptor from its own checked globals and
  payload mappings instead of rejecting the family as unmapped,
  so construction, the eliminator fold, generic instantiation,
  and wrong-index rejection at typed and direct boundaries
  compose without redeclaring. An explicit mapping in the later
  block wins over propagation. Evidence:
  `test_imported_generic_descriptor_propagation.nim`.

- Descriptor constructor eliminator indices admit (#581/#805
  Gate 3 plumbing). A constructor index computed by an
  eliminator fold over a constructor argument --
  `EFam (natElim ... n)`, `EFam (listElim ... xs)`,
  `optionElim`/`vecElim` over a stored payload field, `eqElim`
  base, Nat- or Bool-result, nested folds, defined calls inside
  a step -- previously rejected at the `runtimeIndexedFamily`
  declaration. The descriptor now records the fold and
  construction, typed and direct validation, eliminator
  matching, and the Value codec evaluate it through the shared
  index plan, so a wrong index rejects at every boundary.
  (Tail-value steps, compound scrutinees, and non-Nat/Bool
  element payload mentions admit in the payload-index slice
  above.) Evidence: `test_indexed_family_elim_indices.nim`.

- Eliminator index heads and dependent motives admit, literal
  child-index IH folds (#581/#805 Gate 3 plumbing). A Vec length
  or indexed-family index computed by `optionElim`/`listElim`/
  `vecElim` over a denoted container value, or by `eqElim` (whose
  value is its base branch), now admits in dependent
  Sigma/record/callable and signature-side family positions
  through the shared index plan, evaluated at typed and direct
  boundaries with wrong-length/wrong-index rejection. The motive
  is never evaluated, so a dependent or defined `natElim` motive
  admits exactly as a constant one, and a defined motive
  referenced only in motive position no longer enters the
  runtime closure. A recursive child at a literal zero/Bool
  index now folds, validated against the literal descriptor
  index. A generic element mentioned by the step and
  stored-callback indices remain fail-closed by name.
  (Tail-value steps and compound scrutinees admit in the
  payload-index slice above.) Evidence:
  `test_eliminator_index_heads.nim`.

- Automatic structural witness derivation (#581 Gate 3 plumbing).
  A generic `[A: Univ]` instantiated with a structural host carrier
  composed of unambiguous registered leaves -- Option/List/Sigma
  compositions including record, codec, and unindexed-family leaves,
  bounded by shape size and count -- now validates and converts at
  typed and direct boundaries exactly as a manual
  `runtimeTypeWitness` declaration would, with no declaration
  needed. Ambiguous carriers (`int` shared by Nat and Bool-as-int)
  derive nothing and keep opaque pass-through or the explicit
  witness choice; explicit declarations win over derived shapes.
  Evidence: `test_derived_structural_witness.nim`.

- Payload-typed defined-function descriptor indices admit
  (#581 Gate 3 plumbing). A constructor at
  `PFam (length Nat xs)` previously rejected at the
  `runtimeIndexedFamily` declaration; the descriptor now records
  a payload leaf naming the stored field, and construction,
  typed and direct validation, eliminator matching, and the
  Value codec evaluate the callee over that carrier, so a
  wrong-length index rejects at every boundary. Compound
  payload arguments still fail closed by name. Evidence:
  `test_indexed_family_payload_indices.nim`.

- Nested container occurrences admit (#581 Gate 3 plumbing). A
  constructor field one container level over an indexed-family
  member -- `Option (Pattern n)`, `List (Pattern n)`,
  `Vec (Pattern n) k`, dependent `Sig(m: Nat, Pattern m)`,
  member-first `Sig(p: Pattern n, Nat)` -- previously rejected
  by name for mutual groups and single families. The structural
  layout cannot spell its own node type, so elements store
  type-erased as a `seq[RootRef]` (a Sigma field stores the
  other component beside it); construction extracts, read sites
  reconstruct, and the typed boundary, direct entry, eliminator
  fold, and Value codec validate every element's family and
  index, so a wrong-index or wrong-family element rejects. The
  induction hypothesis maps the container over existential
  packages `Sig(p: Target idx, C idx p)`; a Sigma field's
  hypothesis is the member's fold directly. Indirect
  occurrences still fail closed by name; deeper nesting admits
  at arbitrary depth (above). Evidence:
  `test_indexed_family_nested_containers.nim`.

- Higher-order recursive occurrences admit (#581 Gate 3 plumbing).
  A constructor field `Pi tele. Target index` with Nat/Bool
  telescope domains -- `eFun (n : Nat) (k : Nat -> Pattern n)`,
  dependent `Pi(m: Nat, Pattern m)`, parameterized groups carrying
  the uniform parameters -- previously rejected at elaboration for
  mutual groups and at the runtime declaration for single
  families. The eliminator gains the higher-order induction
  hypothesis `Pi tele. C index (k tele...)`; the node layout
  stores a type-erased closure and generated read sites wrap it,
  validating the produced node's family and index per invocation
  through typed and direct entries. Indirect occurrences and
  negative higher-order occurrences still fail closed by name;
  the Value codec fails closed for higher-order payloads.
  Evidence: `test_indexed_family_mutual_ho_occurrences.nim`.

- Generic defined-function descriptor indices admit (#581 Gate 3
  plumbing). A constructor index computed by a generic helper --
  `GFam (gDbl Nat n)`, `GFam (idNat Nat n)`, `GFlag (idNat Bool b)`,
  an erased binder interleaved -- previously rejected at the
  `runtimeIndexedFamily` declaration. The descriptor records the
  callee telescope: Univ binders are instantiations, erased
  binders drop out, and a binder typed by a Univ parameter takes
  its Nat/Bool kind from the instantiation; construction, typed
  and direct validation, eliminator child matching, and the Value
  codec call the compiled representation proc with the value
  arguments only, including when no signature mentions the callee.
  Payload-typed index arguments (`length Nat xs`) still fail
  closed by name. Evidence:
  `test_indexed_family_generic_defined_indices.nim`.

- Bare eta return of a dependent Pi admits (#581 Gate 3 plumbing).
  A definition returning a dependent Pi bare (`= f`, or a definition
  returned itself where `Pi(n: Nat, Vec[Nat, n])` is expected)
  previously rejected naming the static binder: pure-length
  classification saw the eta body never use `n` computationally and
  marked it a `static[int]` parameter, which a runtime closure
  cannot pass. Binders at or after the point where the body stops
  spelling lambdas now cross at runtime, so the eta-expanded
  closure validates dependent indices per invocation exactly like
  the lambda form; wrong-length results and negative binders
  reject at typed and direct boundaries. Evidence:
  `test_dependent_callable_signatures.nim`.

- Documentation refresh (2026-12-16). README, tutorial, PLAN, and the
  runtime docs now state strict compilation as the default (no silent
  interpreter fallback; `requireCompiled()` is a redundant marker),
  name the backends interpreter / Value / representation instead of
  tier/phase language, and describe the admitted invariant-carrier
  fragment with links to the runtime-fragment contract and measured
  boundary costs. Tutorial snippets were re-verified by compiling
  them: the Sigma-pair, Nat-to-Int, and session snippets gained the
  mappings/bracket syntax/compile-time-only markers strict compilation
  requires.

- Strict `eponymBlock` now emits the `bindPostulateValue` adapters
  (#962). A representation-compiled body calling e.g.
  `debugEcho[Int]` (with `runtimeType(Int, int)`) references its
  representation adapter, which calls the Value typed adapter
  for the explicitly bound host procedure; strict emission kept
  only `eponymCompiledRepr_*` procs and dropped both adapters,
  leaving the body referencing an undeclared identifier. Both
  adapters are now kept as part of the body's direct call chain.
  Pinned by a strict-block case in
  `test_postulate_typed_adapter.nim`.

- Eliminator-computed dependent indices admit (#581/#805 Gate 3
  classification). A Vec length or indexed-family index computed by
  a constant-motive `natElim` fold over the bound value -- dependent
  callable codomains and later domains, dependent Sigma lengths,
  dependent record fields, and signature-side family indices
  (Nat- and Bool-result folds) -- is recorded in the shared index
  plan and evaluated as a compiled loop at typed and direct
  boundaries, like defined-function indices; wrong-length and
  wrong-index values reject at both. Dependent-motive eliminators,
  other eliminator heads, descriptor constructor indices, and
  stored-callback indices remain fail-closed by name. Evidence:
  `test_eliminator_computed_indices.nim`.

- Indexed-family validation dispatch cost cut ~5x more (#805
  Gate 4). The remaining ~68 ns/node was not descriptor dispatch:
  the generated validator bound each recursive child to a `let`,
  copying the ref, and the copy's move/destroy pair ran ORC cycle
  marking (`nimMarkCyclic`/`eqdestroy`) per node per walk; the
  shallow validator's child loop copied every slot the same way.
  Child and payload accessors now return by reference, generated
  validators borrow the child accessor result in the recursive
  call, shallow loops index slots without binding copies,
  eliminator folds bind one owned child copy, and the family
  identity is a compile-time FNV hash int instead of the long
  source-path key string. Re-measured ~13 ns/node slope
  (same-session ~74 -> ~13; depth 100: 7.2 us -> 1.33 us);
  wrong-index and wrong-family rejection at both boundaries is
  unchanged. Pinned in
  `test_indexed_family_validation_authority.nim`; cost model
  updated in `docs/boundary-costs.md`.

- Indexed-family validation cost cut ~4x (#805 Gate 4). The
  ~280 ns/node slope was allocation plus duplication, not
  descriptor interpretation: every node of every validation walk
  heap-allocated the descriptor tables as seq literals, a typed
  call paid four walks (typed guard and direct entry, argument
  and result), and the generic node accessors did not inline.
  Descriptor tables now emit as array literals, accessors and
  shallow validators are `{.inline.}`, and the typed wrapper
  selects the private body entry when its guard discharged every
  indexed obligation. Re-measured ~68 ns/node at that step (~38x the
  hand-written check at depth 100, was ~150x; since cut to
  ~13, see above); wrong-index
  rejection at both boundaries is unchanged. Pinned in
  `test_indexed_family_validation_authority.nim`; cost model
  updated in `docs/boundary-costs.md`.

- Dependent-record validation has one authority (#805 Gate 4).
  Gate 4 measured record validation at ~2x the identical Sigma
  scan: `r.length` calls the record projection definition, whose
  checked entry re-validated the whole record after the caller's
  entry had scanned it. Checked-body call sites now select the
  callee's private body entry, which discharges every boundary
  check (values inside checked code are canonical; emission is
  demand-driven -- referenced, wrapper-selectable, or
  import-origin definitions); the typed
  wrapper selects it only when its Bool conversion (or, since
  the indexed-family slice above, its guard walk) discharged
  every obligation. The checked entry remains the one authority
  for host callers, typed and direct, and the body entry remains
  unnameable from Nim source. Record validation now measures the
  Sigma slope (~2.7 ns/element, was 5.6); a three-helper checked
  chain halves (~14 ns, was 29). Pinned in
  `test_record_validation_authority.nim`; cost model updated in
  `docs/boundary-costs.md`.

- Boundary cost measurements (Gate 4 of #581). New dev-only
  driver `tools/bench_boundary_costs.nim` and runner
  `tools/bench-boundary.sh` (not a CI gate) measure the checked
  boundary against same-session plain-Nim baselines; results and
  the cost model are recorded in `docs/boundary-costs.md`.
  Headlines: identity layout 1.12x at size, scalar validation
  ~2.7 ns/element, Bool-as-int typed rebuild ~2.4 ns/element
  per direction, callback adapters +34..61 ns/call, indexed
  family validation ~280 ns/node (since cut to ~13, see above),
  generics at plain-Nim cost
  with linear instantiation duplication. Redundant-work
  candidates (dependent-record validation at ~2x the Sigma scan
  -- since fixed, see above -- and the Vec-callback adapter
  slope) and a quadratic vecElim tail copy in accumulator folds
  are recorded.

- Record-field host types from the field plan node (#805 Gate 1).
  A mapped record field's host carrier is now recorded once from
  its plan node -- Bool-as-int fields carry `int`, dependent
  `Vec[Bool, length]` fields `seq[int]`, indexed-family fields
  the node layout -- and admission, diagnostics, and the Value
  codec read that record instead of re-spelling the field by
  walking its surface type. The walk spelled the typed-wrapper
  surface (`bool`, `seq[bool]`) for such fields and generated
  ill-typed codec conversions against the declared host
  object/tuple; the codec now converts the canonical int carrier
  with validation. Host signatures are unchanged, pinned in
  `test_record_field_host_types.nim`. The surface walk remains
  for Value-only wrappers, Nim-written proc types, and records
  with no structural plan.

- Q0 witness-formal spelling from the recorded slot classification
  (#805 Gate 1). A quantity-0 binder's witness formal in the typed,
  dynamic, and runtimeValue wrappers now spells from the recorded
  `Q0SlotPlan` classification of its checked domain, threaded
  through the boundary plan and cross-block registry, instead of
  each wrapper site re-deciding it by walking the surface AST. A
  recorded absence (a proof or other domain outside the fragment)
  declares no formal, as before. Signatures are unchanged, pinned
  in `test_q0_slot_spelling.nim`. The surface walk remains for
  Value-only wrappers and Nim-written proc types.

- Symbolic array length spelling from the plan (#805 Gate 1). The
  typed adapter's elementwise array rebuild now derives its output
  array length from the plan node -- the recorded literal, or the
  recorded source binder name for a symbolic length -- instead of
  copying the surface length expression; the surface length is
  carrier validation only and must agree with the recorded name.
  The pure-length-binder diagnostic likewise names the binder from
  the plan's recorded spelling instead of decoding the direct
  proc's internal parameter name. Signatures and rejection are
  unchanged, pinned in `test_surface_type_from_plan.nim`.

- Cross-block body-entry threading (#805 Gate 1). An import-origin
  definition with a Bool-as-int argument leaf now emits its discharged
  body entry as a private genSym proc, threaded through the cross-block
  export registry; checked bodies in the compiling block and in later
  reusing blocks (including a consumer module) call it instead of
  revalidating Bool leaves checked code already holds canonically. The
  checked direct entry keeps every check, and the body entry remains
  unnameable from Nim source. `test_crossblock_body_entry.nim` and the
  cross-module fixtures in `test_checked_body_visibility.sh` pin it.


- Boundary diagnostics consolidated (#805 Gate 1). Strict-rejection
  reasons are structured: the runtime-plan path and a self-explaining
  flag travel with the diagnostic through codegen into the report, so
  signature-classification failures now report `[runtime path: argN]`
  at the direct boundary matching the typed wrapper, and generic
  runtimeType/codec advice suppression reads the flag instead of
  substring-matching the reason text. Operation-lowering failures
  inside bodies, boundary-check planning failures, and Value-tier /
  postulate-forwarder fallback reasons now carry the same structured
  path (`[runtime path: body]` for body operations) into the report.

- General dependent callable signatures admit (#868). Only the exact
  dependent Vec telescope `Pi(k, Pi(xs: Vec[A,k], Vec[B,k]))`
  previously crossed; dependent later domains with scalar results,
  dependent results (`Pi(n, Vec[Nat, n])`), and Pi payloads in
  Vec/Option/Sigma rejected. The codomain may now mention the bound
  value in any Vec length / indexed-family index in the
  dependent-Sigma index language, validated per invocation against
  the actual argument by the invocation adapter. List-of-dependent-
  callback in one block remains blocked by qualified imports (#898).

- Unindexed mutual-group members and parameterized unindexed
  payloads admit (#867). `mutual data` previously required every
  member to be Nat- or Bool-indexed, so a group mixing an indexed
  member with an unindexed one could not be declared; the
  unindexed member now stores the fixed index 0, its eliminator
  and motive bind no index, and construction, both mutual folds,
  containers, callbacks, and the Value codec compose, with
  wrong-tag and nonzero-index nodes rejecting at typed, direct,
  and codec boundaries. A concrete parameterized-unindexed
  payload (`PTree Nat` inside another family) previously leaked
  the layout template's parameter placeholder into generated
  code; the payload layout now substitutes per instantiation.
  External family payloads generally -- indexed, unindexed, or
  parameterized either way -- are validated recursively by both
  boundary validators and the codec, the payload index evaluated
  from the outer constructor's stored scalar binders, closing a
  hole where a forged payload node crossed trusted.

- Bool-validation fast paths now live inside their typed wrapper instead of
  exporting an unchecked representation proc. The public direct entry remains
  checked, and a separate-importer regression test covers both access and
  rejection behavior (#581/#805).

- Bool defined-function indexed-family indices admit (#867). A
  constructor at `BFlag (negB b)`, `BFlag (isZero n)`, or
  `NFam (toNat b)` previously rejected at the
  `runtimeIndexedFamily` declaration; only Nat-argument/Nat-result
  defined functions classified. The descriptor now records each
  binder's and the result's Nat/Bool kind, arguments classify in
  their own index language, and construction, typed and direct
  boundary validation, eliminator child matching, mutual-group
  cross-family children, and the Value codec evaluate through the
  callee's compiled representation proc, converting Bool values
  between the canonical 0/1 carrier and the block's Bool
  representation and enforcing canonicality on Bool results.
  Signature indices (`BFlag[negB(b)]`, `NFam[toNat(b)]`) lower
  through the same proc. Generic and other-typed index functions
  still fail closed by name at the declaration.

- Dependent mutual-group motives admit (#867). A mutual eliminator
  whose member motives mention each member's index -- `Vec Nat i`
  for both families, a Sigma or callback whose Vec length follows
  the index, rebuilding each member at its own index -- previously
  rejected at codegen; only index-independent common results
  folded. The generated fold now validates each node's result
  against that node's expected index through the shared boundary
  walk (callable results through the invocation adapter), for
  Nat, Bool, and mixed Nat/Bool groups, provided the members
  share one host carrier. Motives depending on the scrutinee
  value still fail closed by name.

- General dependent motives for indexed families admit (#867). A
  single-family eliminator whose motive result mentions the index --
  Sigma, Option/List/Vec containers, the family itself, a callback
  returning an index-dependent Vec, or a computed Vec index such as
  `Vec A (suc i)` -- previously rejected at codegen unless the result
  was exactly `Vec A index` or `VectorData[index]`. The fold now
  validates each node's result against the expected index through
  the shared boundary walk, and a callable result gets the
  invocation adapter so a forged wrong-length return rejects per
  call. Motives depending on the scrutinee value still fail
  closed by name: no carrier or validation obligation derives
  from the index alone when the result type is a function of
  the node value.

- Indexed-family node carriers are spellable (#867).
  `runtimeIndexedFamily` and `runtimeIndexedFamilyGroup` emit a
  `<Family>RuntimeNode` type alias for the node carrier --
  generic over the parameters for a parameterized family -- so
  a host record field carrying a family node no longer needs
  `typeof` on a constructor result. A mutual group's
  cross-family child index may also be conditional on a Bool
  constructor argument; see
  `tests/test_indexed_family_conditional_group_carrier.nim`.

- Symbolic Vec wrapper lengths now use the source binder name recorded in the
  representation plan (#805), after confirming the typed wrapper declares
  that binder as a static generic. Runtime binders that cannot be static keep
  the existing sequence-backed Vec spelling and runtime length check.

- Defined-function indexed-family indices admit (#867). A
  constructor at `DFam (dbl n)` previously rejected at the
  `runtimeIndexedFamily` declaration, even though a signature index
  `Vec[Nat, dbl(n)]` already evaluated through the helper's compiled
  representation proc. The descriptor now records the defined Nat
  function call in result, recursive-child, Vec, and Mat positions,
  the callee and its transitive definition closure are seeded into
  the block's compiled set from the descriptor itself, and
  construction, typed and direct boundary validation, eliminator
  child matching, mutual-group cross-family children, and the Value
  codec all evaluate through that compiled proc -- so recursive and
  nested defined functions work and wrong indices reject at both
  boundaries. Generic and Bool-argument/result index functions fail
  closed by name at the declaration.

- Postulate forwarders validate indexed-family indices (#867). A
  host-bound postulate whose type mentions an indexed family crossed
  through its representation-tier forwarder with only scalar-domain
  checks, so a host implementation returning a wrong-index node
  forged a value checked code then consumed unchecked. The forwarder
  now runs the shared boundary validation on arguments and result —
  bare, in Option/List containers, and dependent on earlier value
  binders — rejecting before the host runs and before a forged
  result reaches checked code. Indices mentioning a dropped index
  binder defer as erased binders do at the direct entry, with the
  descriptor walk still checking tag and payloads.

- Mutual Bool-indexed family groups admit (#867). `mutual data`
  previously admitted only Nat-indexed families and
  `runtimeIndexedFamilyGroup` rejected Bool members, so two
  Bool-indexed families referring to each other -- or a mixed
  Nat/Bool pair -- could not be declared or cross a boundary. Each
  member's index now crosses as its canonical int carrier through
  the shared group descriptor: cross-family fields at direct,
  computed (`not b`), and literal Bool indices, construction, the
  mutual eliminator fold, and the Value codec compose, with
  wrong-index values rejected at typed and direct boundaries and a
  noncanonical Bool-as-int value unable to become a node index.
  Parameterized group members still fail closed by name.

- Computed indexed-family indices admit through
  `runtimeIndexedFamily` (#867). A Bool family constructor at
  `Flag (not b)`, a Nat family constructor at `Fam (natMin m n)`, and
  a `boolElim` conditional result index over a Bool constructor
  argument previously rejected at the declaration. The descriptor
  now records `not`, `natMin`, and conditional index expressions and
  evaluates them with checked host arithmetic at construction,
  typed and direct boundary validation, eliminator matching, and
  the Value codec; Vec length indices admit `natMin` in the same
  shared index language, and a Bool-first conditional dependent
  Sigma length validates as host arithmetic. Wrong indices reject
  at both boundaries and a noncanonical Bool-as-int condition cannot
  become a node index.

- Parameterized indexed families admit through
  `runtimeIndexedFamily` (#867). A family with uniform Univ
  parameters before its Nat/Bool index (`PFam : Univ -> Nat ->
  Univ`, `MFam : Univ -> Univ -> Nat -> Univ`) previously rejected
  at the declaration. The declared layout is now a template with
  one placeholder per parameter: parameter payload fields
  substitute their instantiation argument's host carrier at every
  use site, so `MFam[Nat, Bool, n]` and `MFam[Bool, Nat, n]` are
  distinct node layouts, each payload's scalar domain validates
  against its own parameter's instantiation, and construction,
  the eliminator, containers, dependent Sigma, callbacks, generic
  definitions, and the Value codec compose, with wrong-index
  values rejected at typed and direct boundaries. Non-uniform
  parameters and duplicate parameter names still fail closed by
  name.

- Parameterized unindexed families and parameterized mutual-group
  members admit at runtime boundaries (#867). A family with uniform
  Univ parameters and no index (`PTree : Univ -> Univ`) previously
  rejected at the declaration, as did a mutual group whose members
  declare parameters. The unindexed node stores the fixed index 0,
  its layout template substitutes per instantiation, and payload
  scalar domains validate against the instantiation at typed,
  direct, container, dependent-Sigma, callback, and Value-codec
  boundaries. Mutual-group members must share one identical
  parameter telescope and cross-family fields must carry the
  parameter variables unchanged; mismatched telescopes and
  non-uniform cross-family parameter arguments fail closed by name.

- Containers of indexed families admit at runtime boundaries (#867).
  `Option`/`List`/`Vec` elements, Sigma components, record fields,
  nested containers, and callback argument/result positions carrying
  a Nat- or Bool-indexed family previously rejected; they now cross
  typed and direct boundaries with every element's stored index
  validated against the element type's index, including dependent
  Sigma/record indices taken from the earlier component/field, and
  wrong-index elements reject at both boundaries and through the
  Value codec. The direct entry now also validates a bare
  indexed-family value's index, which it previously did not check.

- Bool-indexed families admit through `runtimeIndexedFamily` (#867).
  A `Bool -> Univ` family previously rejected at the declaration. The
  index now crosses as the canonical Bool carrier (false = 0,
  true = 1) in the node's index field: literal-index constructors may
  carry payloads, a direct Bool argument may be the result and
  recursive-child index, wrong indices reject at typed and direct
  boundaries, a noncanonical Bool-as-int value cannot become a node
  index, and eliminators fold over the family under either Bool
  mapping.

- Indexed-family constructor indices admit suc/add/mul (#867). The
  declaration-derived descriptor previously admitted only literal,
  direct-argument, and addition indices, so the Vec-cons shape
  `F (suc n)` and any `mul` index rejected at the
  `runtimeIndexedFamily` declaration even though Vec length indices
  already admitted suc/add/mul. Result, recursive-child, Vec, and Mat
  indices now use that same index language, evaluated with checked
  host arithmetic; wrong indices reject at typed and direct
  boundaries, and eliminators -- including dependent Vec-valued
  motives -- fold over suc/mul constructors.

- Univ-binder generics emit Nim type parameters (#866). The generic
  route was restricted to List folds: pair swap, pair construction,
  `Option` map, and composition over abstract types kept call-site
  specialization and standalone definitions were rejected under
  strict compilation. Emission is now probe-decided -- one Nim
  generic proc whenever the direct backend lowers the body with the
  type parameters abstract, instantiated from ordinary Nim at each
  type. Phantom/erased-only type parameters are dropped from the
  direct proc (the wrapper keeps the checked interface); a parameter
  mentioned only in the body admits standalone with explicit
  instantiation, and equality elimination over a generic type
  parameter admits for a block-local definition. Checked call sites
  still specialize,
  preserving concrete scalar validation.

- Dependent record fields cross the runtime boundary. A mapped
  record whose field representation depends on an earlier field
  (`values: Vec[Nat, length]` after `length: Nat`) was rejected at
  the typed boundary or stayed on the Value boundary under
  `runtimeRecordTrusted`; dependent Sigma with the same shape was
  already admitted. The representation plan now plans record fields
  structurally in declared order and validates each field against
  the earlier ones -- dependent Vec lengths by Nat arithmetic over
  an earlier Nat field (or `fst`/`snd` projections of a Sigma
  field), mirroring dependent Sigma admission -- composing through
  containers, callbacks taking or returning the record, and record
  construction/projection in checked code, at both typed and direct
  boundaries. Dependence outside Vec length indices fails closed by
  name; a `runtimeRecordTrusted` mapping's remaining relationships
  stay under its trust opt-in. `test_dependent_record_fields.nim`
  pins admission and mismatch rejection in parameter, result,
  container, and callback positions.

- Typed-boundary adapter decisions now derive from the
  representation plan. The adapter plan previously re-walked the
  checked type's surface AST and the generated Nim spelling in
  parallel with the plan node, re-deciding identity, Bool-as-int
  conversion, container rebuild, and callback wrapping from those
  walks. It now reads kind, nominal identity, children, and binder
  names off the descriptor; the surface spelling is consulted only
  for carrier-shape validation where the walk spelled the position
  (a Nim proc type, a symbolic-length array), the symbolic array
  length expression, and the output element spelling, and the
  Vec length denotation is the plan's recorded `indexPlan`,
  classified from the checked index term against the recorded
  binder environment, conditional and defined-function indices
  included (the template records the Bool condition and the callee
  definition). A callable with no
  component conversion now crosses the typed wrapper unwrapped even
  when it carries a validation obligation -- the direct entry's
  invocation adapter is the one authority for that obligation, the
  same delegation identity-layout data positions already made -- so
  a converting Sigma/container sibling no longer wraps an otherwise
  identity callback in a needless closure. Admission is otherwise
  unchanged. `test_adapter_plan_from_plan.nim` pins identity
  collapse, conversion, rebuild, wrapping, and rejection at both
  boundaries.

- Wrapper surface types now derive from the representation
  plan. Admission was already decided by the direct plan, but the
  typed wrapper re-decided every layout choice (Bool `bool` vs
  direct `int`, literal-length `Vec` as `array[n, T]` vs `seq[T]`,
  Sigma host tuples, container carriers) by walking the surface
  syntax -- a second type mapping that could drift from the plan.
  When the plan aligns with the source telescope, the typed,
  dynamic, and runtimeValue wrappers' data-position
  and arrow/Pi callback spellings come from the plan nodes (the
  plan records Pi binder names; anonymous binders spell
  `runtimeCallbackArg<i>`); the surface walk remains the
  admission gate (dependent record fields stay rejected) and the
  spelling source for Nim proc types (their pragmas and grouping
  are surface facts), symbolic-length arrays, and
  wrappers with no aligned plan. Generated signatures and
  admission are unchanged, except `Pi(_: A, B)` -- indistinguishable
  from `A -> B` in the checked term -- now spells its binder
  `runtimeCallbackArg0` instead of `_`.
  The dynamic and runtimeValue wrappers keep the seq discipline
  throughout and their generic-binder formals keep the recorded
  binder classification's spellings.
  `test_surface_type_from_plan.nim` and
  `test_wrapper_spelling_from_plan.nim` pin them across the data
  and callback shapes.

- Codec-mapped types now enter the direct representation plan. A
  `runtimeCodec` type previously had no
  plan node: a definition whose body only transported the value fell
  to the Value tier and strict compilation rejected it, and the
  `codec` trust class was unreachable through admission. The declared
  host carrier now crosses as an opaque representation -- data,
  container, Sigma, and callback positions transport it, checked code
  cannot inspect it, and family constructors/eliminators still reject
  by name -- recorded as `trust=codec conversion=adapting` in the
  boundary preview. A callback over codec leaves alone crosses
  unadapted (no validation obligation checked code could observe);
  one also mentioning a validating scalar wraps for that scalar. The
  encoder/decoder pair remains the trusted Value-boundary
  correspondence. `test_codec_plan_position.nim` pins the positions.

- Typed Bool conversion now discharges the direct canonicality
  check. Under `runtimeType(Bool, int)` the typed wrapper converts
  each Bool argument leaf `bool -> 0/1`, canonical by construction,
  and the direct entry then re-validated every converted leaf. A
  definition with a Bool leaf in a data argument position now also
  emits a body entry (`eponymCompiledRepr_<name>_body`) omitting
  exactly those argument checks, and the wrapper calls it when its
  adapter plan performed the conversion. The checked entry is
  unchanged for direct callers; Nat, Vec-length, callback
  invocation, and result checks remain in both entries (the result
  conversion `int -> bool` is not canonical by construction).
  `test_checked_entry_body_split.nim` pins generated code and
  rejection at both boundaries.

- Direct-entry boundary validation is now one recursion over the
  representation plan. The Vec length (shape) checks and the scalar
  domain checks (Nat nonnegativity, Bool-as-int canonicality) for a
  data position were previously two independent walks -- one over the
  plan, one over the checked type -- deciding container recursion
  separately. The unified walk emits both phases from a single
  traversal, preserving the generated order exactly: every length
  check for a position runs before any scalar check scans its
  elements (a doubly-invalid value still reports the length
  mismatch, including across nested rows and Sigma components), and
  scalar-only parameters still validate before Vec parameters.
  Admission and messages are unchanged.
  `test_boundary_validation_precedence.nim` pins the order.

- The dependent Vec callback (`Pi(k: Nat, Pi(xs: Vec[A, k],
  Vec[B, k]))`) now crosses the typed boundary through the same
  adapter plan as every other callback. A converting element inside
  the dependent telescope (e.g. `Vec[Bool, k]` as `seq[bool]` against
  the direct `seq[int]` under `runtimeType(Bool, int)`) previously
  rejected the whole definition under `requireCompiled`, while the
  identical element in a non-dependent Vec callback adapted. The plan
  records each Vec length obligation against the callback's own
  binder; length validation stays with the direct entry's invocation
  adapter. This also fixes returned converting Vec callbacks, whose
  result conversion copied the direct call into both the length read
  and the rebuild loop (an internal compiler error, and double
  evaluation had it compiled): container adapters now bind their
  input once. `test_vec_callback_signature.nim` pins argument,
  Sigma/container, and returned positions at both boundaries.

- `unitTy`/`unitv` is now an ordinary runtime value (issue #864). Its
  carrier is Nim `tuple[]`, so checked definitions returning or taking
  unit compile under `requireCompiled`, and unit composes in `Vec`,
  `List`, and `Option` elements, Sigma components, and callback
  signatures in both directions. The carrier has exactly one value, so
  no boundary validation runs; the Value-level decoder rejects
  non-`unitv` values.

- Typed boundary container adaptation now recurses into literal/
  static-length Vec arrays. A converting element inside an array
  (e.g. `Vec[Bool, 3]` as `array[3, bool]` against the direct
  `array[3, int]` under `runtimeType(Bool, int)`) previously rejected
  the whole definition, while the same element inside a `seq`,
  `Option`, or `Sig` adapted compositionally. The typed wrapper now
  rebuilds elementwise into an array of the same static length -- no
  sequence coercion, no length obligation -- composing through
  nested Vecs and Sigma components. Container rebuild has one
  identity decision: a container whose contained plans are all
  identity passes through unchanged (the direct entry validates it)
  instead of rebuilding into an identical carrier.
  `test_identity_container_rebuild.nim` pins the generated code and
  both boundaries' rejection.

- Vec length validation now has one authority: the direct entry.
  The typed wrapper's elementwise Vec conversion (e.g. `seq[bool]` to
  `seq[int]` under `runtimeType(Bool, int)`) previously re-checked
  the length the direct entry already checks in its shape checks or
  invocation adapter, paying a second comparison and index evaluation
  per Vec per call. The conversion rebuilds into a seq of the
  input's length, so it creates no new obligation; it no longer
  re-checks. Wrong lengths still reject at the typed wrapper, raised
  by the direct entry with the same message, in argument, result,
  dependent-Sigma, nested-Vec, and callback positions. Admission is
  unchanged.

- Whether a boundary position contains a callback needing an
  invocation adapter is now one shared plan decision, derived from
  the descriptor's recorded validation capability and consulted by
  both the direct entry and the typed adapter plan. The direct
  boundary previously re-walked the checked type (probing the scalar
  check emitter) and the typed boundary re-decided from carrier
  equality. An adapting-but-not-validating child (a codec) no longer
  acquires the validation capability, array demotion re-aggregates
  plan fields so ancestors record the added length check, and a
  callable with no component conversion and no validation obligation
  crosses without a needless identity closure. Admission is
  unchanged.

- Generic binder classification is now recorded once per block. The
  typed, dynamic, runtimeValue, and direct-boundary sites previously
  each recomputed a definition's generic-binder classification with
  site-local flags; they now read a recorded `BinderClassification`
  (flags included as fields) computed on first use per definition and
  flag variant. Admission is unchanged.

- Representation descriptors now record trust, capability, and
  conversion as queryable plan fields. Each `ReprType` carries a trust
  class (`checked`, `opaque-host`, `postulate-bound`, `codec`), the
  operations admitted at that position (`transport`, `inspect`,
  `validate`, `invoke`), and the boundary conversion (`identity`,
  `validating`, `adapting`), aggregated over children: a Nat or
  Bool-as-int position is `checked`/`validating`, an opaque host
  mapping transports only, a postulate-declared type is
  `postulate-bound`, and a callback over validating scalars is
  `adapting`/`invoke`. The boundary preview prints a `plan:` line per
  signature position. Admission is unchanged.

- Vec length indices now have one plan and one lowering. The direct
  analysis classifies the checked index term and the typed analysis
  classifies the surface AST, both into a shared `NatIndexPlan`
  (literal, denoted leaf, `suc`/`add`/`mul`, `fst`/`snd` projection,
  conditional, defined-helper call) lowered by a single
  `lowerNatIndexPlan` to checked host arithmetic. The two analyses
  previously carried separate index languages that drifted shape by
  shape; a parenthesized or command-spelling index such as
  `Vec[Nat, (n)]` or `Vec[Nat, (add n m)]` elaborated and
  direct-compiled while the typed wrapper rejected it as undenoted,
  and now validates at both boundaries.

- Representation descriptors now carry nominal identity and source
  position: each `ReprType` records its checked head name/ref
  (`Nat`, `List`, `Sig`, `Pi`) and, when rooted in a signature plan,
  its path (`arg0`, `result.sigma1.elem`, `arg0.cod`). Equal Nim
  layouts (Int/Nat/Bool-as-int) are distinguishable at the plan level,
  and the array/seq crossing diagnostic names the plan position.
  Admission is unchanged.

- Bare and partially-applied generic helpers now eta-expand at
  expected function positions, like constructors: `map[Nat, Nat]` as a
  definition body and `map[Nat, Nat](suc)` awaiting its list compile
  under strict compilation (definition/closure results, List/Option
  callable elements, function-typed arguments), with the saturated
  application's validation preserved at both boundaries. Previously
  these beta-reduced to an unapplied lambda outside the representation
  fragment. A remaining erased binder the expected type cannot fill
  remains rejected.

- Registration now follows the signature closure. A representable
  helper mentioned only in a definition's type — an imported
  `double` computing a `Vec[Nat, double(n)]` length index, never
  called in the body — is compiled and registered like a body
  callee, transitively and across blocks through the export
  registry. Boundary validation computes the helper-defined length
  at both the typed wrapper and the direct entry; previously the
  direct boundary rejected the shape as outside the representation
  fragment and the typed wrapper rejected the index as undenoted,
  although the same definitions compiled when the body happened to
  call the helper. A generic helper in a signature index
  (`Vec[Bool, twice[Nat](n)]`) now also crosses the typed wrapper:
  the plan records only its runtime arguments, and the adapter
  calls its compiled proc with retained generic parameters
  inferred from them; previously the typed wrapper rejected the
  index while the direct entry compiled it.

- Typed-wrapper failures now carry their reason. When strict compilation
  cannot emit a typed runtime wrapper, the diagnostic names the rejected
  position and shape — for example a dependent record field whose type
  depends on an earlier field in a position the boundary cannot
  validate — instead of a reasonless "no typed runtime wrapper". The
  same reason feeds the unsupported-wrapper template in non-strict
  paths. Admission is unchanged; only the explanation improved.

- Computed Vec length indices in callback signatures now validate at
  both boundaries: `mul(n, m)`/`add(n, m)` arithmetic and `fst`/`snd`
  projections over denoted binders, and a `boolElim` conditional over a
  denoted Bool binder. Previously a signature-only `mul` index failed
  closed at the direct boundary (the callee was registered only from
  the body closure) while the typed wrapper admitted it, and the
  conditional was admitted direct but not typed. An index mentioning a
  binder quantity inference erased remains fail-closed; the diagnostic
  now names the fix (compute with the binder in the body, or use a
  literal/static length).

First release. The version number is still to be decided; these notes
describe what is in the tree.

- Dependent Sigma admission now covers a Sigma first component whose
  `Nat` leaves the `Vec` length index projects:
  `Sig(q: Sig(Nat, Bool), Vec[T, fst q])` crosses typed and direct
  boundaries as `((int, bool), seq[T])`, with the first component
  validated recursively and the length checked against the projected
  leaf (Nat arithmetic over `fst`/`snd` projection chains). A length
  index that would require running an eliminator or a stored callback
  over the bound value — a Bool-first conditional length — remains
  fail-closed, and the diagnostic now names the admitted shapes.

- Plain-int scalar domains (Nat nonnegativity, Bool-as-int canonicality)
  now validate through callback signatures at host boundaries, as they
  already did through Sigma/List/Option/Vec payloads and postulate
  forwarders. A host callback returning a noncanonical Bool that checked
  code consumes internally, and a checked lambda called by host code
  with a negative Nat, are rejected on the call instead of being caught
  only if the value reached the definition's exit.

- Array/seq Vec crossings at callback positions (a literal/static-length
  array Vec flowing into a seq-based callback, a returned callback with a
  literal/static Vec domain, a callback result flowing into a
  literal-length result) remain fail-closed: adapting them would insert
  an O(n) copy, and there are no O(n) sequence/array conversions at any
  boundary. The diagnostic now names that rule and the working
  alternative (denote the length at runtime so the Vec crosses as `seq`
  on both sides, or build it with `cons` at the call site), and no
  longer appends the generic runtimeType/codec advice that cannot fix a
  representation crossing.

- Strict codegen of a dependent Sigma result whose second component is a
  literal-length `cons` chain now builds the Sigma descriptor's `seq`
  shape (composing through `Option` and nested Sigma) instead of
  mismatching host array/seq shapes; an existing Vec value of the other
  shape in such a component fails closed with a named diagnostic. The
  descriptor now also reaches eliminator branch results
  (`vecElim`/`listElim`/`optionElim`/`natElim`/`boolElim`/`eqElim`), and
  quantity erasure registers Nat's numeral constructors so a branch
  constructing a literal-length Vec no longer fails erasure inference
  against a motive spelling the length as a suc-chain.

- Pair construction against a dependent `Sig` expected type now elaborates
  in definition result position (as it already did in argument and
  annotated-let positions): `(n, xs)` checks at `Sig(k: Nat, Vec[Nat, k])`,
  with the second component checked against the codomain instantiated with
  the first. The kernel audit gained the matching expected-directed
  pair/lambda rules.

- Strict codegen composes `Option` with supported nondependent Pi closures.
  Nim callbacks and checked Eponym lambdas can cross typed/direct boundaries;
  `optionElim` can invoke them. Dependent callable shapes remain fail-closed.

- The agent protocol now validates `commit` and `replayShedTransitions` JSON
  envelopes before document lookup or proof-state work. Malformed params and
  optional node arrays, as well as non-array replay steps, return the stable
  `action-arguments` diagnostic.

- Generic List folds can inline simple checked generic helpers in their cons
  case when the enclosing Eponym element type is concrete. The structural
  `List[Option[Sig(Nat, Bool)]]` case validates nested Nat/Bool payloads at
  typed and direct-representation boundaries. `runtimeTypeWitness(EponymType,
  NimType)` now gives generic `Univ` parameters an explicit structural type
  witness and recursive boundary codec; ambiguous Nim carriers fail closed.

- Added `runtimeIndexedFamily(F)` for declaration-derived direct constructor
  representations of a bounded Nat-indexed fragment. Generated nodes keep
  declaration-order tags, the Nat index, typed scalar/opaque/Vec payloads,
  and same-index recursive children. Its fixed-size child array avoids a
  sequence allocation per node. Generated constructors, typed boundaries,
  Value codecs, and the accepted descriptor-driven folds use this layout.
- Added `runtimeIndexedFamilyGroup(F, G, ...)` for explicitly mapped groups
  of checked, parameter-free Nat-indexed families. Separate producer and
  consumer blocks derive one shared typed layout; constructors and Value
  boundaries validate family tags and each recursive child's family and
  index. Direct `Nat` and `Bool`-as-`int` payload fields are checked for their
  value domains after host mutation during that same tree traversal. Direct
  generated folds cover bounded groups with common mapped result types and
  matching constructor methods. The checked
  refinement policies now pin the updated codegen source hash; their allowed
  assumptions and artifact/specification pins are unchanged.
- Generated typed wrappers now validate direct `Nat` `int` arguments and
  results; exported direct-representation procedures validate direct `Nat`
  and Bool-as-`int` values. `Int` remains unrestricted.

### Added

- Direct codegen supports one nested `Vec` layer over scalar values for
  dynamic dimensions, with recursive input-length checks. The embedded
  matrix-vector example uses checked vector folds; only scalar float
  operations and the zero seed remain host-bound.
- `lib/vec.ep` now provides checked `vzipWith` for same-index vectors and
  `vzipWithAny` for truncating to the shorter length. The generated runtime
  boundary checks both input sequence lengths; the logistic example uses it
  for residual subtraction while keeping scalar subtraction explicitly
  host-bound.
- `runtimeIndexedNatRecursive(F)` now accepts a checked `Vec Float n` data
  payload as well as opaque `VectorData[n]`. The logistic AST stores data as a
  Vec directly, removing its host identity conversion; generated boundaries
  validate the vector length.
- Embedded `Bool` inequality syntax (`left != right`) lowers to checked
  `not (boolEq left right)` from `lib/bool.ep`; numeric and generic equality
  remain unsupported.
- Recursive folds for `runtimeIndexedNatRecursive(F)` can return
  `VectorData[index]` or `Vec A index`. Generated folds check the returned
  sequence length at each node, including intermediate recursive results.
- Representation-tier recursive folds for the typed indexed `VExpr` family
  now include the optional index-changing `vMatVec` constructor. The fold
  evaluates its child at the stored input dimension, after checking the
  output/input indices and matrix dimensions.
- Recursive indexed-family folds validate the full host value at the boundary,
  then use shallow checks per visited node instead of rescanning each subtree.
- Native code generation: checked definitions compile to Nim procs.
  The Value backend covers everything in the compiled fragment,
  including dependent and indexed definitions such as the Paxos
  session roles; the representation backend emits direct host code
  where a representation mapping applies (`Int`/`Nat`/`Bool` as
  `int`, `Vec`/`List` as `seq[int]`, `Option` as `Option[int]`),
  with destination-passing folds for sequence eliminators.
  representation-compiled runtime code is now the default: unsupported
  definitions fail compilation instead of falling back to the interpreter
  or Value runtime. `compileTimeOnly(name)` explicitly marks checked
  definitions with no runtime API. `requireCompiled()` remains a redundant
  compatibility marker, and
  `-d:eponymCodegenReport` names each definition's backend.
- Strict wrappers can return a checked Pi-valued function as a Nim closure
  when its flattened argument and result types have supported representations.
- Call-site specialization of higher-order generic helpers can pass a typed
  lambda as a Nim closure when its callback argument and result have supported
  representations.
- Strict List codegen can store and invoke already-supported nondependent Pi
  closures as elements, including checked Eponym lambdas built with `cons`.
  Nim callback bodies and effects remain trusted.
- Strict Vec codegen can store and invoke already-supported nondependent Pi
  closures as elements, including checked Eponym lambdas built with `cons`.
  Dependent callable shapes remain fail-closed.
- Generic definitions whose bodies are supported by the direct representation
  backend, including callback application, can emit standalone Nim generic
  procedures; unsupported generic bodies retain call-site specialization.
- Generic `List[A]` folds can inline supported checked generic helpers in the
  cons case, including helpers over either `A` or `List[A]`, through typed and
  direct-representation wrappers.
- Standalone generic Vec definitions with pure length binders can use the
  direct representation tier when both the generated proc and typed wrapper
  preserve the same `array[n, T]` boundary. Definitions explicitly requested
  with `runtimeValue(name)` keep their typed wrapper on the Value-backed,
  sequence-based path.
- Interactive sheds in VS Code: seven actions (Intro, Construct,
  Apply, Rewrite, Refine, Give, Case-split) over client-selected,
  branchable proof states.
- Headless agents can rewrite an open goal with a named, checked equality
  proof and select a unique direction and occurrence through the state DAG.
- Headless transcript replay now rechecks named lemma applications and
  equality rewrites as well as generic state actions, pinning each expected
  successor state ID and preserving the live server state on replay.
- `applyLemmaShed` validates its routing fields before use; malformed URI,
  state ID, or goal ID values return the structured `action-arguments` error.
- `transitionShedState` validates its request envelope and action shape before
  proof-state lookup, returning structured `action-arguments` errors for
  malformed JSON fields.
- `queryShedStateActions` validates its params and routing-field types before
  proof-state lookup, returning the structured `action-arguments` error for
  malformed requests.
- Headless agents can explicitly commit a fully checked, client-adopted shed
  state. The LSP records the accepted root in memory without writing the
  source file or producing a refinement artifact.
- A strict, source-pinned verifier checks the reversal v1.1 refinement
  artifact by composing its checked steps and checking the `revAccNil`
  projection witness against the same theorem type. It requires a
  caller-supplied policy digest and reports its Eponym checker identity,
  allowed assumptions, and complete `.ep` source hashes. This profile does
  not verify Nim runtime semantics and does not accept general artifacts.
  Its independent-consumer profile also accepts one pinned v1.2 reversal
  generalization (`acc = nil A`), kernel-checks that instance and the
  specialized proof chain, and remains fail-closed for other v1.2 shapes.
- Definition hover in VS Code: standalone `.ep` files show the checked type
  and reachable postulates; saved Nim `eponymBlock` definitions show the
  actual generated signature, checks, host trust boundaries, reachable
  postulates used by the checked term, and `compileTimeOnly` status from
  compile-time metadata.
- LSP first-use setup: with no explicit server path, the extension
  discovers Eponym sources from a checkout or a nimble-installed
  package and builds the server into global storage; sidecar
  generation works from installed packages too, so no checkout is
  needed to use sheds as a library user.

### Breaking changes

- `Bool` is now recognized specially by generated runtime wrappers
  and maps to Nim `bool`. Rename a custom Eponym type that used the
  name `Bool` to avoid the new interpretation.

### Fixed

- `and` and `or` inside `eponymBlock` now preserve Nim short-circuit behavior.
  The unselected right operand is not evaluated, including when it contains a
  bound host postulate.

### Known limitations

`runtimeIndexedNat(F)` now supports `F : Nat -> Univ` with
`at(n): F[n]`, `atVec(n, xs: Vec Float n): F[n]`, or
`atData(n, xs: VectorData[n]): F[n]`, plus nullary `base(): F[zero]`. The Vec
payload requires `runtimeVector(Vec)` and `runtimeType(Float, float64)`;
VectorData requires `runtimeType(VectorData, FVec)` with FVec compatible with
`seq[float64]`. Both generated construction and codec paths validate payload
length against the index; Vec decoding also validates tail indices. Other
payload and recursive constructors remain unsupported by this mapping.

`runtimeIndexedNatRecursive(F)` accepts a `Vec Float n` or opaque
`VectorData[n]` payload in its data constructor, and an optional fourth
constructor `vMatVec(m,n,Mat[m,n],F[n]):F[m]` after the existing three
same-index constructors. The Vec payload requires `runtimeVector(Vec)` and
`runtimeType(Float, float64)`; the opaque form retains its `VectorData`
mapping requirement. The matrix constructor requires nested `seq[seq[float64]]`
storage and validates
both matrix dimensions through constructors, wrappers, and Value conversions.
The opaque Mat mapping alone does not prove matrix shape. The recursive
eliminator and CExpr support remain limited to the documented constructor
shapes.

`runtimeCExpr(CExpr,VExpr)` supports the unindexed `vLogSum` leaf, an
optional recursive `cAdd(CExpr,CExpr)` node, an optional scalar
`cConst(Float)` leaf, and an optional mixed `cScale(Float,CExpr)` node on top
of the typed recursive VExpr mapping. Direct
construction, checked Value conversion, and a saturated atomic-result fold
validate constructor tags and recursive children. The old
`runtimeCExprLogSum` spelling remains a one-constructor compatibility alias.

See [known-limitations.md](known-limitations.md) for the current
boundary: which definitions get wrappers, which shapes the representation
backend admits, and which parts of the Nim boundary stay
trusted.
