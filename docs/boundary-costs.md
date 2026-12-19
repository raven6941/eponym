# Boundary costs (Gate 4 of #581)

What the checked Eponym -> Nim boundary costs over plain Nim doing
the same body work, measured 2026-12-15 on the shared-CPU VM
(Nim 2.4.0, `-d:release`); allocation counts and the checked-in
baseline added 2026-12-18. Driver: `tools/bench_boundary_costs.nim`,
runner: `sh tools/bench-boundary.sh`. Dev-only instrument, not a CI
gate (#432 precedent). The baseline file
`tools/bench_boundary_baseline.json` records every row (timings,
ratios, allocation counts); `sh tools/bench-boundary.sh
--compare=tools/bench_boundary_baseline.json` re-measures and flags
drift -- allocation counts must match exactly, ratios flag past a
0.35 relative tolerance (sub-10ns plain-baseline rows are
denominator noise and flag on allocation count only). Regenerate
with `--write-baseline=tools/bench_boundary_baseline.json` after a
deliberate codegen change. This is a stable baseline for counts and
a drift alarm for ratios on this machine, not a gate and not a
stable-machine timing claim.

Method: same-session plain-Nim baseline per case, median of 7
batches, two full runs agreeing within a few percent on every row.
Ratios and per-element slopes are the evidence; absolute ns/call
drift between sessions. Bodies are trivial (identity, projection,
sum fold) so the boundary is the measured cost. Where the plain
baseline is an unchecked projection (~3 ns), the ratio is
meaningless and the slope is the number to read.

## Cost model

- **Identity layout is near-free at size.** Nested identity
  transport `Vec[Option[Vec[Int, 3]], m]` runs 1.12x plain at
  m = 10..1000 (the seq copy dominates both sides; no rebuild).
  Flat identity `Vec[Int, n]` is 1.25x at n = 1000, a fixed
  ~45 ns/call boundary overhead amortizing over the copy.
- **Scalar validation is a linear scan, ~2.7 ns/element.**
  Dependent Sigma `Sig(n, Vec[Nat, n])` projection: 37 ns at
  n = 10, 2.71 us at n = 1000 -- slope 2.7 ns/element for the
  length check plus Nat nonnegativity scan. There is no way to
  discharge this for mutable host data; it is the price of the
  guarantee, and it is one scan (one validation authority).
- **Dependent record validation costs the same as the Sigma
  scan** (slope 2.7 ns/element, `SizedRec` vs the identical Sigma
  shape; re-measured after the fix below). It originally measured
  ~2x (5.6 ns/element): `r.length` is a call to the record
  projection definition, and the checked body called its checked
  entry, re-validating the whole record after `recLen`'s entry had
  scanned it -- not a typed-guard scan. Checked-body call sites
  now select the callee's private body entry, which discharges
  every boundary check (values inside checked code are canonical),
  so the checked entry the host called is the one authority.
  `test_record_validation_authority.nim` pins the single scan.
- **Bool-as-int typed conversion rebuilds, ~2.4 ns/element per
  direction.** Identity `Vec[Bool, n]` typed: 5.7x at n = 10,
  164x at n = 1000 against a plain `seq[bool]` copy (which the
  C compiler nearly elides). Slope 4.7 ns/element for the two
  rebuilds (in and out). Each rebuild allocation is the carrier
  conversion itself (`seq[bool]` vs `seq[int]` element sizes
  differ, so no borrow or view can stand in), and the identity
  body moves the converted buffer through `sink` with no extra
  copy -- there is no redundant allocation to remove on this
  shape. The direct `seq[int]` entry pays only the
  canonicality scan instead. Callers who cross repeatedly
  should stay on the direct carrier.
- **Callback invocation adapters are fixed-cost plus scan.**
  `Nat -> Nat` callback: ~+12 ns/call over plain on a trivial
  body. `Bool -> Bool` typed was ~+46 ns (conversion closure
  plus canonicality); the surface-callback entry below brings
  it to roughly plain cost (~5 ns/call, ratio 0.85--1.04 in
  two same-session runs, zero allocations). A `Vec[Nat, n]` callback domain validates
  per invocation at ~11 ns/element of slope -- steeper than the
  data-position scan, because the argument is scanned at entry
  and again at the invocation. When the checked body only
  invokes a callback and it never escapes, the direct entry
  inlines the adapter's validation at each call site instead of
  allocating a closure environment per crossing (below); an
  escaping callback keeps its validating closure.
- **Checked helper chains discharge per call.** `inc3` (three
  checked-body calls to a local helper) is ~14 ns vs 3.7 ns plain
  (29 ns before checked-body discharge): internal calls select
  the private body entry, so only the outer checked entry
  validates.
- **Generics are plain Nim generics.** `swap[int, int]` 1.0x,
  generic composition 1.23x, `mapOption[int, int]` 2.2x
  (+7 ns, eliminator lowering). Instantiation duplication is
  linear and ordinary: swap+mapOption at k = 1/2/4/8 distinct
  types give 5/9/17/33 matching symbols and 108/109/131/147 KB
  binaries -- roughly 4 symbols and ~5.6 KB per type pair, the
  same shape as hand-written Nim generics. No specialization
  blowup beyond the instantiation count itself.
- **Indexed-family validation is the expensive boundary, now
  ~13 ns/node** for `passAny` over a `Flag[true]` wrap chain
  (26 ns at depth 1, 1.33 us at depth 100; ~7.5x the plain
  baseline at depth 100, which does not traverse). It originally
  measured ~280 ns/node (~150x a hand-written recursive index
  check). The mechanism was not descriptor interpretation -- the
  generated validators are already specialized per family. Every
  node of every walk heap-allocated the descriptor tables as seq
  literals (`@[0, 1, -1]`, `@[0, 0, 1]`), a typed call paid four
  walks (typed guard and direct entry, argument and result), and
  the generic node accessors did not inline. Descriptor tables
  now emit as array literals, the accessors and shallow
  validators are `{.inline.}`, and the typed wrapper selects the
  private body entry when its guard discharged every indexed
  obligation, so a typed crossing pays two walks (guard argument
  and result), the same as a direct crossing; that reached
  ~68 ns/node. The remaining cost was not the descriptor dispatch
  it was recorded as: the generated validator bound each
  recursive child to a `let`, copying the ref, and the copy's
  move/destroy pair ran ORC cycle marking (`nimMarkCyclic`,
  `eqdestroy`) per node per walk; the shallow validator's child
  loop copied every slot the same way. The child and payload
  accessors now return by reference, generated validators pass
  the child accessor straight to the recursive call (borrowing),
  the shallow loops index slots without binding copies, eliminator
  folds bind one owned child copy for the method field and borrow
  it for the recursion, and the family identity is a compile-time
  FNV hash int instead of the long source-path key string
  memcmp-ed twice per node. Same-session slope: ~74 -> ~13
  ns/node. Pinned in
  `test_indexed_family_validation_authority.nim`.
- **Net allocation retention is zero** in identity, Bool-rebuild,
  and fold cases over 100k calls (occupied-memory delta 0 B).
  Allocation counts per call are measured separately, below.

## Allocation counts per boundary shape

Measured with the Nim allocator's own statistics
(`-d:nimAllocStats`, `getAllocStats`): allocator calls per
invocation, plain vs Eponym side of the same case. Counts are
exact integers per call for a fixed generated-code shape --
identical across back-to-back runs, unlike timings -- which is
what makes them the stable part of the baseline. Representative
rows (full set in the baseline file):

| Shape | Plain allocs/call | Eponym allocs/call |
| --- | ---: | ---: |
| Vec fold bodies (`vecIntSum`, `vecNatSum`, Bool count direct, tail folds), any size > 0 | 0 | 0 |
| Bool count typed (rebuild in) | 0 | 1 |
| Identity `Vec[Int, n]` return | 1 | 1 |
| Identity `Vec[Bool, n]` typed (rebuild in + out) | 1 | 2 |
| Nested identity `Vec[Option[Vec[Int, 3]], m]` | m + 1 | m + 1 |
| Nested `Vec[Vec[Nat, 3], m]` identity (lvalue) | m + 1 | m + 1 |
| Nested `Vec[Vec[Nat, 3], m]` identity (temporary; count is construction) | m + 1 | m + 1 |
| Nested read-only scan `Vec[Vec[Nat, 3], m]` (inner-head sum) | 0 | 0 |
| Dependent Sigma / record projection (validation scan) | 0 | 0 |
| `Nat -> Nat` callback invocation | 0 | 0 |
| `Bool -> Bool` callback, typed | 0 | 0 |
| `Vec[Nat, n]` callback domain invocation | 0 | 1 |
| Generics (`swap`, `comp`, `mapOption`, helper chain) | 0 | 0 |
| Indexed-family validation (`passAny`, any depth) | 0 | 0 |

Reading: validation is allocation-free everywhere measured --
scalar scans, dependent Sigma/record checks, and indexed-family
descriptor walks allocate nothing per call. Allocations sit
exactly where a carrier is rebuilt or copied: Bool-as-int
conversion (one per direction), identity returns (the seq copy,
same as plain), nested identity (outer plus one per inner seq,
same as plain where plain actually copies), and the remaining
callback crossing: the `sink` copy of a Vec argument handed to a
host callback, which protects the caller's buffer from callback
mutation. The typed Bool conversion closure is gone for the
scalar invoke-only shape (below).

The counts originally exposed one redundant-work candidate:
every Vec-fold crossing allocated once where plain allocates
zero, at any size -- the quantity-1 `seq` formal was `sink`, so
the typed wrapper `eqcopy`d the Vec argument before the fold
even when the body only reads. Fixed: a quantity-1 `seq`
parameter is `sink` only when the generated body needs
ownership (returns or stores the buffer, passes it to a callee,
lifts it into a mutable chain, captures it, concatenates onto
it, or calls host code); a read-only body borrows the formal,
and the fold scrutinee binding is a `{.cursor.}` let. Vec-fold
crossings now allocate zero, matching plain; the Bool typed
crossing still allocates once for the `seq[bool]` -> `seq[int]`
rebuild, and identity returns still copy once, as plain does.
Pinned in `tests/test_vec_borrow_boundary.nim`; baseline
regenerated.

Callback crossings originally allocated one closure environment
for the invocation adapter (`Nat -> Nat` 1, Bool typed 2 with
the conversion closure, Vec domain 3 with the checked-argument
seq copy). Fixed for the invoke-only case: when every use of
the adapted callable in the generated body is a direct call,
the direct entry inlines the adapter's validation at each call
site (capped at eight) and drops the closure; an unused
callback drops its adapter, and an escaping callback keeps it.
The validation-only checked argument is a `{.cursor.}` let, so
it no longer eqcopies a seq argument per invocation. Counts
then: Nat 0, Bool typed 1 (the typed wrapper's conversion
closure), Vec domain 1 (the `sink` copy). Pinned in
`tests/test_callback_adapter_inline.nim`; baseline callback
rows regenerated.

The remaining Bool typed allocation was the typed wrapper's
conversion closure: the wrapper took `proc(bool): bool` and
built a `proc(int): int` closure capturing it for the direct
entry. Codegen now also emits a private surface-callback
entry for a scalar Bool-as-int callback argument
(`Bool`/`Nat`/`Int`/unit leaves, at least one Bool-as-int)
when every other obligation is wrapper-discharged: the entry
takes the callback at its surface spelling and inlines the
leaf conversions at each invoke site -- Bool arguments
convert canonical int to bool, a Bool result converts back
to a canonical int, a Nat result validates nonnegativity,
exactly the obligations the conversion closure plus the
invocation adapter discharged between them. The wrapper
passes the host callback through unwrapped. An escaping
callback (returned, stored, passed to another definition,
recursively passed on) or a container/nested callback leaf
keeps the conversion closure. Count now: Bool typed 0,
matching plain. Pinned in
`tests/test_bool_callback_surface_entry.nim`; the baseline
`applyBool typed` row regenerated (the `Vec[Bool]` rebuild
rows are unchanged: one allocation per direction is the
carrier conversion).

Nested identity originally read as plain 0 vs Eponym m + 1; the
plain side was a tuple literal the compiler elided, not a proc
call. Against a plain identity proc the counts match at m + 1
(one deep copy of an lvalue argument, as value semantics
requires). Two real deep copies sat behind that row, both fixed:
the typed wrapper's formal was not `sink`, so a temporary
argument deep-copied at the wrapper before moving into the
direct entry (22 vs 11 allocations at m = 10, construction
included) -- the wrapper now mirrors the direct entry's `sink`
formal for unadapted `seq` arguments, and a temporary moves
through both; and a read-only nested fold bound each inner row
by value, deep-copying it per step (m allocations) -- the fold
and `optionElim` element binders now borrow a seq-carrying
element with a `{.cursor.}` let when the step body only reads
through it, under the same conservative ownership analysis that
decides `sink` formals, so the nested scan allocates zero. An
escaping, stored, or captured element keeps the owning copy.
Pinned in `tests/test_nested_vec_borrow.nim`; baseline
regenerated with the plain-proc comparison and the new scan and
temporary rows.

## `vecElim` folds avoid unused tail copies

Before the #950 fix, generated `vecElim` code copied `xs[k+1..^1]`
at every step even when the cons-case body did not use its tail
binder. That made simple sum/length folds quadratic. On the same
Nim 2.4.0 release benchmark driver, one run on this shared-CPU
VM measured:

| Input length | Int sum before | Int sum after | Nat sum before | Nat sum after |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 183 ns | 25 ns | 246 ns | 94 ns |
| 100 | 4.80 us | 110 ns | 5.43 us | 834 ns |
| 400 | 75.7 us | 389 ns | 82.2 us | 3.09 us |

The plain Nim sums were 6, 49, and 156 ns (Int) at those sizes.
The optimized generated fold is now linear when the body leaves its
tail binder unused; the Nat case also validates its input in one
linear scan. This comparison is one run per revision, so use it as
shape and scale evidence rather than a stable performance claim.

When a body inspects the tail only as an eliminator scrutinee, the
tail binder now binds a zero-copy borrowed suffix window
(`EponymSeqView`: pointer + offset + total; a seq-carrying view would
copy the payload under Nim value semantics, which is why the window
borrows) instead of slicing per step, and a pure cons body using
neither accumulator nor tail compiles to the outermost step alone.
Same-session probe (release, median shape as above; values checked
identical before/after):

| Shape | n=100 before | n=400 before | n=1600 before | n=100 after | n=400 after | n=1600 after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Adjacent-head fold | 12.1 us | 166 us | 2.42 ms | 0.37 us | 1.5 us | 6.6 us |
| Nested tail fold | 13.6 us | 192 us | 2.87 ms | 7.7 us | 117 us | 1.79 ms |

The adjacent-head fold is now linear (~4 ns/element at n=1600, the
boundary plus one head read per step). The nested tail fold remains
quadratic -- that is its algorithm (it folds every suffix) -- but the
suffix-copy term is gone: the quadratic coefficient drops from
~1.12 to ~0.70 ns/element^2. Tail uses that need the `seq` carrier
(escape, defined-function/callback argument, lambda capture,
function-valued folds) still materialize per step. Both shapes are
in the bench driver (`adjHeads`, `tailSums`); semantics and
wrong-length rejection pinned in `tests/test_vec_tail_view.nim`.

## Compile time and code size

Cold-nimcache compile of the driver (two eponymBlocks, ~25
checked definitions): ~12-18 s on this shared-CPU VM, 237 KB binary. Most of that is
macro-time elaboration of the blocks plus the Nim backend; the
generic-variant compiles above show the marginal cost per
instantiation type is small once the block is elaborated.

## Stale claims check

Gate 4 asks to update stale benchmark claims about logistic
execution. A grep of `docs/*.md`, `README.md`, and
`bench/README.md` found no numeric logistic performance claim
(no ratios, ms, or "faster" figures) to update; the logistic
material describes representation and checking only.

## Remainder

- The Vec-callback adapter slope: measure again after any fix,
  same driver, and regenerate the baseline. (The Vec-argument
  wrapper copy candidate is fixed and re-measured above.)
  (The record double scan candidate is fixed and re-measured
  above; scrutinee-only tail inspection no longer copies
  suffixes, above.)
- A stable-machine baseline before any timing number becomes a
  gate; the checked-in baseline is exact for allocation counts
  and a same-machine drift alarm for ratios. Structural
  emitted-code tests remain the enforced layer.
