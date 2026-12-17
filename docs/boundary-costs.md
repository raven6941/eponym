# Boundary costs (Gate 4 of #581)

What the checked Eponym -> Nim boundary costs over plain Nim doing
the same body work, measured 2026-12-15 on the shared-CPU VM
(Nim 2.4.0, `-d:release`). Driver: `tools/bench_boundary_costs.nim`,
runner: `sh tools/bench-boundary.sh`. Dev-only instrument, not a CI
gate (#432 precedent); timings are reported evidence until a stable
baseline exists, per Gate 4.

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
  rebuilds (in and out). The direct `seq[int]` entry pays only
  the canonicality scan instead. Callers who cross repeatedly
  should stay on the direct carrier.
- **Callback invocation adapters are fixed-cost plus scan.**
  `Nat -> Nat` callback: +34 ns/call over plain (9.2x on a
  trivial body). `Bool -> Bool` typed: +61 ns (conversion both
  ways plus canonicality). A `Vec[Nat, n]` callback domain
  validates per invocation at ~12.5 ns/element of slope --
  steeper than the data-position scan; the adapter rebuilds or
  re-walks more than the direct entry does. Recorded as a
  redundant-work candidate.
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
  That measures retention, not allocation count: the Bool
  rebuild and identity seq return do allocate per call and free
  on scope exit. Allocation counting needs an instrumented
  allocator and is not claimed here.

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

- Allocation counts (not just net retention) via an instrumented
  allocator.
- The Vec-callback adapter slope: measure again after any fix,
  same driver. (The record double scan candidate is fixed and
  re-measured above; scrutinee-only tail inspection no longer
  copies suffixes, above.)
- A stable-machine baseline before any of these numbers become
  a gate; structural emitted-code tests remain the enforced
  layer.
