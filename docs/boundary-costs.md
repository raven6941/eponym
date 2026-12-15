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
- **Dependent record validation costs ~2x the Sigma scan**
  (slope 5.6 ns/element, `SizedRec` vs the identical Sigma
  shape). That factor of two is consistent with the typed guard
  and the direct entry each scanning the dependent field.
  Recorded as a redundant-work candidate for a later slice;
  not fixed here (Gate 4 measures before optimizing).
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
  re-walks more than the direct entry does. Candidate for the
  same later look as the record double scan.
- **Checked helper chains re-validate per call.** `inc3` (three
  checked-body calls to a local helper) is 29 ns vs 3.7 ns
  plain: each call to a local definition goes through its
  checked entry. This is the known checked-body discharge
  candidate (migration table row 4); import-origin callees
  already select the private body entry.
- **Generics are plain Nim generics.** `swap[int, int]` 1.0x,
  generic composition 1.23x, `mapOption[int, int]` 2.2x
  (+7 ns, eliminator lowering). Instantiation duplication is
  linear and ordinary: swap+mapOption at k = 1/2/4/8 distinct
  types give 5/9/17/33 matching symbols and 108/109/131/147 KB
  binaries -- roughly 4 symbols and ~5.6 KB per type pair, the
  same shape as hand-written Nim generics. No specialization
  blowup beyond the instantiation count itself.
- **Indexed-family validation is the expensive boundary:**
  ~280 ns/node slope for `passAny` over a `Flag[true]` wrap
  chain (0.21 us at depth 1, 28.5 us at depth 100), ~150x a
  hand-written recursive index check. The descriptor validator
  walks metadata per node; this is the first place to look if
  indexed families enter a hot path.
- **Net allocation retention is zero** in identity, Bool-rebuild,
  and fold cases over 100k calls (occupied-memory delta 0 B).
  That measures retention, not allocation count: the Bool
  rebuild and identity seq return do allocate per call and free
  on scope exit. Allocation counting needs an instrumented
  allocator and is not claimed here.

## Body cost is not boundary cost: vecElim folds are quadratic

The sum folds (`vecElim` over `Vec[Int/Nat/Bool, n]`) run
26 ns/element at n = 10, 83 at n = 100, 274 at n = 400, 670 at
n = 1000 -- per-element cost linear in n, total O(n^2), against
~0.6 ns/element for a plain loop. The Nat validation scan
(~2.7 ns/element, above) is noise inside this. The eliminator
lowering copies the tail seq per step. Destination-passing
shapes (the #331 DPS work, `bench/bench_runtime_dps_vec.nim`)
exist for cons-rebuild folds; a plain accumulator fold over a
runtime Vec should not be quadratic, and fixing the tail copy
(or routing accumulator folds to an index loop) is worth more
than any boundary micro-optimization measured here. Recorded,
not fixed in this slice.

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
- The two redundant-work candidates above (record double scan,
  Vec-callback adapter slope) and the vecElim tail copy: measure
  again after any fix, same driver.
- A stable-machine baseline before any of these numbers become
  a gate; structural emitted-code tests remain the enforced
  layer.
