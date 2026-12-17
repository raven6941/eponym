## Gate 4 boundary-cost measurements (#581): what the checked
## Eponym -> Nim boundary costs over plain Nim doing the same body
## work, per position kind. Dev-only measurement instrument, NOT a
## CI gate (issue #432 precedent): deliberately absent from
## tools/ci-local.sh and every workflow.
##
## Method: same-session plain-Nim baseline for every case; median of
## 7 batches; ratios are the reported quantity (absolute ns/call on
## a shared-CPU VM drift between sessions -- see AGENTS.md
## benchmarking discipline). Bodies are deliberately trivial
## (identity / length / projection) so the boundary -- validation
## scans, conversion rebuilds, invocation adapters -- is the cost
## being measured, not the checked computation.
##
## Build/run: sh tools/bench-boundary.sh
##   (nim c -d:release --path:src --path:src/eponym \
##     tools/bench_boundary_costs.nim)

import std/[algorithm, monotimes, options, sequtils, strformat, times]
import eponym_mac
import eponym_embed

type Sized = object
  length: int
  values: seq[int]

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  postulate(Int, Univ)
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  record(SizedRec):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(SizedRec, Sized)

  # Identity transport, no scalar domain to validate (Int payload).
  proc idVecInt(n: Nat, xs: Vec[Int, n]): Sig(Nat, Vec[Int, n]) = (n, xs)
  # Sum folds: boundary validation scan + body fold, vs plain fold.
  # (An unused xs would be quantity-erased and dropped entirely.)
  proc vecIntSum(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt y ih, n, xs)
  proc vecNatSum(n: Nat, xs: Vec[Nat, n]): Nat =
    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Nat) => lam(tail: Vec[Nat, i]) =>
        lam(ih: Nat) => add y ih, n, xs)
  # Bool-as-int: typed surface seq[bool] rebuilds; direct seq[int]
  # validates canonicality elementwise.
  proc vecBoolCount(n: Nat, xs: Vec[Bool, n]): Nat =
    vecElim[Bool, lam(i: Nat) => lam(ys: Vec[Bool, i]) => Nat](
      zero, lam(i: Nat) => lam(y: Bool) => lam(tail: Vec[Bool, i]) =>
        lam(ih: Nat) => boolElim(lam(u: Bool) => Nat) (suc ih) ih y,
      n, xs)
  proc idVecBool(n: Nat, xs: Vec[Bool, n]): Sig(Nat, Vec[Bool, n]) = (n, xs)
  # Tail-inspecting folds: adjacent-head (linear with tail view +
  # head-only shortcut) and nested tail fold (quadratic algorithm,
  # no suffix-copy term).
  proc adjHeads(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt(ih, addInt(y,
          vecElim[Int, lam(j: Nat) => lam(zs: Vec[Int, j]) => Int](
            0, lam(j: Nat) => lam(z: Int) => lam(t2: Vec[Int, j]) =>
              lam(ih2: Int) => z, i, tail))), n, xs)
  proc tailSums(n: Nat, xs: Vec[Int, n]): Int =
    vecElim[Int, lam(i: Nat) => lam(ys: Vec[Int, i]) => Int](
      0, lam(i: Nat) => lam(y: Int) => lam(tail: Vec[Int, i]) =>
        lam(ih: Int) => addInt(ih,
          vecElim[Int, lam(j: Nat) => lam(zs: Vec[Int, j]) => Int](
            0, lam(j: Nat) => lam(z: Int) => lam(t2: Vec[Int, j]) =>
              lam(ih2: Int) => addInt(z, ih2), i, tail)), n, xs)
  # Identity nested data: Vec[Option[Vec[Int, 3]], m] transport.
  # (List would be the same shape; list.ep + vec.ep in one block
  # collide on nil/cons -- qualified imports, #898.)
  proc idNested(m: Nat, xs: Vec[Option[Vec[Int, 3]], m]):
      Sig(Nat, Vec[Option[Vec[Int, 3]], m]) = (m, xs)
  proc nestedNatId(m: Nat, xs: Vec[Vec[Nat, 3], m]): Sig(Nat, Vec[Vec[Nat, 3], m]) = (m, xs)
  # Dependent Sigma / record: length validated against earlier value.
  proc packLen(p: Sig(n: Nat, Vec[Nat, n])): Nat = fst p
  proc recLen(r: SizedRec): Nat = r.length
  # Callbacks: plain Nat (no validation obligation), Bool (adapter
  # validates/converts per invocation).
  proc applyNat(f: Nat -> Nat, x: Nat): Nat = f(x)
  proc applyBool(f: Bool -> Bool, b: Bool): Bool = f(b)
  proc applyVecCb(n: Nat, f: Pi(xs: Vec[Nat, n], Nat),
                  xs: Vec[Nat, n]): Nat = add (f xs) (add n zero)
  # Generics: one Nim generic proc per definition.
  proc swap[A: Univ, B: Univ](p: Sig(A, B)): Sig(B, A) =
    (snd p, fst p)
  proc mapOption[A: Univ, B: Univ](f: Pi(x: A, B), o: Option[A]):
      Option[B] =
    optionElim[A, lam(z: Option[A]) => Option[B]](
      none[B](), lam(x: A) => some[B](f x), o)
  proc comp[A: Univ, B: Univ, C: Univ](f: Pi(x: B, C),
      g: Pi(x: A, B), x: A): C = f(g(x))
  proc incNat(x: Nat): Nat = suc(x)
  proc inc3(x: Nat): Nat = incNat(incNat(incNat(x)))
  requireCompiled()

eponymBlock:
  import "../tests/fixtures/runtime_indexed_family_bool.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamily(Flag)
  requireCompiled()
  proc mkOn(x: Nat): Flag[true] = flagOn(x)
  proc mkWrap(b: Bool, c: Flag[b]): Flag[b] = flagWrap(b, c)
  proc passAny(b: Bool, v: Flag[b]): Flag[b] = v

# ---- plain Nim baselines: same body work, no boundary obligations
proc plainIdVecInt(n: int, xs: seq[int]): (int, seq[int]) = (n, xs)
proc plainVecSum(n: int, xs: seq[int]): int =
  for x in xs: result += x
proc plainAdjHeads(n: int, xs: seq[int]): int =
  for k in 0 ..< xs.len:
    result += xs[k] + (if k + 1 < xs.len: xs[k + 1] else: 0)
proc plainVecBoolCount(n: int, xs: seq[bool]): int =
  for b in xs: result += ord(b)
proc plainIdVecBool(n: int, xs: seq[bool]): (int, seq[bool]) = (n, xs)
proc plainIdNested(m: int, xs: seq[Option[seq[int]]]):
    (int, seq[Option[seq[int]]]) = (m, xs)
proc plainPackLen(p: (int, seq[int])): int = p[0]
proc plainRecLen(r: Sized): int = r.length
proc plainApplyNat(f: proc(x: int): int {.closure.}, x: int): int = f(x)
proc plainApplyBool(f: proc(b: bool): bool {.closure.}, b: bool): bool =
  f(b)
proc plainSwap[A, B](p: (A, B)): (B, A) = (p[1], p[0])
proc plainMapOption[A, B](f: proc(x: A): B {.closure.},
                          o: Option[A]): Option[B] =
  if o.isSome: some(f(o.get)) else: none(B)

type PlainNode = ref object
  index: int
  child: PlainNode
proc plainPassAny(index: int, v: PlainNode): PlainNode =
  # Mirror of descriptor validation: walk the chain checking each
  # node's stored index against the expected one.
  var cur = v
  while cur != nil:
    doAssert cur.index == index
    cur = cur.child
  v

var sink: int

proc bench(name: string, size: int, iters: int,
           plain: proc(): int {.closure.},
           eponym: proc(): int {.closure.}) =
  ## Median ns/call over 7 batches each; ratio eponym/plain.
  proc medianNs(body: proc(): int {.closure.}): float =
    var samples: seq[float]
    for rep in 0 ..< 7:
      let t0 = getMonoTime()
      var acc = 0
      for i in 0 ..< iters:
        acc += body()
      let dt = (getMonoTime() - t0).inNanoseconds.float
      sink += acc
      samples.add dt / iters.float
    samples.sort()
    samples[samples.len div 2]
  # Warmup both paths once (page-in, branch predictors).
  sink += plain() + eponym()
  let p = medianNs(plain)
  let e = medianNs(eponym)
  echo &"{name:<34} size={size:<6} plain={p:9.1f}ns " &
       &"eponym={e:9.1f}ns ratio={e / p:6.2f}x"

proc allocDelta(name: string, iters: int,
                body: proc(): int {.closure.}) =
  ## Net occupied-memory change over a batch (allocations that are
  ## freed within the batch net to ~0; a growing delta is retention,
  ## not allocation count -- reported as such).
  sink += body()
  let before = getOccupiedMem()
  var acc = 0
  for i in 0 ..< iters:
    acc += body()
  sink += acc
  let delta = getOccupiedMem() - before
  echo &"alloc-net {name:<28} iters={iters} delta={delta}B " &
       &"({delta.float / iters.float:.2f} B/call net)"

when isMainModule:
  echo "== identity transport / validation scans (length bodies) =="
  for size in [0, 10, 100, 400]:
    let xs = newSeqWith(size, 1)
    let iters = max(2000, 2_000_000 div max(size, 1))
    bench("vecIntSum (no scan)", size, iters,
      proc(): int = plainVecSum(size, xs),
      proc(): int = vecIntSum(size, xs))
    bench("vecNatSum (Nat scan+fold)", size, iters,
      proc(): int = plainVecSum(size, xs),
      proc(): int = vecNatSum(size, xs))
    let bs = newSeqWith(size, true)
    let bints = newSeqWith(size, 1)
    bench("vecBoolCount typed (rebuild)", size, iters,
      proc(): int = plainVecBoolCount(size, bs),
      proc(): int = vecBoolCount(size, bs))
    bench("vecBoolCount direct (canon scan)", size, iters,
      proc(): int = plainVecSum(size, bints),
      proc(): int = eponymCompiledRepr_vecBoolCount(size, bints))
  echo "== tail-inspecting folds (tail view) =="
  for size in [100, 400, 1600]:
    let xs = newSeqWith(size, 1)
    let iters = max(200, 2_000_000 div max(size, 1))
    bench("adjHeads (tail view)", size, iters,
      proc(): int = plainAdjHeads(size, xs),
      proc(): int = adjHeads(size, xs))
    bench("tailSums (nested tail fold)", size, max(20, iters div 50),
      proc(): int = plainVecSum(size, xs),
      proc(): int = tailSums(size, xs))
  echo "== identity return (seq copy on both sides) =="
  for size in [10, 100, 1000]:
    let xs = newSeqWith(size, 1)
    let bs = newSeqWith(size, true)
    let iters = max(2000, 2_000_000 div size)
    bench("idVecInt", size, iters,
      proc(): int = plainIdVecInt(size, xs)[1].len,
      proc(): int = idVecInt(size, xs)[1].len)
    bench("idVecBool typed (2 rebuilds)", size, iters,
      proc(): int = plainIdVecBool(size, bs)[1].len,
      proc(): int = idVecBool(size, bs)[1].len)
  echo "== nested identity / nested scan =="
  for size in [10, 100, 1000]:
    var nested: seq[Option[seq[int]]]
    var rows: seq[seq[int]]
    for i in 0 ..< size:
      nested.add some(@[1, 2, 3])
      rows.add @[1, 2, 3]
    let iters = max(2000, 2_000_000 div size)
    bench("idNested Vec[Option[Vec]]", size, iters,
      proc(): int = plainIdNested(size, nested)[1].len,
      proc(): int = idNested(size, nested)[1].len)
    bench("nestedNatId Vec[Vec[Nat,3]]", size, iters,
      proc(): int = (size, rows)[1].len,
      proc(): int = nestedNatId(size, rows)[1].len)
  echo "== dependent Sigma / record =="
  for size in [10, 100, 1000]:
    let xs = newSeqWith(size, 1)
    let pack = (size, xs)
    let rec = Sized(length: size, values: xs)
    let iters = max(2000, 2_000_000 div size)
    bench("packLen Sig(n,Vec[Nat,n])", size, iters,
      proc(): int = plainPackLen(pack),
      proc(): int = packLen(pack))
    bench("recLen SizedRec", size, iters,
      proc(): int = plainRecLen(rec),
      proc(): int = recLen(rec))
  echo "== callbacks (per invocation) =="
  let incCb = proc(x: int): int = x + 1
  let notCb = proc(b: bool): bool = not b
  bench("applyNat", 1, 2_000_000,
    proc(): int = plainApplyNat(incCb, 41),
    proc(): int = applyNat(incCb, 41))
  bench("applyBool typed", 1, 2_000_000,
    proc(): int = ord(plainApplyBool(notCb, true)),
    proc(): int = ord(applyBool(notCb, true)))
  for size in [10, 100]:
    let xs = newSeqWith(size, 1)
    let lenCb = proc(ys: seq[int]): int = ys.len
    bench("applyVecCb Vec[Nat,n] domain", size, 200_000 div size * 10,
      proc(): int = lenCb(xs) + size,
      proc(): int = applyVecCb(size, lenCb, xs))
  echo "== generics =="
  bench("swap[int,int]", 1, 2_000_000,
    proc(): int = plainSwap[int, int]((1, 2))[0],
    proc(): int = swap[int, int]((1, 2))[0])
  bench("comp[int,int,int] inc,inc", 1, 2_000_000,
    proc(): int = incCb(incCb(41)),
    proc(): int = comp[int, int, int](incCb, incCb, 41))
  bench("inc3 checked helper chain", 1, 2_000_000,
    proc(): int = 41 + 3,
    proc(): int = inc3(41))
  bench("mapOption[int,int]", 1, 2_000_000,
    proc(): int = plainMapOption[int, int](incCb, some(41)).get,
    proc(): int = mapOption[int, int](incCb, some(41)).get)
  echo "== indexed family (chain depth) =="
  for depth in [1, 10, 100]:
    var node = mkOn(1)
    var plain = PlainNode(index: 1)
    for i in 1 ..< depth:
      node = mkWrap(true, node)
      plain = PlainNode(index: 1, child: plain)
    let iters = max(2000, 2_000_000 div depth)
    bench("passAny Flag[true] chain", depth, iters,
      proc(): int = ord(plainPassAny(1, plain) != nil),
      proc(): int = runtimeIndexedFamilyIndex(passAny(true, node)))
  echo "== net allocation retention =="
  let xs100 = newSeqWith(100, 1)
  let bs100 = newSeqWith(100, true)
  allocDelta("idVecInt 100", 100_000,
    proc(): int = idVecInt(100, xs100)[1].len)
  allocDelta("idVecBool typed 100", 100_000,
    proc(): int = idVecBool(100, bs100)[1].len)
  allocDelta("vecNatSum 100", 100_000,
    proc(): int = vecNatSum(100, xs100))
  echo "sink=", sink
