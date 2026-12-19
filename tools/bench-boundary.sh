#!/bin/sh
# bench-boundary.sh — Gate 4 boundary-cost measurements (#581).
#
# Dev-only measurement instrument (NOT a CI gate, #432 precedent):
# deliberately absent from tools/ci-local.sh and every workflow.
# Runs the runtime driver (tools/bench_boundary_costs.nim), then
# measures Nim compile time and generated code size for the driver
# and for generic-instantiation variants (one helper instantiated at
# k types, and a generic helper chain), to detect specialization
# duplication. Numbers are same-machine evidence, not verdicts;
# ratios against the plain-Nim baseline in the driver are the
# reported quantity (docs/boundary-costs.md).
#
# Usage: sh tools/bench-boundary.sh [--compare=<baseline.json>]
#        sh tools/bench-boundary.sh --write-baseline=<path>
# With arguments, they are forwarded to the driver and the generic
# instantiation scaling section is skipped. The checked-in baseline
# is tools/bench_boundary_baseline.json; compare is a dev instrument,
# not a gate (allocation counts exact, ratio drift tolerance).

set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.nimble/bin:$PATH"
P="--path:src --path:src/eponym"
TMP="${TMPDIR:-/tmp}/eponym-bench-boundary"
mkdir -p "$TMP"

echo "### compile driver (cold nimcache)"
rm -rf "$TMP/nimcache"
start=$(date +%s.%N)
nim c -d:release -d:nimAllocStats --hints:off $P --nimcache:"$TMP/nimcache" \
  -o:"$TMP/bench_boundary_costs" tools/bench_boundary_costs.nim
end=$(date +%s.%N)
echo "driver compile: $(awk -v a="$start" -v b="$end" 'BEGIN{printf "%.2f", b-a}')s, binary $(wc -c < "$TMP/bench_boundary_costs") bytes"

echo "### runtime"
if [ "$#" -gt 0 ]; then
  "$TMP/bench_boundary_costs" "$@"
  exit $?
fi
"$TMP/bench_boundary_costs"

echo "### generic instantiation scaling (swap/mapOption at k types)"
for k in 1 2 4 8; do
  src="$TMP/generic_$k.nim"
  {
    echo 'import std/options'
    echo 'import eponym_mac'
    echo 'eponymBlock:'
    echo '  import "'"$PWD"'/lib/nat.ep"'
    echo '  import "'"$PWD"'/lib/bool.ep"'
    echo '  import "'"$PWD"'/lib/option.ep"'
    echo '  runtimeType(Nat, int)'
    echo '  runtimeType(Bool, int)'
    echo '  runtimeOption(Option)'
    echo '  proc swap[A: Univ, B: Univ](p: Sig(A, B)): Sig(B, A) = (snd p, fst p)'
    echo '  proc mapOption[A: Univ, B: Univ](f: Pi(x: A, B), o: Option[A]): Option[B] ='
    echo '    optionElim[A, lam(z: Option[A]) => Option[B]](none[B](), lam(x: A) => some[B](f x), o)'
    echo '  requireCompiled()'
    echo 'var sink = 0'
    # Distinct instantiation types per k (same-type repeats would
    # reuse one instantiation and measure nothing).
    i=0
    while [ "$i" -lt "$k" ]; do
      case "$i" in
        0) t=int; v=1 ;;
        1) t=string; v='"a"' ;;
        2) t=bool; v=true ;;
        3) t=float; v=1.5 ;;
        4) t='seq[int]'; v='@[1]' ;;
        5) t='seq[string]'; v='@["a"]' ;;
        6) t='Option[int]'; v='some(1)' ;;
        7) t='(int, int)'; v='(1, 2)' ;;
      esac
      echo "echo swap[$t, int](($v, 2))[1]"
      echo "echo mapOption[$t, int](proc(x: $t): int = 1, some($v)).get"
      i=$((i + 1))
    done
    echo 'echo sink'
  } > "$src"
  rm -rf "$TMP/nimcache_g$k"
  start=$(date +%s.%N)
  nim c -d:release --hints:off $P --nimcache:"$TMP/nimcache_g$k" \
    -o:"$TMP/generic_$k" "$src" >/dev/null 2>&1
  end=$(date +%s.%N)
  syms=$(nm "$TMP/generic_$k" 2>/dev/null | grep -c -i 'swap\|mapOption' || true)
  echo "k=$k compile: $(awk -v a="$start" -v b="$end" 'BEGIN{printf "%.2f", b-a}')s, binary $(wc -c < "$TMP/generic_$k") bytes, swap/mapOption symbols: $syms"
done

echo "bench-boundary.sh done. Ratios, not absolutes, are the evidence."
