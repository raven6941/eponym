#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

cache=${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-elim-rejects}
log=$(mktemp)
trap 'rm -f "$log"' EXIT

check_reject() {
  module=$1
  expected=$2
  if nim c --nimcache:"$cache" --hints:off --warnings:off \
      --path:src --path:src/eponym "$module" >"$log" 2>&1; then
    echo "expected $module to fail" >&2
    exit 1
  fi
  if ! grep -Fq "$expected" "$log"; then
    cat "$log" >&2
    echo "$module failed for an unexpected reason" >&2
    exit 1
  fi
}

check_reject tests/runtime_indexed_family_elim_reject_tail.nim \
  "runtimeIndexedFamily listElim index step mentions the tail value"
check_reject tests/runtime_indexed_family_elim_reject_compound.nim \
  "runtimeIndexedFamily listElim index scrutinee must be a direct constructor payload field"
check_reject tests/runtime_indexed_family_elim_reject_elem.nim \
  "runtimeIndexedFamily listElim index step mentions an element whose type is not Nat or Bool"
echo "ok: descriptor eliminator indices reject tail/compound/non-scalar-element shapes by name"
