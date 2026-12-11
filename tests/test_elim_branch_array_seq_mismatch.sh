#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

cache=${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-elim-branch-negative}
log=$(mktemp)
trap 'rm -f "$log"' EXIT

if nim c --nimcache:"$cache" --hints:off --path:src --path:src/eponym \
    tests/elim_branch_array_seq_mismatch.nim >"$log" 2>&1; then
  echo "expected eliminator branch array/seq mismatch to fail" >&2
  exit 1
fi
if ! grep -Fq "existing Vec value crosses between array and seq representations in an eliminator 'boolElim' branch result without a coercion" "$log"; then
  cat "$log" >&2
  echo "compile failed for an unexpected reason" >&2
  exit 1
fi
echo "ok: eliminator branch array/seq mismatch rejected by name"
