#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

cache=${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-mutual-group-negative}
log=$(mktemp)
trap 'rm -f "$log"' EXIT

if nim c --nimcache:"$cache" --hints:off --path:src --path:src/eponym \
    tests/runtime_mutual_family_group_value_motive.nim >"$log" 2>&1; then
  echo "expected mutual fold with scrutinee-value motive to fail" >&2
  exit 1
fi
if ! grep -Fq "definition 'valueMotiveFold' checked successfully, but checking is not code generation" "$log"; then
  cat "$log" >&2
  echo "compile failed for an unexpected reason" >&2
  exit 1
fi
echo "ok: direct mutual folds reject scrutinee-value motives"
