#!/bin/sh
# Negative fixtures (#805): array/seq Vec representation crossings at
# callback positions fail closed naming the no-O(n)-conversion rule and
# the runtime-length alternative, with the shared plan-path suffix; no
# adapter copy is inserted.
set -eu
cd "$(dirname "$0")/.."

cache=${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-array-seq-callback-negative}
log=$(mktemp)
trap 'rm -f "$log"' EXIT

check_rejected() {
  fixture=$1
  expected=$2
  if nim c --nimcache:"$cache" --hints:off --path:src --path:src/eponym \
      "tests/$fixture" >"$log" 2>&1; then
    echo "expected $fixture to fail" >&2
    exit 1
  fi
  if ! grep -Fq "$expected" "$log"; then
    cat "$log" >&2
    echo "$fixture failed for an unexpected reason" >&2
    exit 1
  fi
  if ! grep -Fq "[runtime path:" "$log"; then
    cat "$log" >&2
    echo "$fixture omitted the runtime plan path" >&2
    exit 1
  fi
  # The generic runtimeType/codec advice cannot fix a representation
  # crossing and must not follow a self-explaining reason.
  if grep -Fq "Add a runtimeType mapping" "$log"; then
    cat "$log" >&2
    echo "$fixture carried irrelevant generic advice" >&2
    exit 1
  fi
  echo "ok: $fixture rejected by name"
}

check_rejected array_seq_into_callback.nim \
  "Vec value crosses between array and seq-based callback representations without a coercion: callbacks stay seq-based while a literal/static-length first-order Vec crosses as a Nim array, and no O(n) array/sequence conversion is inserted at any boundary: construction sites select the expected shape, but an existing Vec value cannot change representation; denoting the length at runtime"
check_rejected array_seq_static_into_callback.nim \
  "Vec value crosses between array and seq-based callback representations without a coercion"
check_rejected array_seq_returned_callback.nim \
  "Vec value crosses between array and seq-based callback representations without a coercion"
check_rejected array_seq_callback_result.nim \
  "existing Vec value crosses between array and seq representations in a definition result without a coercion: no O(n) array/sequence conversion is inserted at any boundary: construction sites select the expected shape"
