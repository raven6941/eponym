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

check_reject tests/runtime_indexed_family_elim_reject_scrutinee.nim \
  "runtimeIndexedFamily listElim index scrutinee must be a direct constructor payload field or a compound payload"
check_reject tests/runtime_indexed_family_payload_reject_user_ctor.nim \
  "has an implemented or erased payload binder"
echo "ok: descriptor eliminator/payload indices reject lambda scrutinee and user-constructor payload shapes by name"
