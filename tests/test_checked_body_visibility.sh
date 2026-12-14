#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

cache=${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-ci}-body-visibility
consumer_bin=${TMPDIR:-/tmp}/eponym-checked-body-consumer-$$
log=$(mktemp)
trap 'rm -f "$log" "$consumer_bin"' EXIT

nim c -r --nimcache:"$cache" --hints:off --path:src --path:src/eponym \
  --path:tests/fixtures -o:"$consumer_bin" \
  tests/fixtures/checked_body_visibility_consumer.nim

if nim c --nimcache:"$cache" --hints:off --path:src --path:src/eponym \
    --path:tests/fixtures tests/fixtures/checked_body_visibility_consumer_bad.nim \
    >"$log" 2>&1; then
  echo "an importing Nim module could call the unchecked body entry" >&2
  exit 1
fi
if ! grep -Fq "eponymCompiledRepr_classifyFlag_body" "$log"; then
  cat "$log" >&2
  echo "consumer failed for an unexpected reason" >&2
  exit 1
fi
echo "ok: importing callers see only the checked representation entry"
