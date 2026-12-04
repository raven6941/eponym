#!/usr/bin/env bash
# Issue #591: run the checked reversal-step profiler in three fresh processes.
set -euo pipefail

repo="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"

# Match the onboarding toolchain when it is present in the cloud workspace.
if [ -x /workspace/.eponym-home/.nimble/bin/nim ]; then
  export HOME=/workspace/.eponym-home
fi
export PATH="$HOME/.nimble/bin:$PATH"

nim_cache="$(mktemp -d "${TMPDIR:-/tmp}/eponym-reversal-profile.XXXXXX")"
trap 'rm -rf "$nim_cache"' EXIT

nim c --hints:off -d:elabProfile \
  --path:"$repo/src" --path:"$repo/src/eponym" \
  --nimcache:"$nim_cache/nimcache" \
  -o:"$nim_cache/profile_reversal_steps" \
  "$repo/tools/profile_reversal_steps.nim"

for session in 1 2 3; do
  echo "=== fresh profiling session $session/3 ==="
  (cd "$repo" && "$nim_cache/profile_reversal_steps")
done
