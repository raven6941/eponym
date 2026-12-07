#!/bin/sh
# Exercise refinement verification in a fresh consumer source tree without
# producer worktree state or a .git directory.
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
TMP_ROOT=${TMPDIR:-/tmp}
FRESH="$TMP_ROOT/eponym-refinement-consumer-$$"
trap 'rm -rf "$FRESH"' EXIT HUP INT TERM

mkdir -p "$FRESH/src" "$FRESH/tools" "$FRESH/lib" \
  "$FRESH/examples/trust-policies"
cp -R "$ROOT/src/eponym" "$FRESH/src/eponym"
cp "$ROOT/tools/verify_refinement_artifact.nim" \
  "$ROOT/tools/emit_refinement_ep.nim" "$FRESH/tools/"
for source in bool calc eq list nat reverse schemes; do
  cp "$ROOT/lib/$source.ep" "$FRESH/lib/$source.ep"
done
cp "$ROOT/examples/refinement-reversal.json" "$FRESH/examples/"
cp "$ROOT/examples/refinement-reversal-v1.2.json" "$FRESH/examples/"
cp "$ROOT/examples/refinement-fold-fusion.json" "$FRESH/examples/"
cp "$ROOT/examples/refinement-fold-fusion.ep" "$FRESH/examples/"
cp "$ROOT/examples/trust-policies/reversal-v1.json" \
  "$FRESH/examples/trust-policies/"
cp "$ROOT/examples/trust-policies/reversal-v1.2-generalize.json" \
  "$FRESH/examples/trust-policies/"
cp "$ROOT/examples/trust-policies/fold-fusion-v1.json" \
  "$FRESH/examples/trust-policies/"
test ! -e "$FRESH/.git"

# This CI consumer intentionally pins the expected policy digest separately
# from the copied policy file, just as an external caller must.
policy_hash=b9ec67cd6fa96e15485e61ef14634fdbc2cb8d4b1b0b4c0f8d7d6765e1e00537
report=$(cd "$FRESH" && nim c -r --hints:off \
  --nimcache:"$FRESH/nimcache" \
  --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal.json \
  examples/trust-policies/reversal-v1.json "$policy_hash")

printf '%s\n' "$report" | grep -q '"status":"verified-kernel-checked-relative-to-policy"'
printf '%s\n' "$report" | grep -q '"runtimeSemantics":"not-verified; host adapters remain a separate trust boundary"'
printf '%s\n' "$report" | grep -q '"assumptions":\["Eq","List","cons","nil","refl"\]'
printf '%s\n' "$report" | grep -q '"spec":{"file":"lib/reverse.ep","proc":"reverse","sha256":"c02298f6518c4029bbd00eb0056d20aaf89dcc03b9dfc436ea3fc0b934da0fe9"}'
policy_hash_v12=4eed1a7b7e367d3e57d3dbe702df80e6c81a2918b17ce2cef331c9b3d32c2227
report_v12=$(cd "$FRESH" && nim c -r --hints:off \
  --nimcache:"$FRESH/nimcache-v12" \
  --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal-v1.2.json \
  examples/trust-policies/reversal-v1.2-generalize.json "$policy_hash_v12")

printf '%s\n' "$report_v12" | grep -q '"status":"verified-kernel-checked-relative-to-policy"'
printf '%s\n' "$report_v12" | grep -q '"profile":"reversal-v1.2-generalize"'
printf '%s\n' "$report_v12" | grep -q '"assumptions":\["Eq","List","cons","nil","refl"\]'
fold_policy_hash=c52f2944cfaded08b6d606e79d1e4aae438c0de0b196cd35d887b1ab23cc5736
report_fold=$(cd "$FRESH" && nim c -r --hints:off \
  --nimcache:"$FRESH/nimcache-fold" \
  --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-fold-fusion.json \
  examples/trust-policies/fold-fusion-v1.json "$fold_policy_hash")
printf '%s\n' "$report_fold" | grep -q '"status":"verified-kernel-checked-relative-to-policy"'
printf '%s\n' "$report_fold" | grep -q '"profile":"fold-fusion-v1"'
printf '%s\n' "$report_fold" | grep -q '"assumptions":\["Eq","List","Nat","cons","nil","refl","suc","zero"\]'
echo "test_refinement_consumer: fresh consumer accepted pinned reversal v1.1/v1.2 and fold-fusion proofs"
