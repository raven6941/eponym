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
policy_hash=eb3da4f69b10f93d872422baf076b0a92c146c69d496a5d995b87850d9b1b71a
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
policy_hash_v12=c7c93e7f0407ab5cd3567c3a97ad60f8c445c7c8452d0255c71c3b5301307895
report_v12=$(cd "$FRESH" && nim c -r --hints:off \
  --nimcache:"$FRESH/nimcache-v12" \
  --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal-v1.2.json \
  examples/trust-policies/reversal-v1.2-generalize.json "$policy_hash_v12")

printf '%s\n' "$report_v12" | grep -q '"status":"verified-kernel-checked-relative-to-policy"'
printf '%s\n' "$report_v12" | grep -q '"profile":"reversal-v1.2-generalize"'
printf '%s\n' "$report_v12" | grep -q '"assumptions":\["Eq","List","cons","nil","refl"\]'
fold_policy_hash=1e31d2e42984afb3de61f02968863faeb49975aea3c408ab4c8bd06a9aa57c7f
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
