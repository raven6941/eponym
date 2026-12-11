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
policy_hash=dbf797c447e8bb4a7e05e3967c3845d29bfeaba5725bf1a155feba449116ec80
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
policy_hash_v12=6f56b28a211ad033dfda06ddeaf4dfaf903323a4a412095d04e89b6894024b6c
report_v12=$(cd "$FRESH" && nim c -r --hints:off \
  --nimcache:"$FRESH/nimcache-v12" \
  --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal-v1.2.json \
  examples/trust-policies/reversal-v1.2-generalize.json "$policy_hash_v12")

printf '%s\n' "$report_v12" | grep -q '"status":"verified-kernel-checked-relative-to-policy"'
printf '%s\n' "$report_v12" | grep -q '"profile":"reversal-v1.2-generalize"'
printf '%s\n' "$report_v12" | grep -q '"assumptions":\["Eq","List","cons","nil","refl"\]'
fold_policy_hash=ce6c0e429f30b912762932560856d045e270c6ae5ba18cf9a7f04815db6fd396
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
