#!/bin/sh
# tools/ci-local.sh — the CI matrix, runnable locally.
#
# This script IS the CI: .github/workflows/ci.yml calls it after setting up
# the toolchain. Run it locally before every merge:
#   sh tools/ci-local.sh
# It exits non-zero on the first failure. Requires: nim (>= 2.0) on PATH,
# node + npm for the VSCode extension smoke test.
#
# Do not reconstruct CI from the YAML — edit this script, and CI follows.
#
# Sharding (issue #404): EPONYM_CI_SHARD="INDEX/COUNT" (e.g. "1/3") runs
# only the steps assigned to that shard, round-robin in the order below.
# Every step belongs to exactly one shard, steps keep their relative order
# within a shard, and the unsharded default ("0/1") runs everything — the
# full matrix remains the merge gate; a sharded run is partial by design.
# GitHub CI runs 3 shards on separate runners for parallel drivers.
#
# WARNING: never run two instances concurrently against the same nimcache.
# Nim emits per-compilation unique symbol suffixes, and concurrent nim
# processes overwriting each other's shared-module .c/.o files in one
# nimcache produce link failures with undefined references (diagnosed on
# issue #404). Parallel local shard runs must each set their own
# EPONYM_NIMCACHE (e.g. ~/.cache/eponym-ci-nimcache-shard0).
#
# Resumability: every run checkpoints completed steps to
# ~/.cache/eponym-ci-checkpoint-shard<I>-of-<N> (override with
# EPONYM_CI_CHECKPOINT). If the run is killed, re-run with
# EPONYM_CI_RESUME=1 to skip the steps already done. The checkpoint is
# invalidated by any source change (commit, dirty tree, script edit, or
# toolchain change), so it can never mask a changed tree. A finished run
# deletes its checkpoint.

set -e
cd "$(dirname "$0")/.."

P="--path:src --path:src/eponym"
# One nimcache shared by every suite in this run (and, locally, across
# worktrees and runs): the ~50 test drivers import the same elaborator
# closure, and per-driver caches recompile it from scratch every time.
# Override with EPONYM_NIMCACHE; the default lives outside the checkout.
NC_DIR="${EPONYM_NIMCACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/eponym-ci-nimcache}"
mkdir -p "$NC_DIR"
export EPONYM_NIMCACHE="$NC_DIR"
NC="--nimcache:$NC_DIR"
XP="$P --path:src/experimental --path:src/experimental/relational --path:src/experimental/staging"

# --- Shard assignment -------------------------------------------------------
SHARD_INDEX=0
SHARD_COUNT=1
if [ -n "${EPONYM_CI_SHARD:-}" ]; then
  case "$EPONYM_CI_SHARD" in
    */*) ;;
    *) echo "EPONYM_CI_SHARD must be INDEX/COUNT, got: $EPONYM_CI_SHARD" >&2; exit 2 ;;
  esac
  SHARD_INDEX=${EPONYM_CI_SHARD%%/*}
  SHARD_COUNT=${EPONYM_CI_SHARD#*/}
  case "$SHARD_INDEX$SHARD_COUNT" in
    *[!0-9]*|"") echo "EPONYM_CI_SHARD must be numeric INDEX/COUNT, got: $EPONYM_CI_SHARD" >&2; exit 2 ;;
  esac
  if [ "$SHARD_COUNT" -lt 1 ] || [ "$SHARD_INDEX" -ge "$SHARD_COUNT" ]; then
    echo "EPONYM_CI_SHARD out of range: $EPONYM_CI_SHARD" >&2; exit 2
  fi
fi

STEP_N=0

# --- Resumable checkpoints (incremental results) -----------------------------
# A killed matrix run restarts from scratch by default. Every real (non-list)
# run records each completed step in a checkpoint file; re-running with
# EPONYM_CI_RESUME=1 skips the steps already recorded, so a runtime restart
# (or a Ctrl-C) resumes where the run stopped instead of redoing the matrix.
#
# The checkpoint is keyed by a fingerprint: git HEAD, working-tree status,
# this script's checksum, nim version, and shard. Any source change
# invalidates it and the run starts fresh — a stale checkpoint can never
# silently stand in for a changed tree. The default path is per-shard;
# override with EPONYM_CI_CHECKPOINT (e.g. for parallel shard runs sharing
# one cache dir, give each its own file). As with the nimcache, never run
# two instances concurrently against the same checkpoint file.
CKPT_FILE=""
CKPT_FP=""
CKPT_RESUME=0
CKPT_SKIPPED=0
if [ "${EPONYM_LIST_STEPS:-}" != "1" ]; then
  CKPT_FILE="${EPONYM_CI_CHECKPOINT:-$HOME/.cache/eponym-ci-checkpoint-shard$SHARD_INDEX-of-$SHARD_COUNT}"
  _ckpt_head=$(git rev-parse HEAD 2>/dev/null || echo "nogit")
  _ckpt_status=$(git status --porcelain 2>/dev/null | cksum | cut -d' ' -f1)
  _ckpt_script=$(cksum tools/ci-local.sh 2>/dev/null | cut -d' ' -f1)
  _ckpt_nim=$(nim --version 2>/dev/null | head -n 1)
  CKPT_FP="head=$_ckpt_head status=$_ckpt_status script=$_ckpt_script shard=$SHARD_INDEX/$SHARD_COUNT nim=$_ckpt_nim"
  if [ -f "$CKPT_FILE" ] && [ "$(head -n 1 "$CKPT_FILE" 2>/dev/null)" = "FP:$CKPT_FP" ]; then
    if [ "${EPONYM_CI_RESUME:-}" = "1" ]; then
      CKPT_RESUME=1
      echo "checkpoint: resuming from $CKPT_FILE"
    else
      echo "checkpoint: previous checkpoint superseded by this fresh run"
      rm -f "$CKPT_FILE"
    fi
  elif [ -f "$CKPT_FILE" ]; then
    echo "checkpoint: fingerprint changed (new commit, dirty tree, or different toolchain) — starting fresh"
    rm -f "$CKPT_FILE"
  fi
  unset _ckpt_head _ckpt_status _ckpt_script _ckpt_nim
fi

if [ "${EPONYM_LIST_STEPS:-}" = "1" ]; then
  # List mode (issue #405): print each step's full command, one per line,
  # instead of running the matrix. tools/test-affected.sh enumerates the
  # steps this way and selects the affected subset. CI never sets this
  # variable, so merge-gate behavior is unchanged.
  run_step() { printf 'STEP: %s\n' "$*"; }
else
  run_step() {
    STEP_N=$((STEP_N + 1))
    if [ $(((STEP_N - 1) % SHARD_COUNT)) -ne $SHARD_INDEX ]; then
      echo "=== skip step $STEP_N (shard $SHARD_INDEX/$SHARD_COUNT): $* ==="
      return 0
    fi
    if [ "$CKPT_RESUME" = "1" ] && grep -qxF -- "STEP:$STEP_N:$*" "$CKPT_FILE" 2>/dev/null; then
      CKPT_SKIPPED=$((CKPT_SKIPPED + 1))
      echo "=== resume: skip step $STEP_N (checkpointed): $* ==="
      return 0
    fi
    echo "=== step $STEP_N: $* ==="
    "$@" || { _rc=$?; echo "step $STEP_N FAILED (exit $_rc): $*" >&2; exit $_rc; }
    if [ ! -f "$CKPT_FILE" ]; then
      printf 'FP:%s\n' "$CKPT_FP" > "$CKPT_FILE"
    fi
    printf 'STEP:%s:%s\n' "$STEP_N" "$*" >> "$CKPT_FILE"
  }
fi

if [ "${EPONYM_LIST_STEPS:-}" != "1" ]; then
echo "shard: $SHARD_INDEX/$SHARD_COUNT"
nim --version

echo "### Dependencies: install falsify (issue: eponym PBT migration)"
# falsify is not in nimble's package index yet, so install it explicitly
# from GitHub. `import falsify` in tests/pbt_*.nim then resolves via
# nimble's package dir on nim's default import path.
if nimble path falsify >/dev/null 2>&1; then
  echo "falsify already installed; skipping reinstall"
else
  nimble install -y https://github.com/raven6941/falsify
fi
fi

echo "### Build: production modules"
# Production module list: keep in sync with eponym.nimble's `buildall` task
# and `installFiles` (the installed set; issue #183). These are the full
# import closure of the public entry points (issue #189): every module a
# user compile pulls in must also build standalone in CI.
for f in abilities codegen derive_repr eponym_init erasure preterm parse_surf sha256 shed_state_dag elab elab_prof unify usage_check eponym_mac lsp egraph eponym_embed kernel_check sheds shed_layout shed_state mutual_termination; do
  run_step nim c $NC --hints:off $P "src/eponym/$f.nim"
done
# Build repl (issue #50)
run_step nim c $NC --hints:off $P "src/repl.nim"
echo "### Build: experimental (issue #189: kept building, clearly labeled)"
for f in eponym mac_surf heap qtt_proto; do
  run_step nim c $NC --hints:off $XP "src/experimental/$f.nim"
done
run_step nim c -r $NC --hints:off $XP "tests/test_staged_printf_inject.nim"

echo "### Test: module suites"
for f in eponym_init preterm parse_surf elab unify eponym_mac egraph eponym_embed kernel_check; do
  run_step nim c -r $NC --hints:off $P "src/eponym/$f.nim"
done
run_step nim c -r $NC --hints:off $P "tests/run_examples.nim"
run_step nim c -r $NC --hints:off $P "tests/test_imported_source_locations.nim"
# Error-message snapshots (issue #34)
run_step nim c -r $NC --hints:off $P "tests/error_snapshots.nim"
# Boundary preview snapshots (issue #523)
run_step nim c -r $NC --hints:off $P "tests/boundary_preview_snapshots.nim"
# Elaboration trace (issue #83)
run_step nim c -r $NC --hints:off $P "tests/test_elab_trace.nim"
# REPL scripted session (issue #50)
run_step sh tests/repl_session.sh
# Kernel audit (issue #62: independent re-check)
run_step nim c -r $NC --hints:off $P "tests/kernel_audit.nim"
# Embedded examples (issue #149)
run_step nim c -r $NC --hints:off $P "tests/run_embedded_examples.nim"
run_step sh tests/test_package_prelude_install.sh
# Surface-syntax conformance (issue #144)
run_step nim c -r $NC --hints:off $P "tests/surface_conformance.nim"
# Mutual indexed-family declarations and bounded positivity (issue #724)
run_step nim c -r $NC --hints:off $P "tests/test_mutual_data_groups.nim"
# Elaboration adequacy properties (issue #38)
run_step nim c -r $NC --hints:off $P "tests/adequacy_props.nim"
# Embedded macro forms (issue #151)
run_step nim c -r $NC --hints:off $P "tests/test_embedded_macro_forms.nim"
run_step nim c -r $NC --hints:off $P "tests/test_embedded_explicit_params.nim"
run_step nim c -r $NC --hints:off $P "tests/test_embedded_legacy_syntax.nim"
run_step nim c -r $NC --hints:off $P "tests/test_embedded_chained_if.nim"
run_step nim c -r $NC --hints:off $P "tests/test_embedded_bool_equality.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_bool_repr_boundary.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_embedded_if_effects.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_runtime_value_bridge.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_indexed_nat.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_indexed_nat_recursive.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_indexed_family_generic.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_family_arithmetic_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_bool_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_parameterized.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_imported_generic_descriptor_propagation.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_multi_parameterized.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_parameterized_unindexed.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_computed_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_mutual_bool_groups.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_mutual_ho_occurrences.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_clause_ho_container_occurrences.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_clause_wrapper_ho_payloads.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_clause_mutual_joint.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_clause_explicit_index.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_clause_container_element_patterns.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_generic_group_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_deep_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_indirect_occurrences.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_occurrences.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_ho_scalar_external_payloads.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_ho_payloads.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_payloads.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_mat_payload.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_vec_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_containers_mutual.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_mutual_wrapper_ho_payloads.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_containers_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_vec_containers_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_multi_param.nim"
# Dependent-Sigma member Vec wrapper fields (#581):
# Sig(m: Nat, Vec A m) member/recursive/deep/multi forms;
# fold and clause forms separate files (macro VM limit).
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_fold_deep.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_dep_sigma_vec_clause.nim"
# Container-of-other-family payload fields (#581): Option/List/
# Sigma/deep and Vec containers of an external indexed family in
# wrapper and plain families; fold and clause forms separate
# files (macro VM iteration limit).
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_external_containers.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_external_containers_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_external_containers_clause.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_external_vec.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_plain_external_containers.nim"
# Erased/implicit wrapper fields (#581): erased payload dropped,
# implicit stored/validated; fold and clause forms separate files
# (macro VM iteration limit), plus plain/mutual fields.
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_erased_implicit.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_erased_implicit_fold.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_nested_inductive_wrapper_erased_implicit_clause.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_erased_implicit_fields.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_container_ho_occurrences.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_ho_tele_domains.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_unindexed_group_payload.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_conditional_group_carrier.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_postulate_forwarder.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_defined_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_generic_defined_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_payload_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_compound_payload_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_elim_indices.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_payload_ctor_indices.nim"
run_step sh "tests/test_indexed_family_elim_rejects.sh"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_indexed_family_bool_defined_indices.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_family_bool_defined_int_indices.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_family_dependent_motives.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_family_mutual_dependent_motives.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_mutual_family_node.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_mutual_family_group.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_scalar_boundary_group.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_nested_list_scalar.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_nested_record_scalar.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_direct_scalar_boundary.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_sigma_scalar_boundary.nim"
run_step sh "tests/test_runtime_mutual_family_group_rejects_bad_motive.sh"
run_step sh "tests/test_runtime_mutual_family_group_rejects_value_motive.sh"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_unindexed_family.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_indexed_nat_matvec.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_cexpr_logsum.nim"
run_step nim c -r $NC --hints:off $P "tests/test_runtime_indexed_vec_payload.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_runtime_indexed_vector_data.nim"
# Per-block trust boundary report (#374)
run_step sh tests/test_trust_report.sh
# Docs consistency: "current limitation" claims citing an issue must point
# at an open issue (issue #573; tools/check-doc-limitations.py).
run_step python3 tools/check-doc-limitations.py
# Refinement artifact validation (#584)
run_step nim c -r $NC --hints:off $P "tools/check_refinement_artifact.nim" "examples/refinement-reversal.json"
run_step nim c -r $NC --hints:off $P "tools/check_refinement_artifact.nim" "examples/refinement-reversal-v1.json"
run_step nim c -r $NC --hints:off $P "tools/check_refinement_artifact.nim" "examples/refinement-reversal-v1.2.json"
run_step nim c -r $NC --hints:off $P "tests/test_refinement_generalize.nim"
# Emit steps compile+run in one step: the emitter binary must not be assumed
# present across shards (a separate compile step lands on a different shard
# than the run steps, so shards 0/3 and 2/3 failed with exit 127).
run_step nim c -r $NC --hints:off $P "tools/emit_refinement_ep.nim" "examples/refinement-reversal.json" "/tmp/eponym-refinement-reversal.generated.ep"
run_step nim c -r $NC --hints:off $P "tools/emit_refinement_ep.nim" "examples/refinement-trans.json" "/tmp/eponym-refinement-trans.generated.ep"
run_step nim c -r $NC --hints:off $P "tests/test_refinement_emitter.nim"
# Strict source-pinned reversal projection verification (#586)
run_step nim c -r $NC --hints:off --path:tools $P "tests/test_refinement_verifier.nim"
# Fresh consumer process without producer worktree or Git metadata (#592).
run_step sh tests/test_refinement_consumer.sh
# Adversarial trust-attribution regression tests (#544, #546, #550)
run_step nim c -r $NC --hints:off $P "tests/trust_adversarial.nim"
# Default-path conversion-cache reuse (issue #595)
run_step nim c -r $NC --hints:off $P "tests/test_conv_cache_default.nim"
run_step nim c -r $NC --hints:off $P "tests/test_convex_opt_runtime.nim"
run_step nim c -r $NC --hints:off $P "tests/test_convex_opt_vec_runtime.nim"
run_step nim c -r $NC --hints:off $P "tests/test_logistic_lbfgs.nim"
run_step nim c -r $NC --hints:off $P "tests/test_paxos_session_runtime.nim"
run_step nim c -r $NC --hints:off $P "tests/test_borrow_runtime.nim"
# Checked list reversal by calculation, runtime scaling separation (#602, #583)
run_step nim c -r $NC --hints:off $P "tests/test_reversal.nim"
# Pi-valued checked definitions return direct Nim closures (#603)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_pi_result.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_dependent_callback.nim"
# Indexed opaque families erase static indices at the direct host boundary.
run_step nim c -r $NC --hints:off $P "tests/test_indexed_opaque_nullary.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_host_ast.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_nat_binding_identity.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_nat_to_int.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_int_to_nat.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_debug_echo.nim"
# Typed postulate adapters for bindPostulateValue (issue #409)
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_postulate_typed_adapter.nim"
run_step nim c -r $NC --hints:off $P "tests/test_scalar_runtime_codecs.nim"
# Representation derivation from checked type structure (issue #402)
run_step nim c -r $NC --hints:off $P "tests/test_derive_repr.nim"
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_runtime_derive_block.nim"
run_step nim c -r $NC --hints:off $P "tests/test_session_tcp_bindings.nim"
# Embedded error paths (issue #199)
run_step nim c -r $NC --hints:off $P "tests/test_embedded_error_path.nim"
# Bayesian-quadrature bound proof and host numerical cross-check (#567)
run_step nim c -r $NC --hints:off $P "tests/test_bq_bound.nim"
# CG-as-Bayesian-inference proof and numerical cross-check (#569, Phase 3)
# The (B) assembly needs raised VM fuel (elaboration + usage check share one
# budget; see docs/known-limitations.md CG section).
run_step nim c -r $NC --hints:off --maxCallDepthVM:30000 --maxLoopIterationsVM:1000000000 $P "tests/test_cg_bound.nim"
# Inspect the sidecar produced by the CG compile without recompiling its macro.
run_step nim c -r $NC --hints:off $P "tests/test_cg_bound_assumption_inventory.nim"
run_step nim c -r $NC --hints:off $P "tests/test_calc.nim"
run_step nim c -r $NC --hints:off $P "tests/test_order.nim"
# Staging soundness fuzz (issue #29, fixed seed; experimental paths)
run_step nim c -r $NC --hints:off $XP "tests/fuzz_soundness.nim" -- --seed 424242 -n 1000
# Egraph property tests (issue #163, fixed seed)
run_step nim c -r $NC --hints:off $P "tests/pbt_egraph.nim"
# Egraph model-based command sequences (falsify runCommands)
run_step nim c -r $NC --hints:off $P "tests/pbt_egraph_commands.nim"
# Minikanren property tests (issue #163, fixed seed; experimental paths)
run_step nim c -r $NC --hints:off $XP "tests/pbt_minikanren.nim"
# Clause-matrix differential tests (issue #163, fixed seed)
run_step nim c -r $NC --hints:off $P "tests/pbt_clause_matrix.nim"
# Clause-matrix negative tests (issue #163, fixed seed)
run_step nim c -r $NC --hints:off $P "tests/pbt_clause_matrix_neg.nim"
# QTT usage-checker property tests (issue #163, fixed seed)
run_step nim c -r $NC --hints:off $P "tests/pbt_usage.nim"
# Core QTT erasure differential tests (issue #328)
run_step nim c -r $NC --hints:off $P "tests/test_erasure.nim"
# Phase 1 codegen differential tests (issue #329)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase1.nim"
# Phase 2 codegen differential tests + benchmark (issue #330)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase2.nim"
# Keep the core-term coverage inventory synced with TermKind (issue #699)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_coverage_inventory.nim"
# Independent bounded transport closure matrix from the runtime contract (#581 R6).
run_step python3 "tools/test_runtime_closure_generator.py"
# Runtime plan retains checked Eponym identity beside shared Nim layouts (#805).
run_step nim c -r $NC --hints:off $P "tests/test_runtime_plan_identity.nim"
# Codec-mapped positions enter the direct plan as trusted carriers (#805).
run_step nim c -r $NC --hints:off $P "tests/test_codec_plan_position.nim"
# Generic higher-order call-site specialization (issue #581)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_generic_apply.nim"
# Univ-binder generics emit Nim type parameters (#866).
run_step nim c -r $NC --hints:off $P "tests/test_univ_generic_procs.nim"
# Phase 2 Vec codegen differential tests + benchmark (issue #330 v3)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase2_vec.nim"
# Phase 2 List codegen differential tests + benchmark (issue #330 v3)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase2_list.nim"
# Phase 2 Option codegen differential tests + benchmark (issue #330 v3)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase2_option.nim"
# Phase 2 Vec end-to-end wrapper test (issue #330 v3)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase2_vec_e2e.nim"
# Dynamic nested Vec direct codegen and recursive shape checks (#685)
run_step nim c -r $NC --hints:off $P "tests/test_checked_nested_vec_matvec.nim"
# Higher-rank nested Vec direct codegen and recursive shape checks (#740)
run_step nim c -r $NC --hints:off $P "tests/test_checked_nested_vec_tensor.nim"
# Direct Vec elements with structural Sigma pairs and scalar boundary checks (#742)
run_step nim c -r $NC --hints:off $P "tests/test_checked_vec_sigma.nim"
# Bool-as-int boundary adaptation inside those structural elements (#744)
run_step nim c -r $NC --hints:off $P "tests/test_checked_vec_sigma_bool_int.nim"
# Nested dynamic Vec fields inside Vec Sigma elements (#745)
run_step nim c -r $NC --hints:off $P "tests/test_checked_nested_vec_sigma.nim"
# Non-dependent Sigma pairs as dynamic List elements (#748)
run_step nim c -r $NC --hints:off $P "tests/test_checked_list_sigma.nim"
# Bool-as-int boundary adaptation inside List Sigma elements (#750)
run_step nim c -r $NC --hints:off $P "tests/test_checked_list_sigma_bool_int.nim"
# Scalar Sigma values inside Option elements, including Bool/int adapters.
run_step nim c -r $NC --hints:off $P "tests/test_option_sigma_composition.nim"
run_step nim c -r $NC --hints:off $P "tests/test_option_sigma_bool_int.nim"
# Option values as List elements compose collection representations (#771).
run_step nim c -r $NC --hints:off $P "tests/test_list_option_composition.nim"
# Nested List/Option/product representations use recursive child admission.
run_step nim c -r $NC --hints:off $P "tests/test_nested_list_option_composition.nim"
# Derived finite records compose through List/Option/Vec with recursive checks.
run_step nim c -r $NC --hints:off $P -d:eponymRuntimeBridgeTests "tests/test_runtime_record_collections.nim"
# Option values as Vec elements compose collection representations (#773).
run_step nim c -r $NC --hints:off $P "tests/test_vec_option_composition.nim"
# Generic List[A] operations and helper composition with structural values (#751/#789)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_generic_list.nim"
# Automatic structural witness derivation from unambiguous leaves (#581).
run_step nim c -r $NC --hints:off $P "tests/test_derived_structural_witness.nim"
# Callable closure values as List elements compose with direct codegen (#777).
run_step nim c -r $NC --hints:off $P "tests/test_list_callable_composition.nim"
# The same nondependent Pi closure values can be stored in Vec elements (#784).
run_step nim c -r $NC --hints:off $P "tests/test_vec_callable_composition.nim"
# Optional values of nondependent Pi closures compose with strict codegen (#795).
run_step nim c -r $NC --hints:off $P "tests/test_option_callable_composition.nim"
# Lists of optional nondependent Pi closures compose through both wrappers (#800).
run_step nim c -r $NC --hints:off $P "tests/test_list_option_callable_composition.nim"
# Nested callback result codecs compose through List and Option (#805).
run_step nim c -r $NC --hints:off $P "tests/test_list_callback_nested_result.nim"
# A dependent Vec callback composes as an Option payload and validates results (#868).
run_step nim c -r $NC --hints:off $P "tests/test_dependent_callable_composition.nim"
run_step nim c -r $NC --hints:off $P "tests/test_dependent_callable_signatures.nim"
# A first-order Nat callback may determine a later Vec length (#581 Gate 1).
run_step nim c -r $NC --hints:off $P "tests/test_vec_callback_index_plan.nim"
# Bare/partially-applied constructors eta-expand at function-typed positions (#805).
run_step nim c -r $NC --hints:off $P "tests/test_ctor_function_value.nim"
# Bare/partially-applied generic helpers eta-expand likewise (#805).
run_step nim c -r $NC --hints:off $P "tests/test_generic_helper_eta.nim"
# Binder classification recorded once per block, read by all surfaces (#805).
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_binder_classification_recorded.nim"
run_step nim c -r $NC --hints:off $P "tests/test_bare_ctor_bracket_arg.nim"
# Callback argument/result adaptation across Bool-as-int boundary (#805).
run_step nim c -r $NC --hints:off $P "tests/test_callback_bool_int_adaptation.nim"
# Plain-int scalar domains validate through Pi at host boundaries (#805).
run_step nim c -r $NC --hints:off $P "tests/test_callback_scalar_validation.nim"
# Curried/higher-order callback telescopes adapt at the boundary (#805).
run_step nim c -r $NC --hints:off $P "tests/test_curried_callback_adaptation.nim"
# Lambda argument to a higher-order callback binder (#805).
run_step nim c -r $NC --hints:off $P "tests/test_lambda_callback_arg.nim"
# Vec inside a callback signature validates lengths per invocation (#805).
run_step nim c -r $NC --hints:off $P "tests/test_vec_callback_signature.nim"
# Vec length validation has one authority: the direct entry (#805).
run_step nim c -r $NC --hints:off $P "tests/test_vec_length_authority.nim"
# Direct-entry validation: shape phase before scalar phase (#805).
run_step nim c -r $NC --hints:off $P "tests/test_boundary_validation_precedence.nim"
# Typed Bool conversion discharges the direct canonicality check (#805).
run_step nim c -r $NC --hints:off $P "tests/test_checked_entry_body_split.nim"
# Dependent-record validation has one authority; internal calls
# select the private body entry instead of re-scanning (#805 Gate 4).
run_step nim c -r $NC --hints:off $P "tests/test_record_validation_authority.nim"
# Indexed-family validation: descriptor tables are array literals
# and the typed guard discharges the direct walks (#805 Gate 4).
run_step nim c -r $NC --hints:off $P "tests/test_indexed_family_validation_authority.nim"
# Unchecked body entries stay private to their generated module (#581/#805).
run_step sh "tests/test_checked_body_visibility.sh"
# Import-origin body entries thread through the cross-block registry (#805).
run_step nim c -r $NC --hints:off $P "tests/test_crossblock_body_entry.nim"
# Container rebuild has one identity decision; arrays adapt (#805).
run_step nim c -r $NC --hints:off $P "tests/test_identity_container_rebuild.nim"
# Typed-wrapper surface spellings derive from the plan (#805).
run_step nim c -r $NC --hints:off $P "tests/test_surface_type_from_plan.nim"
# Dynamic/runtimeValue wrapper spellings derive from the plan (#805).
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_wrapper_spelling_from_plan.nim"
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_q0_slot_spelling.nim"
# Record-field host carriers derive from the field plan node (#805).
run_step nim c -r -d:eponymRuntimeBridgeTests $NC --hints:off $P "tests/test_record_field_host_types.nim"
# Typed adapter decisions derive from the plan (#805).
run_step nim c -r $NC --hints:off $P "tests/test_adapter_plan_from_plan.nim"
# Dependent Sigma Vec lengths validate against the first component (#805).
run_step nim c -r $NC --hints:off $P "tests/test_dependent_sigma_boundary.nim"
run_step nim c -r $NC --hints:off $P "tests/test_dependent_record_fields.nim"
run_step nim c -r $NC --hints:off $P "tests/test_eliminator_computed_indices.nim"
run_step nim c -r $NC --hints:off $P "tests/test_eliminator_index_heads.nim"
run_step nim c -r $NC --hints:off $P "tests/test_vec_tail_view.nim"
run_step nim c -r $NC --hints:off $P "tests/test_vec_borrow_boundary.nim"
run_step nim c -r $NC --hints:off $P "tests/test_nested_vec_borrow.nim"
run_step nim c -r $NC --hints:off $P "tests/test_callback_adapter_inline.nim"
run_step nim c -r $NC --hints:off $P "tests/test_bool_callback_surface_entry.nim"
run_step nim c -r $NC --hints:off $P "tests/test_generic_eqelim.nim"
run_step nim c -r $NC --hints:off $P "tests/test_indexed_tree_demo.nim"
run_step nim c -r $NC --hints:off $P "examples/indexed_tree/job_plan.nim"
run_step nim c -r $NC --hints:off $P "tests/test_generic_body_only_type_param.nim"
# Signature-only helpers register for boundary index validation (#805).
run_step nim c -r $NC --hints:off $P "tests/test_signature_closure_registration.nim"
run_step sh "tests/test_elim_branch_array_seq_mismatch.sh"
# Array/seq callback crossings fail closed naming the rule (#805).
run_step sh "tests/test_array_seq_callback_mismatch.sh"
run_step nim c -r $NC --hints:off $P "tests/test_float64_add_semantics.nim"
run_step nim c -r $NC --hints:off $P "tests/test_require_compiled.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_strict_forms.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_strict_beta_red.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_strict_list.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_strict_option.nim"
run_step nim c -r $NC --hints:off $P "tests/test_unit_runtime_carrier.nim"
# Paxos under requireCompiled: opaque/index-erased families + dependent Sigma (issue #401)
run_step nim c -r $NC --hints:off $P "tests/test_require_compiled_paxos.nim"
# q1-gated in-place reuse: seq chains + scalar chains (issue #413)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_q1_inplace.nim"
run_step nim c -r $NC --hints:off $P "tests/test_codegen_q1_inplace_scalar.nim"
# Phase 3 DPS Vec fold tests + benchmark (issue #331)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase3_dps_vec.nim"
# Phase 3 DPS List fold tests + benchmark (issue #331)
run_step nim c -r $NC --hints:off $P "tests/test_codegen_phase3_dps_list.nim"
# Staged-residual vs relational differential tests (issue #163, fixed seed; experimental paths)
run_step nim c -r $NC --hints:off $XP "tests/pbt_staged_agreement.nim"
# Unifier property tests (issue #163, fixed seed)
run_step nim c -r $NC --hints:off $P "tests/pbt_unify.nim"
# Note: lsp is built but not run as a module suite — it's a server that
# blocks on stdin, not a test suite. (Was hanging CI since Experiment 7.)
# LSP hole-session tests (issue #58, headless mock-LSP)
run_step nim c -r $NC --hints:off $P "tests/test_lsp_holes.nim"
# Macro-derived boundary and trust data in LSP hover (issue #579)
run_step nim c -r $NC --hints:off $P "tests/test_boundary_hover_sidecar.nim"
# Checked theorem assumption inventories, including imports (issue #576)
run_step nim c -r $NC --hints:off $P "tests/test_assumption_inventory.nim"
run_step nim c -r $NC --hints:off $P "tests/test_lsp_actions.nim"
# Sheds tests (issues #133-135, #137)
run_step nim c -r $NC --hints:off $P "tests/test_sheds.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_layout.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_loop.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_refine_method.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_action_history.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_action_discovery.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_sidecar_reset.nim"
run_step nim c -r $NC --hints:off $P "tests/test_shed_refine_roundtrip.nim"
# Agent protocol: state-addressed rewrite and real stdio session
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_stdio.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_demo.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_round3.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_source_validation.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_rewrite.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_replay_transitions.nim"
run_step nim c -r $NC --hints:off --path:tools $P "tests/test_agent_fold_fusion_consumer.nim"
run_step nim c -r $NC --hints:off $P "tests/test_agent_protocol_replay_named.nim"
# Mutual termination graph tests (issue #42)
run_step nim c -r $NC --hints:off $P "tests/test_mutual_termination.nim"

# Immutable solution-hidden inputs for the #588 workflow comparison.
run_step python3 -m unittest tests/test_calculation_comparison_bundles.py
run_step python3 -m unittest tests/test_calculation_comparison_records.py

# VSCode extension smoke (issue #136 client path, real lsp binary).
# Lives in tools/vscode-smoke.sh so the affected-only runner (issue #405)
# can invoke it as a plain step; behavior is unchanged.
run_step sh tools/vscode-smoke.sh
# Note: bench/ contains expensive benchmarks, not run in CI.

if [ "${EPONYM_LIST_STEPS:-}" != "1" ]; then
# A completed run leaves no checkpoint: a later EPONYM_CI_RESUME=1 must
# never no-op against a finished matrix.
rm -f "$CKPT_FILE"
if [ "$CKPT_SKIPPED" -gt 0 ]; then
echo "### CI PASSED (shard $SHARD_INDEX/$SHARD_COUNT, $STEP_N steps total, $CKPT_SKIPPED resumed from checkpoint)"
else
echo "### CI PASSED (shard $SHARD_INDEX/$SHARD_COUNT, $STEP_N steps total)"
fi
fi
