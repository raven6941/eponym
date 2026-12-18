## Error-path test for embedded elaboration (issue #199).
##
## An elaboration error inside `eponymBlock` must produce a clean compile
## error, not segfault the compiler. The bug: `elabDeclsDirInner` used a
## bare `raise` to re-raise ElabError, which segfaults the Nim VM
## (exit 139, SIGSEGV) instead of propagating the exception. The fix is
## the explicit `raise e`.
##
## Each fixture is compiled with `nim c` and must fail with exit code 1
## and "eponymBlock elaboration error" in the output. A compiler crash
## (signal exit, SIGSEGV in output) fails the test explicitly.
##
## Run from the repo root (like tests/run_embedded_examples.nim):
##   nim c -r --hints:off --path:src --path:src/eponym \
##       tests/test_embedded_error_path.nim
import os
import osproc
import strutils

const pathFlags = "--path:src --path:src/eponym --nimcache:/tmp/eponym-errpath-nimcache"

let tmpDir = getTempDir() / "eponym-errpath-tests"
createDir(tmpDir)

proc checkFixture(path: string,
                  expected = "eponymBlock elaboration error",
                  bridge = false): bool =
  let name = path.splitFile().name
  let bin = tmpDir / name
  let bridgeFlag = if bridge: "-d:eponymRuntimeBridgeTests " else: ""
  let (cOut, cCode) = execCmdEx("nim c --hints:off " & bridgeFlag &
    pathFlags & " --out:" & quoteShell(bin) & " " & quoteShell(path))
  if "SIGSEGV" in cOut or "Segmentation fault" in cOut:
    echo "FAIL (compiler crashed): ", path
    echo cOut
    return false
  if cCode == 0:
    echo "FAIL (compiled cleanly, expected a type error): ", path
    return false
  if cCode != 1:
    echo "FAIL (expected exit 1, got ", cCode, "): ", path
    echo cOut
    return false
  if expected notin cOut:
    echo "FAIL (missing expected error marker '", expected, "'): ", path
    echo cOut
    return false
  echo "ok (clean compile error): ", path
  return true

proc checkRuntimeFixture(path, expected: string): bool =
  let name = path.splitFile().name
  let bin = tmpDir / name
  let (cOut, cCode) = execCmdEx("nim c --hints:off -d:eponymRuntimeBridgeTests " & pathFlags &
    " --out:" & quoteShell(bin) & " " & quoteShell(path))
  if cCode != 0:
    echo "FAIL (runtime fixture did not compile): ", path
    echo cOut
    return false
  let (rOut, rCode) = execCmdEx(quoteShell(bin))
  if rCode == 0 or expected notin rOut:
    echo "FAIL (missing named runtime shape error): ", path
    echo rOut
    return false
  echo "ok (named runtime shape error): ", path
  true

proc checkWarningFixture(path, expected: string): bool =
  ## Issue #519: the fixture must COMPILE (the warned-about program is
  ## semantically legal) but the compiler output must contain the loud
  ## warning explaining the erased host call.
  let name = path.splitFile().name
  let bin = tmpDir / name
  let (cOut, cCode) = execCmdEx("nim c --hints:off " & pathFlags &
    " --out:" & quoteShell(bin) & " " & quoteShell(path))
  if cCode != 0:
    echo "FAIL (warning fixture did not compile): ", path
    echo cOut
    return false
  if expected notin cOut:
    echo "FAIL (missing expected warning '", expected, "'): ", path
    echo cOut
    return false
  echo "ok (compiled with warning): ", path
  return true

var failed = 0
for path in ["tests/fixtures/embedded_err_unbound.nim",
             "tests/fixtures/embedded_err_mismatch.nim",
             "tests/fixtures/embedded_err_singleton_mismatch.nim",
             "tests/fixtures/embedded_err_calc_mismatch.nim",
             "tests/fixtures/embedded_err_implicit_nat_to_int.nim",
             "tests/fixtures/embedded_err_scalar_type_mismatch.nim"]:
  if not checkFixture(path):
    inc failed

if not checkFixture("tests/fixtures/embedded_err_unbound_host.nim",
    "host identifiers are not in scope"):
  inc failed

if not checkFixture("tests/fixtures/embedded_err_checked_not_callable.nim",
    "checked successfully, but checking is not code generation"):
  inc failed

for (path, expected) in [
    ("tests/fixtures/embedded_err_generic_type_witness_ambiguous.nim",
     "ambiguous runtimeTypeWitness mappings for Nim type"),
    ("tests/fixtures/embedded_err_lambda_call.nim",
     "lambda call forms were removed"),
    ("tests/fixtures/embedded_err_nonlambda_fatarrow.nim",
     "`=>` is only supported after a lam binder group")]:
  if not checkFixture(path, expected):
    inc failed

for (path, expected) in [
    ("tests/fixtures/typed_adapter_err_shape_scalar.nim",
     "bindPostulateValue 'debugEcho' argument 0 shape mismatch: expected Int"),
    ("tests/fixtures/typed_adapter_err_shape_function.nim",
     "bindPostulateValue 'applyCallback' argument 0 shape mismatch: expected function (Pi)")]:
  if not checkRuntimeFixture(path, expected):
    inc failed

for (path, expected) in [
    ("tests/fixtures/embedded_err_q1_if_one_branch.nim",
     "used 0 or 1 time(s)"),
    ("tests/fixtures/embedded_err_q1_if_duplicate_branch.nim",
     "used 1 or 2+ time(s)"),
    ("tests/fixtures/embedded_err_q1_option_one_branch.nim",
     "used 0 or 1 time(s)"),
    ("tests/fixtures/embedded_err_q1_option_duplicate_branch.nim",
     "used 1 or 2+ time(s)")]:
  if not checkFixture(path, expected):
    inc failed

if not checkFixture(
    "tests/fixtures/embedded_err_indexed_tree_drop_subtree.nim",
    "inferred type (Vec B m) does not match expected type"):
  inc failed

if not checkFixture("tests/fixtures/embedded_err_nat_literal_index.nim",
    "does not match expected type"):
  inc failed

if not checkFixture("tests/fixtures/embedded_err_int_equality.nim",
    "expected type Bool"):
  inc failed

for (path, expected) in [
    ("tests/fixtures/embedded_err_indexed_vector_data_unmapped.nim",
     "requires runtimeType(VectorData, FVec) before runtimeIndexedNat"),
    ("tests/fixtures/embedded_err_indexed_vector_data_bad_mapping.nim",
     "seq[float64]-compatible FVec mapping")]:
  if not checkFixture(path, expected):
    inc failed

if not checkFixture("tests/fixtures/embedded_err_indexed_family_payload.nim",
    "runtimeIndexedFamily constructor `badFunction` parameterized higher-order payload target `Option` does not admit yet"):
  inc failed

if not checkFixture("tests/fixtures/embedded_err_source_map.nim",
    "embedded_err_source_map.nim(8,"):
  inc failed

for (path, expected) in [
    ("tests/fixtures/embedded_err_binding_eponym_type.nim",
     "eponymBlock binding error"),
    ("tests/fixtures/embedded_err_binding_nim_type.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_binding_opaque_nim_type.nim",
     "type mismatch"),
    ("tests/fixtures/embedded_err_unsupported_runtime_type.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_unmapped_clause_wrapper.nim",
     "checked successfully, but checking is not code generation"),
    # Erased member/recursive wrapper fields reject by name
    # (indirect occurrence); an index mentioning an erased
    # field rejects in the runtime shape (#581).
    ("tests/fixtures/embedded_err_wrapper_erased_member.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_wrapper_erased_recursive.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_erased_index.nim",
     "index or dimension mentions an erased field"),
    # Plain dependent-Sigma payload with no member leaf
    # stays rejected by name, in an arbitrary family and
    # beside a wrapper member field (#581).
    ("tests/fixtures/embedded_err_plain_dep_sigma_payload.nim",
     "dependent Sigma payload does not admit yet"),
    ("tests/fixtures/embedded_err_wrapper_plain_dep_sigma_payload.nim",
     "dependent Sigma payload does not admit yet"),
    # Container-of-other-family payloads (#581): parameterized
    # target, higher-order leaf, mutual-group target, a wrapper
    # layer over the other family, and a target declared after
    # the containing family reject by name at declaration.
    ("tests/fixtures/embedded_err_external_container_parameterized.nim",
     "parameterized container-of-other-family targets do not " &
     "admit yet"),
    ("tests/fixtures/embedded_err_external_container_ho_leaf.nim",
     "container higher-order leaf returning other family `Fam` " &
     "does not admit yet"),
    ("tests/fixtures/embedded_err_external_container_group.nim",
     "nested container payload target `Fam` is not a group member"),
    ("tests/fixtures/embedded_err_external_container_late.nim",
     "declare runtimeIndexedFamily(Fam) before this family"),
    ("tests/fixtures/embedded_err_external_container_wrapper_layer.nim",
     "nested-inductive wrapper layer over other family `Fam` " &
     "does not admit yet"),
    # Higher-order payload fields (#581): the admitted forms
    # are a member/scalar/external target with a scalar
    # telescope; container-of-member-HO, recursive HO, and a
    # member parameter in a Pi domain inside the wrapper do
    # not classify as a wrapper occurrence, an erased or
    # compound-telescope HO field and a mutual-group
    # external HO target reject by name at declaration, a
    # member-HO wrapper above a container layer does not
    # classify, and an other-parameter HO target inside the
    # wrapper rejects by name at the wrapped family's
    # declaration.
    ("tests/fixtures/embedded_err_wrapper_container_member_ho.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_wrapper_recursive_ho.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_wrapper_member_domain_ho.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_erased_ho_payload.nim",
     "erased higher-order payloads do not admit"),
    ("tests/fixtures/embedded_err_compound_tele_scalar_ho.nim",
     "non-recursive higher-order payload telescopes must be " &
     "Nat, Bool, or unit domains"),
    ("tests/fixtures/embedded_err_external_ho_group.nim",
     "parameter, scalar, and external higher-order payloads " &
     "do not admit in a mutual group"),
    ("tests/fixtures/embedded_err_wrapper_member_ho_above_container.nim",
     "indirect occurrences are not supported"),
    ("tests/fixtures/embedded_err_wrapper_other_param_ho.nim",
     "higher-order payload target `B` is not the member " &
     "parameter"),
    ("tests/fixtures/embedded_err_clause_mutual_family.nim",
     "clause-style definitions over mutual-group families " &
     "need every member's clauses jointly"),
    ("tests/fixtures/embedded_err_clause_mutual_incomplete.nim",
     "joint clause compilation over the mutual group " &
     "(Expr, Pattern) needs one clause def per member"),
    ("tests/fixtures/embedded_err_clause_element_subfield.nim",
     "non-structurally-recursive call in 'def chead'"),
    ("tests/fixtures/embedded_err_dependent_sigma_runtime.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_generic_dependent_record_untrusted.nim",
     "eponymBlock requireCompiled does not emit runtimeValue wrappers"),
    ("tests/fixtures/embedded_err_dependent_record_runtime.nim",
     "record 'Point' field 'length' has no runtime representation " &
     "the boundary can validate the record's dependent fields against"),
    ("tests/fixtures/embedded_err_typed_wrapper_callback_record.nim",
     "record 'Point' field 'length' has no runtime representation " &
     "the boundary can validate the record's dependent fields against"),
    ("tests/fixtures/embedded_err_typed_wrapper_generic_record.nim",
     "record 'Point' field 'length' has no runtime representation " &
     "the boundary can validate the record's dependent fields against"),
    ("tests/fixtures/embedded_err_bool_without_prelude.nim",
     "Bool constructor 'true' is not declared; import bool.ep"),
    ("tests/fixtures/embedded_err_generic_runtime_index.nim",
     "eponymBlock requireCompiled does not emit runtimeValue wrappers"),
    ("tests/fixtures/embedded_err_generic_callback_inference.nim",
     "eponymBlock requireCompiled does not emit runtimeValue wrappers"),
    ("tests/fixtures/embedded_err_generic_callback_vector_inference.nim",
     "eponymBlock requireCompiled does not emit runtimeValue wrappers"),
    ("tests/fixtures/embedded_err_binding_quinary_nim_type.nim",
     "type mismatch"),
    ("tests/fixtures/embedded_err_binding_senary_eponym_type.nim",
     "typed n-ary adapter requires postulate 'sumSix' to have type Int -> Int -> Int -> Int -> Nat -> Int -> Int"),
    ("tests/fixtures/embedded_err_runtime_enum_payload.nim",
     "requires only nullary constructors returning the unindexed family"),
    ("tests/fixtures/embedded_err_runtime_option_shape.nim",
     "runtimeOption requires a Type -> Type family"),
    ("tests/fixtures/embedded_err_runtime_nimcall_result.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_runtime_codec_signature.nim",
     "runtimeCodec(Tree, seq[int]): encoder must have type"),
    ("tests/fixtures/embedded_err_dependent_sigma_postulate_binding.nim",
     "structured pair adapter requires postulate 'makeDependentPair'"),
    ("tests/fixtures/embedded_err_pair_binding_nim_type.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_binding_unused.nim",
     "binding for postulate 'hostStepPostulate' is unused"),
    ("tests/fixtures/embedded_err_binding_duplicate.nim",
     "duplicate bindPostulate for 'hostStepPostulate'"),
    ("tests/fixtures/embedded_err_binding_quaternary_type.nim",
     "opaque quaternary adapter requires postulate 'hostFourPostulate'"),
    ("tests/fixtures/embedded_err_require_compiled_unsupported.nim",
     "checked successfully, but checking is not code generation"),
    ("tests/fixtures/embedded_err_require_compiled_wrapper_boundary.nim",
     "matches its compiled representation at argument 'x' " &
     "[runtime path: arg0]"),
    ("tests/fixtures/embedded_err_require_compiled_list_dependent_callable.nim",
     "no supported Nim runtime representation exists for a callable Nim proc"),
    ("tests/fixtures/embedded_err_compiletime_runtime_reference.nim",
     "compileTimeOnly definition 'identityPoly' is referenced by runtime definition 'useIdentity'"),
    ("tests/fixtures/embedded_err_require_compiled_erased_vec_index.nim",
     "only appears in Vec length positions, so it compiled as a static parameter"),
    ("tests/fixtures/embedded_err_require_compiled_option_vec_erased_index.nim",
     "use a literal or static length [runtime path: arg0]"),
    # Pure-length binder: static array first-order Vec cannot flow into
    # the seq-based callback; diagnostic names runtime denotation.
    ("tests/fixtures/embedded_err_require_compiled_callback_erased_index.nim",
     "denoting the length at runtime"),
    ("tests/fixtures/embedded_err_require_compiled_vec_dependent_sigma.nim",
     "dependent Sigma admission covers Vec length and indexed-family " &
     "indices computed by Nat arithmetic (suc/add/mul/natMin), not, " &
     "a boolElim conditional, or an eliminator fold " &
     "(natElim/boolElim/optionElim/listElim/vecElim/eqElim) over a " &
     "denoted first component, or leaves projected " &
     "(fst/snd) from a Sigma first component"),
    ("tests/fixtures/embedded_err_require_compiled_dynamic.nim",
     "eponymBlock requireCompiled does not emit runtimeValue wrappers"),
    ("tests/fixtures/embedded_err_staged_type_staging.nim",
     "eponymBlock stagedType staging error"),
    ("tests/fixtures/embedded_err_unsupported_operator.nim",
     "unsupported pure operator 'div'"),
    ("tests/fixtures/embedded_err_bool_inequality_int.nim",
     "eponymBlock elaboration error"),
    ("tests/fixtures/embedded_err_unsupported_string_literal.nim",
     "is not an Eponym `String` value"),
    ("tests/fixtures/embedded_err_var_mutation.nim",
     "has no meaning inside the block"),
    ("tests/fixtures/embedded_err_if_missing_else.nim",
     "requires a condition and an else branch"),
    ("tests/fixtures/embedded_err_named_argument_unknown.nim",
     "unknown named argument 'other'"),
    ("tests/fixtures/embedded_err_named_argument_duplicate.nim",
     "duplicate argument for 'left'"),
    ("tests/fixtures/embedded_err_named_argument_missing.nim",
     "missing required argument for 'right'"),
    ("tests/fixtures/typed_adapter_err_nonstatic.nim",
     "bindPostulateValue 'debugEcho' applied at a non-static type"),
    ("tests/fixtures/embedded_err_static_runtime_confusion.nim",
     "treats its static parameter 'n' as a runtime value"),
    # Issue #518: unbound postulate names the postulate and explains the
    # host-binding requirement.
    ("tests/fixtures/embedded_err_unbound_postulate.nim",
     "postulate 'hostOp', which has no host implementation"),
    ("tests/fixtures/embedded_err_unbound_postulate.nim",
     "must be paired with a host procedure in the same block"),
    # Issue #567: a wrong-dimension matVec application must fail with a
    # clean elaboration error (Vec Float 3 vs Vec Float 2).
    ("tests/fixtures/embedded_err_bq_wrong_dimension.nim",
     "eponymBlock elaboration error"),
    ("tests/fixtures/embedded_err_cg_dim_mismatch.nim",
     "eponymBlock elaboration error")]:
  if not checkFixture(path, expected):
    inc failed

# Container-of-other-family payload (#581): the Value codec
# fails closed -- no runtimeValue wrapper is generated, so
# calling it does not compile.
if not checkFixture(
    "tests/fixtures/embedded_err_external_container_codec.nim",
    "undeclared identifier: 'passPlainV'", bridge = true):
  inc failed

# Issue #519: warning fixtures must compile AND warn.
for (path, expected) in [
    ("tests/fixtures/embedded_warn_q0_host_postulate.nim",
     "host-bound postulate 'traceIt' used inside an erased (quantity-0) argument"),
    ("tests/fixtures/embedded_warn_q0_host_postulate.nim",
     "will NEVER run")]:
  if not checkWarningFixture(path, expected):
    inc failed

# Issue #517: indexed opaque runtime mappings must explain their erased index.
for expected in [
    "erases the family index",
    "compile-time only"]:
  if not checkWarningFixture(
      "tests/fixtures/embedded_warn_indexed_runtimetype_erasure.nim",
      expected):
    inc failed

# Issue #522: two blocks binding the same imported postulate differently
# must compile (each block gets its own forwarder) and the compiler must
# explain the per-block binding / reuse restriction in one diagnostic.
for expected in [
    "postulate 'op' is bound here to 'hostMul'",
    "Postulate bindings are per-block",
    "cannot be shared across blocks with different bindings"]:
  if not checkWarningFixture(
      "tests/fixtures/embedded_warn_crossblock_postulate_binding.nim",
      expected):
    inc failed

if not checkFixture(
    "tests/fixtures/embedded_err_runtime_indexed_nat_recursive_vmatvec.nim",
    "requires runtimeType(Mat, FMat) first"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_runtime_indexed_nat_recursive_cexpr.nim",
    "family must have shape Nat -> Univ"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_runtime_cexpr_logsum_extra.nim",
    "runtimeCExpr constructors must be vLogSum"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_q0_unmapped_proof_live.nim",
    "Phase 2 unavailable: non-atomic binder domain (arg1: " &
    "non-family type application) [runtime path: arg1]"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_runtime_indexed_nat_matvec_mapping.nim",
    "requires FMat compatible with seq[seq[float64]]"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_runtime_indexed_family_bad_arithmetic.nim",
    "listElim index scrutinee must be a direct constructor " &
    "payload field or a compound payload"):
  inc failed
if not checkFixture(
    "tests/fixtures/embedded_err_runtime_indexed_family_nonuniform.nim",
    "does not match expected type (SwapFam A B n)"):
  inc failed

if failed > 0:
  echo failed, " error-path fixture(s) misbehaved"
  quit(1)
echo "--- embedded error paths are clean ---"
