## Keep the direct-representation coverage inventory in sync with the core
## term language. Shape-level examples remain in the focused codegen tests;
## this regression prevents a new core constructor from being omitted from
## the coverage report altogether (issue #699).

import std/[json, os, sets, strutils]
import eponym_init

let repoRoot = currentSourcePath().parentDir.parentDir
let coverage = readFile(repoRoot / "docs" / "codegen-coverage.md")

for kind in TermKind:
  let entry = "`" & $kind & "`"
  doAssert coverage.contains(entry),
    "docs/codegen-coverage.md does not inventory core term kind " & $kind

const focusedFixtures = [
  "tests/test_codegen_phase2.nim",
  "tests/test_codegen_phase2_vec.nim",
  "tests/test_codegen_phase2_list.nim",
  "tests/test_codegen_phase2_option.nim",
  "tests/test_codegen_phase2_vec_e2e.nim",
  "tests/test_codegen_q1_inplace_scalar.nim",
  "tests/test_codegen_generic_apply.nim",
  "tests/test_codegen_strict_forms.nim",
  "tests/test_codegen_strict_beta_red.nim",
  "tests/test_codegen_strict_list.nim",
  "tests/test_codegen_strict_option.nim",
  "tests/test_codegen_pi_result.nim",
  "tests/test_codegen_dependent_callback.nim",
  "tests/test_list_callback_nested_result.nim",
  "tests/test_dependent_callable_composition.nim",
  "tests/test_require_compiled_paxos.nim",
  "tests/test_require_compiled.nim",
  "tests/test_runtime_indexed_family_generic.nim",
  "tests/test_runtime_mutual_family_group.nim",
  "tests/test_runtime_scalar_boundary_group.nim",
  "tests/test_runtime_mutual_family_group_rejects_bad_motive.sh",
  "tests/test_runtime_nested_list_scalar.nim",
  "tests/fixtures/runtime_nested_list_scalar.ep",
  "tests/test_runtime_nested_record_scalar.nim",
  "tests/fixtures/runtime_nested_record_scalar.ep",
  "tests/test_runtime_direct_scalar_boundary.nim",
  "tests/test_checked_nested_vec_tensor.nim",
  "tests/test_checked_vec_sigma.nim",
  "tests/test_checked_vec_sigma_bool_int.nim",
  "tests/test_checked_nested_vec_sigma.nim",
  "tests/test_checked_list_sigma.nim",
  "tests/test_checked_list_sigma_bool_int.nim",
  "tests/test_codegen_generic_list.nim",
  "tests/test_nested_list_option_composition.nim",
  "tools/test_runtime_closure_generator.py",
  "tests/test_embedded_macro_forms.nim",
  "tests/test_embedded_error_path.nim",
  "tests/test_sheds.nim",
  "tests/test_unit_runtime_carrier.nim",
  "tests/fixtures/embedded_err_require_compiled_erased_vec_index.nim",
  "tests/fixtures/embedded_err_require_compiled_vec_dependent_sigma.nim",
]

for fixture in focusedFixtures:
  doAssert coverage.contains(fixture),
    "coverage inventory does not reference focused fixture " & fixture
  doAssert fileExists(repoRoot / fixture),
    "coverage inventory refers to missing fixture " & fixture

let contractPath = "docs/runtime-fragment-contract.md"
let manifestPath = "docs/runtime-capabilities.json"
doAssert fileExists(repoRoot / contractPath),
  "runtime-fragment contract is missing"
doAssert coverage.contains("runtime-capabilities.json"),
  "codegen coverage must link the machine-readable runtime manifest"

let manifest = parseJson(readFile(repoRoot / manifestPath))
doAssert manifest.kind == JObject
doAssert manifest.hasKey("schemaVersion") and
  manifest["schemaVersion"].getInt == 1,
  "unsupported runtime capability manifest schema"
doAssert manifest.hasKey("contract") and
  manifest["contract"].getStr == contractPath,
  "runtime manifest must cite its human-readable contract"
doAssert manifest.hasKey("capabilities") and
  manifest["capabilities"].kind == JArray and
  manifest["capabilities"].len > 0,
  "runtime capability manifest must contain rules"

let ciSource = readFile(repoRoot / "tools" / "ci-local.sh")
let capabilityFields = [
  "id", "status", "rule", "typeLayout", "typedBoundary",
  "directBoundary", "operationCapabilities", "genericImportBehavior",
  "trustDependencies", "selectedBackend", "evidence", "knownGaps"
]
var capabilityIds = initHashSet[string]()
for capability in manifest["capabilities"]:
  doAssert capability.kind == JObject
  for field in capabilityFields:
    doAssert capability.hasKey(field),
      "capability manifest entry lacks " & field

  let id = capability["id"].getStr
  doAssert id.len > 0 and id notin capabilityIds,
    "runtime capability IDs must be non-empty and unique"
  capabilityIds.incl(id)

  let status = capability["status"].getStr
  doAssert status in ["supported", "partial", "unsupported"],
    "unknown runtime capability status: " & status
  doAssert capability["rule"].getStr.len > 0
  doAssert capability["typeLayout"].getStr.len > 0
  doAssert capability["typedBoundary"].getStr.len > 0
  doAssert capability["directBoundary"].getStr.len > 0
  doAssert capability["genericImportBehavior"].getStr.len > 0
  doAssert capability["selectedBackend"].getStr.len > 0
  doAssert capability["operationCapabilities"].kind == JArray
  doAssert capability["trustDependencies"].kind == JArray
  doAssert capability["evidence"].kind == JArray and
    capability["evidence"].len > 0,
    "every runtime capability needs executable evidence"
  doAssert capability["knownGaps"].kind == JArray
  if status == "unsupported":
    doAssert capability["knownGaps"].len > 0,
      "unsupported capabilities need a named gap"
  if status == "supported":
    doAssert capability["knownGaps"].len == 0,
      "fully supported capabilities must not report known gaps"

  for evidence in capability["evidence"]:
    let path = evidence.getStr
    doAssert fileExists(repoRoot / path),
      "runtime manifest refers to missing fixture " & path
    doAssert coverage.contains(path),
      "codegen coverage does not mention fixture " & path
    doAssert ciSource.contains("\"" & path & "\""),
      "runtime manifest fixture is not scheduled in tools/ci-local.sh: " & path

doAssert capabilityIds.len >= 8,
  "runtime capability manifest lost its core closure rules"

echo "all core term kinds appear in the codegen coverage inventory"
echo "runtime capability manifest is well-formed and executable"
