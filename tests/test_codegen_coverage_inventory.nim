## Keep the direct-representation coverage inventory in sync with the core
## term language. Shape-level examples remain in the focused codegen tests;
## this regression prevents a new core constructor from being omitted from
## the coverage report altogether (issue #699).

import std/[os, strutils]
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
  "tests/test_codegen_strict_forms.nim",
  "tests/test_codegen_strict_beta_red.nim",
  "tests/test_codegen_strict_list.nim",
  "tests/test_codegen_strict_option.nim",
  "tests/test_codegen_pi_result.nim",
  "tests/test_codegen_dependent_callback.nim",
  "tests/test_require_compiled_paxos.nim",
  "tests/test_runtime_indexed_family_generic.nim",
  "tests/test_embedded_macro_forms.nim",
  "tests/test_embedded_error_path.nim",
]

for fixture in focusedFixtures:
  doAssert coverage.contains(fixture),
    "coverage inventory does not reference focused fixture " & fixture
  doAssert fileExists(repoRoot / fixture),
    "coverage inventory refers to missing fixture " & fixture

echo "all core term kinds appear in the codegen coverage inventory"
