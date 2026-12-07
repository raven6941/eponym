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

echo "all core term kinds appear in the codegen coverage inventory"
