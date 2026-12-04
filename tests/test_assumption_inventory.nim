## Regression coverage for #576: assumptions come from checked term closure,
## including imported definitions, and unrelated postulates stay out.
import eponym_mac
import os
import strutils
import sheds

eponymBlock:
  import "fixtures/assumption_imported.ep"
  postulate(localAxiom, Int)
  postulate(unrelatedAxiom, Int)
  runtimeType(Int, int)

  proc directTheorem (x : Int) : Int = localAxiom
  proc localLemma (x : Int) : Int = localAxiom
  proc transitiveTheorem (x : Int) : Int = localLemma x
  proc importedTheorem (x : Int) : Int = importedAxiom

  compileTimeOnly(directTheorem)
  compileTimeOnly(localLemma)
  compileTimeOnly(transitiveTheorem)
  compileTimeOnly(importedTheorem)

proc check(cond: bool, message: string) =
  if not cond:
    echo "FAIL: ", message
    quit(1)
  echo "ok: ", message

let reports = readDefinitionHoverSidecar(sidecarPath(absolutePath(currentSourcePath())))
proc reportFor(name: string): string =
  for info in reports:
    if info.name == name: return info.report

check(reportFor("directTheorem") != "" and
      reportFor("transitiveTheorem") != "" and
      reportFor("importedTheorem") != "",
  "sidecar includes every selected checked theorem")
check(reportFor("directTheorem").contains("localAxiom"),
  "direct theorem inventory includes its direct postulate")
check(reportFor("transitiveTheorem").contains("localAxiom"),
  "theorem inventory follows a transitive local definition")
check(reportFor("importedTheorem").contains("importedAxiom"),
  "theorem inventory includes a postulate imported from an Eponym module")
check(not reportFor("directTheorem").contains("unrelatedAxiom") and
      not reportFor("transitiveTheorem").contains("unrelatedAxiom") and
      not reportFor("importedTheorem").contains("unrelatedAxiom"),
  "unrelated postulates are excluded from each theorem inventory")
check(reportFor("directTheorem").contains("explicitly marked compileTimeOnly"),
  "report includes the explicit compileTimeOnly status")
check(reportFor("directTheorem").contains("test_assumption_inventory.nim:"),
  "local postulates include their source line")
check(reportFor("directTheorem").contains("Trust section above describes host"),
  "checked assumptions are distinguished from host runtime trust")
