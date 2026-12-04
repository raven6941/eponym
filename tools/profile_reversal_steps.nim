## Issue #591: time each checked step in the reversal refinement chain.
##
## This drives the same ModuleDriver through imports and then one declaration
## at a time. That models a refinement session which keeps accepted context
## warm, rather than recompiling the entire module after every step.
## `profile_reversal_steps.sh` starts fresh processes for independent sessions.

import std/[os, monotimes, times, strutils]
import elab
import elab_prof
import parse_surf
import preterm

let repo = getCurrentDir()
let libDir = repo / "lib"
let sourcePath = libDir / "reverse.ep"

proc measure(drv: var ModuleDriver, src: string, label: string) =
  resetPhases()
  let started = getMonoTime()
  let decls = parseProgram(src, label)
  discard drv.elabDeclsDir(decls, libDir, label)
  let elapsed = (getMonoTime() - started).inNanoseconds.float / 1e6
  echo label, " wall_ms=", elapsed.formatFloat(ffDecimal, 3)
  echo reportPhases()

when not ElabProfile:
  {.error: "compile with -d:elabProfile".}

let rawSource = readFile(sourcePath)
let parsed = parseProgram(rawSource, sourcePath)
var imports: seq[SurfDecl]
for decl in parsed:
  if decl.kind == dkImport:
    imports.add(decl)

proc procSource(name: string): string =
  let lines = rawSource.splitLines()
  var first = -1
  var last = lines.len
  for i, line in lines:
    if line.startsWith("proc "):
      if first >= 0:
        last = i
        break
      if line.startsWith("proc " & name & " "):
        first = i
  if first < 0:
    raise newException(ValueError, "proc not found in lib/reverse.ep: " & name)
  lines[first ..< last].join("\n")

var drv = initModuleDriver()
let setupStarted = getMonoTime()
discard drv.elabDeclsDir(imports, libDir, sourcePath)
let setupMs = (getMonoTime() - setupStarted).inNanoseconds.float / 1e6
echo "shared_dependency_setup_ms=", setupMs.formatFloat(ffDecimal, 3)

echo "--- executable definitions ---"
measure(drv, procSource("reverse"), "reverse")
measure(drv, procSource("revAcc"), "revAcc")

echo "--- generalized checked proof ---"
measure(drv, procSource("revAccCorrect"), "revAccCorrect")

echo "--- artifact steps ---"
measure(drv, """
proc refinementRevNil (A : Univ) (xs : List A)
    : Eq (List A) (reverse A xs) (append A (reverse A xs) (nil A)) =
  sym (List A) (append A (reverse A xs) (nil A)) (reverse A xs)
      (appendNilR A (reverse A xs))
""", "rev-nil-instance")
measure(drv, """
proc refinementRevInductionNil (A : Univ) (xs : List A)
    : Eq (List A) (append A (reverse A xs) (nil A)) (revAcc A xs (nil A)) =
  sym (List A) (revAcc A xs (nil A))
      (append A (reverse A xs) (nil A))
      (revAccCorrect A xs (nil A))
""", "rev-induction-nil")
measure(drv, procSource("revAccNil"), "revAccNil-projection")

