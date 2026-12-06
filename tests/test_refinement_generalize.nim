## Issue #609: generalize transitions are checked only at their recorded
## instance, and later proof steps are specialized before composition.

import std/[json, os, strutils, tables]
import ../tools/emit_refinement_ep
import ../src/eponym/elab

const RepoRoot = parentDir(parentDir(currentSourcePath()))
const V12Artifact = RepoRoot / "examples/refinement-reversal-v1.2.json"

proc check(condition: bool, message: string) =
  if not condition:
    echo "FAIL: ", message
    quit(1)
  echo "ok: ", message

proc replaceArtifact(base: JsonNode, scratch, name: string): string =
  result = scratch / (name & ".json")
  writeFile(result, $base)

proc emitted(root: JsonNode, scratch, name: string): string =
  let artifact = replaceArtifact(root, scratch, name)
  result = scratch / (name & ".ep")
  discard emitRefinementEp(artifact, result)

proc rejectedByEmitter(root: JsonNode, scratch, name, expected: string) =
  let artifact = replaceArtifact(root, scratch, name)
  try:
    discard emitRefinementEp(artifact, scratch / (name & ".ep"))
    check(false, name & " rejected")
  except ValueError as error:
    check(error.msg.contains(expected), name & " rejected: " & expected)

proc elaborationResult(path: string): tuple[ok: bool, message: string] =
  var driver = initModuleDriver()
  try:
    discard driver.elabFile(path)
    result.ok = driver.allDefs.hasKey("__eponym_artifact_chain") and
      driver.allDefs.hasKey("__eponym_artifact_final_term")
    if not result.ok: result.message = "generated theorem declarations are missing"
  except CatchableError as error:
    result.message = error.msg

let scratch = RepoRoot / "examples" / (".refinement-v12-test-" & $getCurrentProcessId())
if dirExists(scratch): removeDir(scratch)
createDir(scratch)
try:
  # v1.1 generation remains byte-for-byte stable.
  let oldReverse = RepoRoot / "examples" / (".refinement-reversal-v1.1-" & $getCurrentProcessId() & ".ep")
  let oldTrans = RepoRoot / "examples" / (".refinement-trans-v1.1-" & $getCurrentProcessId() & ".ep")
  discard emitRefinementEp(RepoRoot / "examples/refinement-reversal.json", oldReverse)
  discard emitRefinementEp(RepoRoot / "examples/refinement-trans.json", oldTrans)
  check(readFile(oldReverse) == readFile(RepoRoot / "examples/refinement-reversal.generated.ep"),
    "v1.1 reversal output is byte-for-byte unchanged")
  check(readFile(oldTrans) == readFile(RepoRoot / "examples/refinement-trans.generated.ep"),
    "v1.1 trans output is byte-for-byte unchanged")
  removeFile(oldReverse)
  removeFile(oldTrans)

  let original = parseJson(readFile(V12Artifact))
  let positiveEp = emitted(original, scratch, "positive")
  let positiveResult = elaborationResult(positiveEp)
  check(positiveResult.ok,
    "kernel checks the instance equality and specializes revAccCorrect before composition: " &
      positiveResult.message)

  var missingInstance = parseJson($original)
  missingInstance["nodes"][1].delete("instance")
  rejectedByEmitter(missingInstance, scratch, "missing-instance", "missing instance")

  var wrongInstanceType = parseJson($original)
  wrongInstanceType["nodes"][1]["instance"]["acc"] = %"01"
  let wrongTypeEp = emitted(wrongInstanceType, scratch, "wrong-instance-type")
  let wrongTypeResult = elaborationResult(wrongTypeEp)
  check(not wrongTypeResult.ok and wrongTypeResult.message.contains("expected type"),
    "kernel rejects an ill-typed instance")

  var nonFresh = parseJson($original)
  nonFresh["nodes"][1]["telescope"][2]["name"] = %"xs"
  rejectedByEmitter(nonFresh, scratch, "non-fresh", "not fresh")

  var nonPrefix = parseJson($original)
  nonPrefix["nodes"][1]["telescope"][0]["type"] = %"Nat"
  rejectedByEmitter(nonPrefix, scratch, "non-prefix", "preserve its parent prefix")

  var mismatchedProof = parseJson($original)
  mismatchedProof["nodes"][1]["instance"]["acc"] = %"reverse A xs"
  let mismatchEp = emitted(mismatchedProof, scratch, "mismatched-proof-instance")
  let mismatchResult = elaborationResult(mismatchEp)
  check(not mismatchResult.ok and mismatchResult.message.contains("inferred type"),
    "kernel rejects a proof that does not establish the recorded instance")
finally:
  removeDir(scratch)

echo "test_refinement_generalize: all checks passed"
