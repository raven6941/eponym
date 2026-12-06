## Strict verification for the first supported refinement profile: reversal.
##
## Usage:
##   nim c -r --path:src --path:src/eponym --path:tools \
##     tools/verify_refinement_artifact.nim . examples/refinement-reversal.json \
##     examples/trust-policies/reversal-v1.json <expected-policy-sha256>

import std/[algorithm, json, os, osproc, sets, strutils, tables, sequtils]
import elab
import codegen
import sha256
import emit_refinement_ep

type
  VerifyResult* = object
    ok*: bool
    message*: string
    report*: JsonNode
  ReversalShape = tuple[rootTerm, middleTerm, finalTerm, valueType: string,
    telescope: seq[tuple[name, ty: string]], stepIds: seq[string]]

proc fail(message: string): VerifyResult =
  VerifyResult(ok: false, message: message, report: nil)

proc stringField(node: JsonNode, key: string): string =
  if node.isNil or node.kind != JObject or key notin node or
      node[key].kind != JString: return ""
  node[key].getStr()

proc requiredObject(node: JsonNode, key, where: string): JsonNode =
  if node.isNil or node.kind != JObject or key notin node or
      node[key].kind != JObject:
    raise newException(ValueError, where & ": missing object " & key)
  node[key]

proc requireString(node: JsonNode, key, where: string): string =
  result = stringField(node, key)
  if result.len == 0:
    raise newException(ValueError, where & ": missing string " & key)

proc resolveInside(root, path: string): string =
  let candidate = if path.isAbsolute: path else: root / path
  if not fileExists(candidate):
    raise newException(ValueError, "file not found: " & path)
  result = expandFilename(candidate)
  let rel = relativePath(result, root).replace('\\', '/')
  if rel == ".." or rel.startsWith("../") or rel.isAbsolute:
    raise newException(ValueError, "path escapes verifier root: " & path)

proc relativeToRoot(root, path: string): string =
  relativePath(path, root).replace('\\', '/')

proc checkerIdentity(): JsonNode =
  let checkerRoot = parentDir(parentDir(currentSourcePath()))
  let (commitOutput, commitStatus) = execCmdEx("git -C " & quoteShell(checkerRoot) & " rev-parse HEAD")
  let commit = if commitStatus == 0: commitOutput.strip() else: "unavailable"
  %*{
    "profile": "reversal-v1",
    "commit": commit,
    "implementation": "elab.ModuleDriver -> eponym_init.check",
    "verifierSha256": sha256Hex(readFile(checkerRoot / "tools/verify_refinement_artifact.nim")),
    "emitterSha256": sha256Hex(readFile(checkerRoot / "tools/emit_refinement_ep.nim")),
    "elabSha256": sha256Hex(readFile(checkerRoot / "src/eponym/elab.nim")),
    "codegenSha256": sha256Hex(readFile(checkerRoot / "src/eponym/codegen.nim")),
    "kernelSha256": sha256Hex(readFile(checkerRoot / "src/eponym/eponym_init.nim")),
    "nimVersion": NimVersion
  }

proc checkReversalShape(artifact, policy: JsonNode): ReversalShape =
  if stringField(artifact, "schema") != "eponym.refinement/v1.1":
    raise newException(ValueError, "strict reversal profile requires schema eponym.refinement/v1.1")
  if stringField(artifact, "program") != "reversal":
    raise newException(ValueError, "strict reversal profile requires program=reversal")

  let spec = requiredObject(artifact, "spec", "artifact")
  let policySpec = requiredObject(policy, "spec", "policy")
  if stringField(spec, "file") != stringField(policySpec, "file") or
      stringField(spec, "proc") != stringField(policySpec, "proc"):
    raise newException(ValueError, "artifact spec does not match the pinned policy spec")
  if stringField(spec, "file") != "lib/reverse.ep" or
      stringField(spec, "proc") != "reverse":
    raise newException(ValueError, "strict reversal profile requires lib/reverse.ep:reverse")

  let nodes = artifact.getOrDefault("nodes")
  if nodes.kind != JArray or nodes.len != 3:
    raise newException(ValueError, "strict reversal profile requires one spec root and two steps")
  let root = nodes[0]
  let first = nodes[1]
  let last = nodes[2]
  if stringField(root, "kind") != "spec" or stringField(root, "id") != "rev-spec" or
      stringField(first, "kind") != "step" or stringField(first, "id") != "rev-nil-instance" or
      stringField(last, "kind") != "step" or stringField(last, "id") != "rev-induction-nil":
    raise newException(ValueError, "strict reversal profile has unexpected node identities or order")
  for node in nodes:
    if stringField(node, "status") != "checked":
      raise newException(ValueError, "strict verifier rejects speculative or open nodes")
  if stringField(first, "parent") != "rev-spec" or
      stringField(last, "parent") != "rev-nil-instance":
    raise newException(ValueError, "reversal steps must form one linear checked chain")

  result.rootTerm = requireString(root, "term", "reversal spec root")
  result.middleTerm = requireString(first, "to", "reversal first step")
  result.finalTerm = requireString(last, "to", "reversal final step")
  result.valueType = requireString(last, "toType", "reversal final step")
  if requireString(first, "from", "reversal first step") != result.rootTerm or
      requireString(last, "from", "reversal final step") != result.middleTerm:
    raise newException(ValueError, "reversal step endpoints do not chain from the spec")

  let firstJustification = requiredObject(first, "justification", "first step")
  let finalJustification = requiredObject(last, "justification", "final step")
  if stringField(firstJustification, "kind") != "lemma" or
      stringField(firstJustification, "file") != "lib/list.ep" or
      stringField(firstJustification, "proc") != "appendNilR" or
      stringField(firstJustification, "direction") != "sym" or
      stringField(finalJustification, "kind") != "induction" or
      stringField(finalJustification, "file") != "lib/reverse.ep" or
      stringField(finalJustification, "proc") != "revAccCorrect" or
      stringField(finalJustification, "direction") != "sym":
    raise newException(ValueError, "reversal steps use unsupported justification or orientation")
  if firstJustification.getOrDefault("args").kind != JArray or
      firstJustification["args"].len != 2 or
      firstJustification["args"][0].getStr() != "A" or
      firstJustification["args"][1].getStr() != "reverse A xs" or
      finalJustification.getOrDefault("args").kind != JArray or
      finalJustification["args"].len != 3 or
      finalJustification["args"][0].getStr() != "A" or
      finalJustification["args"][1].getStr() != "xs" or
      finalJustification["args"][2].getStr() != "nil A":
    raise newException(ValueError, "reversal justification arguments do not match the pinned profile")

  let projection = requiredObject(artifact, "projection", "artifact")
  let policyProjection = requiredObject(policy, "projection", "policy")
  for field in ["file", "term", "proof"]:
    if stringField(projection, field) != stringField(policyProjection, field):
      raise newException(ValueError, "artifact projection " & field & " does not match policy")
  if stringField(projection, "file") != "lib/reverse.ep" or
      stringField(projection, "term") != "revAcc" or
      stringField(projection, "proof") != "revAccNil":
    raise newException(ValueError, "strict reversal profile requires projection revAcc/revAccNil")

  let claim = requiredObject(policy, "claim", "policy")
  if stringField(claim, "from") != result.rootTerm or
      stringField(claim, "via") != result.middleTerm or
      stringField(claim, "to") != result.finalTerm or
      stringField(claim, "type") != result.valueType:
    raise newException(ValueError, "artifact endpoints do not match the policy's pinned projection claim")
  let claimProjection = requiredObject(claim, "projectionWitness", "policy claim")
  if stringField(claimProjection, "file") != stringField(projection, "file") or
      stringField(claimProjection, "proc") != stringField(projection, "proof") or
      stringField(claimProjection, "direction") notin ["sym", "fwd"]:
    raise newException(ValueError, "projection witness identity or orientation does not match policy")
  let proofArgs = claimProjection.getOrDefault("args")
  if proofArgs.kind != JArray or proofArgs.len != 2 or
      proofArgs[0].getStr() != "A" or proofArgs[1].getStr() != "xs":
    raise newException(ValueError, "projection witness must specialize revAccNil with A and xs")

  let binders = last.getOrDefault("telescope")
  if binders.kind != JArray or binders.len != 2 or
      binders[0].getOrDefault("name").getStr() != "A" or
      binders[0].getOrDefault("type").getStr() != "Univ" or
      binders[1].getOrDefault("name").getStr() != "xs" or
      binders[1].getOrDefault("type").getStr() != "List A":
    raise newException(ValueError, "strict reversal profile requires telescope (A:Univ, xs:List A)")
  result.telescope = @[("A", "Univ"), ("xs", "List A")]
  result.stepIds = @[stringField(first, "id"), stringField(last, "id")]

proc verificationDeclarations(shape: ReversalShape,
    claim: JsonNode): string =
  let args = shape.telescope.mapIt("(" & it.name & " : " & it.ty & ")").join(" ")
  let endpoints = "(" & shape.rootTerm & ") (" & shape.middleTerm & ") (" &
    shape.finalTerm & ")"
  let stepProofs = shape.stepIds.mapIt("(" & it.replace('-', '_') & "_eq A xs)")
  let equalityTy = "Eq (" & shape.valueType & ") (" & shape.rootTerm & ") (" & shape.finalTerm & ")"
  result = "\nproc __eponym_artifact_chain " & args & " : " & equalityTy & " =\n" &
    "  calc2 (" & shape.valueType & ") " & endpoints & " " & stepProofs.join(" ") & "\n\n"
  let witness = requiredObject(claim, "projectionWitness", "policy claim")
  let direction = stringField(witness, "direction")
  let proofName = stringField(witness, "proc") & " A xs"
  let proof = if direction == "sym":
    "sym (" & shape.valueType & ") (" & shape.finalTerm & ") (" & shape.rootTerm & ") (" & proofName & ")"
  else:
    proofName
  result.add("proc __eponym_projection_witness " & args & " : " & equalityTy & " =\n  " & proof & "\n")

proc verifyRefinementArtifact*(rootDir, artifactRelPath, policyRelPath,
    expectedPolicyHash: string): VerifyResult =
  var tempDir = ""
  try:
    let root = expandFilename(rootDir)
    let artifactPath = resolveInside(root, artifactRelPath)
    let policyPath = resolveInside(root, policyRelPath)
    let artifactBytes = readFile(artifactPath)
    let policyBytes = readFile(policyPath)
    if expectedPolicyHash.len != 64 or expectedPolicyHash.toLowerAscii() != expectedPolicyHash:
      return fail("caller-supplied policy digest must be 64 lowercase SHA-256 hex characters")
    if sha256Hex(policyBytes) != expectedPolicyHash:
      return fail("trust policy SHA-256 does not match caller-pinned digest")

    let artifact = parseJson(artifactBytes)
    let policy = parseJson(policyBytes)
    if stringField(policy, "schema") != "eponym.trust-policy/v1":
      return fail("unsupported trust policy schema")
    if stringField(policy, "profile") != "reversal-v1":
      return fail("unsupported strict verifier profile")
    let pinnedArtifact = requiredObject(policy, "artifact", "policy")
    if stringField(pinnedArtifact, "path") != artifactRelPath:
      return fail("artifact path does not match policy pin")
    if stringField(pinnedArtifact, "sha256") != sha256Hex(artifactBytes):
      return fail("refinement artifact SHA-256 does not match policy pin")

    let shape = checkReversalShape(artifact, policy)
    let sourcePins = policy.getOrDefault("sourceHashes")
    if sourcePins.kind != JObject or sourcePins.len == 0:
      return fail("policy needs sourceHashes for the complete .ep import closure")
    let policySpec = requiredObject(policy, "spec", "policy")
    let policySpecFile = stringField(policySpec, "file")
    let specHash = stringField(policySpec, "sha256")
    if specHash.len != 64 or specHash.toLowerAscii() != specHash:
      return fail("policy spec needs a lowercase SHA-256 source identity")
    if policySpecFile notin sourcePins or sourcePins[policySpecFile].kind != JString or
        sourcePins[policySpecFile].getStr() != specHash:
      return fail("policy spec SHA-256 must match its sourceHashes pin")
    for path, expected in sourcePins:
      if expected.kind != JString or expected.getStr().len != 64:
        return fail("invalid source hash for " & path)
      let absolute = resolveInside(root, path)
      if sha256Hex(readFile(absolute)) != expected.getStr():
        return fail("source SHA-256 mismatch: " & path)

    # Normalize source paths in a private artifact copy so the existing
    # projection emitter resolves imports against the explicitly supplied root.
    var normalized = parseJson(artifactBytes)
    let specFile = stringField(requiredObject(normalized, "spec", "artifact"), "file")
    normalized["spec"]["file"] = %resolveInside(root, specFile)
    normalized["projection"]["file"] = %resolveInside(root,
      stringField(normalized["projection"], "file"))
    for node in normalized["nodes"]:
      if stringField(node, "file").len > 0:
        node["file"] = %resolveInside(root, stringField(node, "file"))
      let justification = node.getOrDefault("justification")
      if not justification.isNil and stringField(justification, "file").len > 0:
        node["justification"]["file"] = %resolveInside(root,
          stringField(justification, "file"))

    tempDir = getTempDir() / ("eponym-refinement-verify-" & $getCurrentProcessId())
    if dirExists(tempDir): removeDir(tempDir)
    createDir(tempDir)
    let normalizedArtifact = tempDir / "artifact.json"
    let generatedPath = tempDir / "generated.ep"
    writeFile(normalizedArtifact, $normalized)
    discard emitRefinementEp(normalizedArtifact, generatedPath)

    # The generated step lemmas are the artifact's proof. Add one final
    # theorem composing them and a second declaration that checks the named
    # projection witness against exactly the same Eq type.
    let calcPath = resolveInside(root, "lib/calc.ep")
    var generated = readFile(generatedPath)
    let firstProc = generated.find("\nproc ")
    if firstProc < 0: return fail("emitter produced no step declarations")
    let calcImport = "import \"" & relativePath(calcPath, tempDir).replace('\\', '/') & "\"\n"
    generated = generated[0 .. firstProc] & calcImport & generated[firstProc + 1 .. ^1]
    generated.add(verificationDeclarations(shape, requiredObject(policy, "claim", "policy")))
    writeFile(generatedPath, generated)

    var driver = initModuleDriver()
    discard driver.elabFile(generatedPath)
    if "__eponym_artifact_chain" notin driver.allDefs or
        "__eponym_projection_witness" notin driver.allDefs:
      return fail("kernel checker did not register both verification declarations")

    var allDefs: seq[ElabDef] = @[]
    for _, definition in driver.allDefs: allDefs.add(definition)
    let graph = buildDefinitionDependencyGraph(driver.globals, allDefs)
    var actualAssumptions = initHashSet[string]()
    for name in reachableAllPostulateDependenciesWithGraph(
        driver.allDefs["__eponym_artifact_chain"], driver.globals, graph):
      actualAssumptions.incl(name)
    for name in reachableAllPostulateDependenciesWithGraph(
        driver.allDefs["__eponym_projection_witness"], driver.globals, graph):
      actualAssumptions.incl(name)
    var allowed = initHashSet[string]()
    let allowedNode = policy.getOrDefault("allowedAssumptions")
    if allowedNode.kind != JArray:
      return fail("policy allowedAssumptions must be an array")
    for name in allowedNode:
      if name.kind != JString: return fail("allowedAssumptions entries must be strings")
      allowed.incl(name.getStr())
    var unauthorized: seq[string] = @[]
    for name in actualAssumptions:
      if name notin allowed: unauthorized.add(name)
    unauthorized.sort()
    if unauthorized.len > 0:
      return fail("unapproved reachable postulates: " & unauthorized.join(", "))

    # Compare the complete loaded .ep closure with the exact policy pin set.
    var loaded = initHashSet[string]()
    var hashes = newJObject()
    var modulePaths: seq[string] = @[]
    for path in driver.modHash.keys: modulePaths.add(path)
    modulePaths.sort()
    for path in modulePaths:
      let canonical = expandFilename(path)
      if canonical == expandFilename(generatedPath): continue
      let rel = relativeToRoot(root, canonical)
      if rel == ".." or rel.startsWith("../") or rel.isAbsolute:
        return fail("loaded Eponym source escapes verifier root: " & canonical)
      loaded.incl(rel)
      hashes[rel] = %sha256Hex(readFile(canonical))
    var pinned = initHashSet[string]()
    for path, expected in sourcePins:
      pinned.incl(path)
      if path notin loaded:
        return fail("pinned source is not in the checked import closure: " & path)
      if hashes[path].getStr() != expected.getStr():
        return fail("checked source hash differs from policy pin: " & path)
    for path in loaded:
      if path notin pinned: return fail("un-pinned imported Eponym source: " & path)

    var assumptions = newJArray()
    var names: seq[string] = @[]
    for name in actualAssumptions: names.add(name)
    names.sort()
    for name in names: assumptions.add(%name)
    let report = %*{
      "status": "verified-kernel-checked-relative-to-policy",
      "profile": "reversal-v1",
      "artifactSha256": sha256Hex(artifactBytes),
      "policySha256": sha256Hex(policyBytes),
      "spec": {
        "file": policySpecFile,
        "proc": stringField(policySpec, "proc"),
        "sha256": specHash
      },
      "checker": checkerIdentity(),
      "claim": {
        "type": shape.valueType,
        "from": shape.rootTerm,
        "to": shape.finalTerm,
        "projection": "revAcc",
        "projectionProof": "revAccNil",
        "projectionProofDirection": "sym"
      },
      "sourceHashes": hashes,
      "assumptions": assumptions,
      "runtimeSemantics": "not-verified; host adapters remain a separate trust boundary"
    }
    VerifyResult(ok: true, message: "verified", report: report)
  except CatchableError as e:
    fail(e.msg)
  finally:
    if tempDir.len > 0 and dirExists(tempDir): removeDir(tempDir)

proc main(): int =
  if paramCount() != 4:
    stderr.writeLine("usage: verify_refinement_artifact <root> <artifact.json> <policy.json> <expected-policy-sha256>")
    return 2
  let checked = verifyRefinementArtifact(paramStr(1), paramStr(2), paramStr(3), paramStr(4))
  if not checked.ok:
    stderr.writeLine("verification rejected: " & checked.message)
    return 1
  echo $checked.report
  0

when isMainModule:
  quit(main())
