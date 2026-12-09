## Strict verification for the checked reversal and fold-fusion profiles.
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
  StrictArtifactShape = tuple[rootTerm, middleTerm, finalTerm, valueType: string,
    telescope: seq[tuple[name, ty: string]], stepIds: seq[string]]

  JsonDuplicateScanner = object
    bytes: string
    pos: int
    document: string

## The complete Nim source closure this verifier is built from: its own
## source, the emitter, and every `src/eponym` module they transitively
## import. A policy pins a SHA-256 for each of these files, so a change
## to any checker-affecting module (unifier, parser, usage checker, ...)
## invalidates previously reviewed policies instead of silently changing
## what "verified" means under an unchanged checker identity. Keep this
## list in sync with the import graph; the exact-set check below rejects
## policies that pin a different set.
const CheckerSourceFiles = [
  "src/eponym/abilities.nim",
  "src/eponym/codegen.nim",
  "src/eponym/egraph.nim",
  "src/eponym/elab.nim",
  "src/eponym/elab_prof.nim",
  "src/eponym/elab_trace.nim",
  "src/eponym/eponym_embed.nim",
  "src/eponym/eponym_init.nim",
  "src/eponym/erasure.nim",
  "src/eponym/mutual_termination.nim",
  "src/eponym/parse_surf.nim",
  "src/eponym/preterm.nim",
  "src/eponym/sha256.nim",
  "src/eponym/unify.nim",
  "src/eponym/usage_check.nim",
  "tools/emit_refinement_ep.nim",
  "tools/verify_refinement_artifact.nim",
]

## SHA-256 of each closure file, computed at compile time from the exact
## sources this binary was built from. Hashing the files on disk at run
## time instead would let a stale binary report (and accept policies
## pinned to) the identity of newer checker sources it is not running:
## build the verifier, change a checker module, refresh the policy pins,
## and the old binary would still verify under the new identity. With
## the hashes embedded, that binary rejects the refreshed policy.
const CheckerSourceHashes = [
  sha256Hex(staticRead("../src/eponym/abilities.nim")),
  sha256Hex(staticRead("../src/eponym/codegen.nim")),
  sha256Hex(staticRead("../src/eponym/egraph.nim")),
  sha256Hex(staticRead("../src/eponym/elab.nim")),
  sha256Hex(staticRead("../src/eponym/elab_prof.nim")),
  sha256Hex(staticRead("../src/eponym/elab_trace.nim")),
  sha256Hex(staticRead("../src/eponym/eponym_embed.nim")),
  sha256Hex(staticRead("../src/eponym/eponym_init.nim")),
  sha256Hex(staticRead("../src/eponym/erasure.nim")),
  sha256Hex(staticRead("../src/eponym/mutual_termination.nim")),
  sha256Hex(staticRead("../src/eponym/parse_surf.nim")),
  sha256Hex(staticRead("../src/eponym/preterm.nim")),
  sha256Hex(staticRead("../src/eponym/sha256.nim")),
  sha256Hex(staticRead("../src/eponym/unify.nim")),
  sha256Hex(staticRead("../src/eponym/usage_check.nim")),
  sha256Hex(staticRead("emit_refinement_ep.nim")),
  sha256Hex(staticRead("verify_refinement_artifact.nim")),
]

proc skipJsonWhitespace(scanner: var JsonDuplicateScanner) =
  while scanner.pos < scanner.bytes.len and scanner.bytes[scanner.pos] in {' ', '\t', '\r', '\n'}:
    inc scanner.pos

proc scanJsonString(scanner: var JsonDuplicateScanner): string =
  let start = scanner.pos
  if scanner.pos >= scanner.bytes.len or scanner.bytes[scanner.pos] != '"':
    raise newException(ValueError, "malformed JSON string in " & scanner.document)
  inc scanner.pos
  while scanner.pos < scanner.bytes.len:
    let current = scanner.bytes[scanner.pos]
    if current == '"':
      let raw = scanner.bytes[start .. scanner.pos]
      inc scanner.pos
      return parseJson(raw).getStr()
    if current == '\\':
      inc scanner.pos
      if scanner.pos >= scanner.bytes.len:
        raise newException(ValueError, "malformed JSON string in " & scanner.document)
      if scanner.bytes[scanner.pos] == 'u':
        if scanner.pos + 4 >= scanner.bytes.len:
          raise newException(ValueError, "malformed JSON string in " & scanner.document)
        scanner.pos += 4
    inc scanner.pos
  raise newException(ValueError, "malformed JSON string in " & scanner.document)

proc scanJsonValue(scanner: var JsonDuplicateScanner)

proc scanJsonObject(scanner: var JsonDuplicateScanner) =
  inc scanner.pos # '{'
  var keys = initHashSet[string]()
  scanner.skipJsonWhitespace()
  if scanner.pos < scanner.bytes.len and scanner.bytes[scanner.pos] == '}':
    inc scanner.pos
    return
  while true:
    scanner.skipJsonWhitespace()
    let key = scanner.scanJsonString()
    if key in keys:
      raise newException(ValueError, "duplicate key in strict " & scanner.document & ": " & key)
    keys.incl(key)
    scanner.skipJsonWhitespace()
    if scanner.pos >= scanner.bytes.len or scanner.bytes[scanner.pos] != ':':
      raise newException(ValueError, "malformed JSON object in " & scanner.document)
    inc scanner.pos
    scanner.scanJsonValue()
    scanner.skipJsonWhitespace()
    if scanner.pos >= scanner.bytes.len:
      raise newException(ValueError, "malformed JSON object in " & scanner.document)
    if scanner.bytes[scanner.pos] == '}':
      inc scanner.pos
      return
    if scanner.bytes[scanner.pos] != ',':
      raise newException(ValueError, "malformed JSON object in " & scanner.document)
    inc scanner.pos

proc scanJsonArray(scanner: var JsonDuplicateScanner) =
  inc scanner.pos # '['
  scanner.skipJsonWhitespace()
  if scanner.pos < scanner.bytes.len and scanner.bytes[scanner.pos] == ']':
    inc scanner.pos
    return
  while true:
    scanner.scanJsonValue()
    scanner.skipJsonWhitespace()
    if scanner.pos >= scanner.bytes.len:
      raise newException(ValueError, "malformed JSON array in " & scanner.document)
    if scanner.bytes[scanner.pos] == ']':
      inc scanner.pos
      return
    if scanner.bytes[scanner.pos] != ',':
      raise newException(ValueError, "malformed JSON array in " & scanner.document)
    inc scanner.pos

proc scanJsonValue(scanner: var JsonDuplicateScanner) =
  scanner.skipJsonWhitespace()
  if scanner.pos >= scanner.bytes.len:
    raise newException(ValueError, "malformed JSON in " & scanner.document)
  case scanner.bytes[scanner.pos]
  of '{': scanner.scanJsonObject()
  of '[': scanner.scanJsonArray()
  of '"': discard scanner.scanJsonString()
  else:
    while scanner.pos < scanner.bytes.len and scanner.bytes[scanner.pos] notin {',', ']', '}'}:
      inc scanner.pos

proc rejectDuplicateJsonKeys(bytes, document: string) =
  var scanner = JsonDuplicateScanner(bytes: bytes, document: document)
  scanner.scanJsonValue()
  scanner.skipJsonWhitespace()
  if scanner.pos != bytes.len:
    raise newException(ValueError, "malformed JSON in " & document)

proc fail(message: string): VerifyResult =
  VerifyResult(ok: false, message: message, report: nil)

proc stringField(node: JsonNode, key: string): string =
  if node.isNil or node.kind != JObject or key notin node or
      node[key].kind != JString: return ""
  node[key].getStr()

proc rejectAdapterDeclarations(node: JsonNode, path: string) =
  ## These strict profiles prove checked Eponym terms only. They cannot
  ## validate host adapters, so fail closed if an artifact or policy tries
  ## to carry adapter metadata that a consumer might mistake for accepted
  ## evidence.
  case node.kind
  of JObject:
    for key, value in node:
      if key.toLowerAscii().contains("adapter"):
        raise newException(ValueError,
          "strict verifier profiles do not accept adapter declarations: " & path & "." & key)
      rejectAdapterDeclarations(value, path & "." & key)
  of JArray:
    for index in 0 ..< node.len:
      rejectAdapterDeclarations(node[index], path & "[" & $index & "]")
  else:
    discard

proc rejectUnknownFields(node: JsonNode, path: string,
    allowed: openArray[string]) =
  if node.kind != JObject: return
  for key in node.keys:
    if key notin allowed:
      raise newException(ValueError,
        "unknown field in strict trust policy: " & path & "." & key)

proc requiredObject(node: JsonNode, key, where: string): JsonNode =
  if node.isNil or node.kind != JObject or key notin node or
      node[key].kind != JObject:
    raise newException(ValueError, where & ": missing object " & key)
  node[key]

proc validateTrustPolicyFields(policy: JsonNode) =
  ## The verifier consumes a closed policy schema. In particular, a
  ## caller-pinned policy cannot attach trust claims that this verifier would
  ## otherwise silently ignore.
  rejectUnknownFields(policy, "policy", ["schema", "profile", "artifact",
    "spec", "checker", "projection", "claim", "sourceHashes",
    "allowedAssumptions"])
  rejectUnknownFields(requiredObject(policy, "artifact", "policy"),
    "policy.artifact", ["path", "sha256"])
  rejectUnknownFields(requiredObject(policy, "spec", "policy"),
    "policy.spec", ["file", "proc", "sha256"])
  rejectUnknownFields(requiredObject(policy, "checker", "policy"),
    "policy.checker", ["implementation", "verifierSha256", "emitterSha256",
      "elabSha256", "codegenSha256", "kernelSha256", "nimVersion",
      "sourceHashes"])
  rejectUnknownFields(requiredObject(policy, "projection", "policy"),
    "policy.projection", ["file", "term", "proof"])
  let claim = requiredObject(policy, "claim", "policy")
  rejectUnknownFields(claim, "policy.claim", ["type", "from", "via", "to",
    "projectionWitness"])
  rejectUnknownFields(requiredObject(claim, "projectionWitness",
    "policy claim"), "policy.claim.projectionWitness",
    ["file", "proc", "args", "direction"])

proc rejectUnknownArtifactFields(node: JsonNode, path: string,
    allowed: openArray[string])

proc validateArtifactFields(artifact: JsonNode) =
  ## The strict profiles intentionally consume only a closed subset of the
  ## refinement document. Metadata unknown to the verifier must not look like
  ## an accepted constraint simply because it is covered by the artifact hash.
  rejectUnknownArtifactFields(artifact, "artifact",
    ["schema", "program", "spec", "nodes", "projection"])
  let schema = stringField(artifact, "schema")
  let spec = requiredObject(artifact, "spec", "artifact")
  if schema == "eponym.refinement/v1.1":
    rejectUnknownArtifactFields(spec, "artifact.spec", ["file", "proc"])
  elif schema == "eponym.refinement/v1.2":
    rejectUnknownArtifactFields(spec, "artifact.spec",
      ["file", "proc", "term", "type", "telescope"])

  let projection = requiredObject(artifact, "projection", "artifact")
  rejectUnknownArtifactFields(projection, "artifact.projection",
    ["file", "term", "proof", "note"])
  let nodes = artifact.getOrDefault("nodes")
  if nodes.kind != JArray:
    raise newException(ValueError, "artifact.nodes must be an array")
  for i in 0 ..< nodes.len:
    let node = nodes[i]
    let path = "artifact.nodes[" & $i & "]"
    let nodeKind = stringField(node, "kind")
    if nodeKind == "spec":
      if schema == "eponym.refinement/v1.1":
        rejectUnknownArtifactFields(node, path,
          ["id", "kind", "status", "term", "file", "note", "from", "to"])
      else:
        rejectUnknownArtifactFields(node, path,
          ["id", "kind", "status", "term", "file"])
    elif nodeKind == "step":
      if schema == "eponym.refinement/v1.1":
        rejectUnknownArtifactFields(node, path, ["id", "kind", "status",
          "parent", "from", "to", "toType", "telescope", "justification",
          "note", "term"])
      else:
        rejectUnknownArtifactFields(node, path, ["id", "kind", "stepKind",
          "parent", "status", "from", "to", "toType", "telescope",
          "justification", "instance", "note"])
    else:
      raise newException(ValueError,
        "unsupported node kind in strict refinement artifact: " & path)
    let telescope = node.getOrDefault("telescope")
    if not telescope.isNil:
      if telescope.kind != JArray:
        raise newException(ValueError, path & ".telescope must be an array")
      for j in 0 ..< telescope.len:
        let binder = telescope[j]
        rejectUnknownArtifactFields(binder,
          path & ".telescope[" & $j & "]", ["name", "type"])
    let justification = node.getOrDefault("justification")
    if not justification.isNil:
      let justificationKind = stringField(justification, "kind")
      case justificationKind
      of "lemma":
        rejectUnknownArtifactFields(justification, path & ".justification",
          ["kind", "file", "proc", "args", "direction", "note"])
      of "induction":
        rejectUnknownArtifactFields(justification, path & ".justification",
          ["kind", "file", "proc", "args", "direction", "eliminator",
            "motive", "note"])
      else:
        raise newException(ValueError,
          "unsupported justification kind in strict refinement artifact: " &
          path & ".justification")

proc rejectUnknownArtifactFields(node: JsonNode, path: string,
    allowed: openArray[string]) =
  if node.kind != JObject: return
  for key in node.keys:
    if key notin allowed:
      raise newException(ValueError,
        "unknown field in strict refinement artifact: " & path & "." & key)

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

proc checkerIdentity(profile: string): JsonNode =
  let checkerRoot = parentDir(parentDir(currentSourcePath()))
  let (commitOutput, commitStatus) = execCmdEx("git -C " & quoteShell(checkerRoot) & " rev-parse HEAD")
  let commit = if commitStatus == 0: commitOutput.strip() else: "unavailable"
  var sourceHashes = newJObject()
  for i, path in CheckerSourceFiles:
    sourceHashes[path] = %CheckerSourceHashes[i]
  %*{
    "profile": profile,
    "commit": commit,
    "implementation": "elab.ModuleDriver -> eponym_init.check",
    "verifierSha256": sourceHashes["tools/verify_refinement_artifact.nim"].getStr(),
    "emitterSha256": sourceHashes["tools/emit_refinement_ep.nim"].getStr(),
    "elabSha256": sourceHashes["src/eponym/elab.nim"].getStr(),
    "codegenSha256": sourceHashes["src/eponym/codegen.nim"].getStr(),
    "kernelSha256": sourceHashes["src/eponym/eponym_init.nim"].getStr(),
    "nimVersion": NimVersion,
    "sourceHashes": sourceHashes
  }

proc checkPinnedCheckerIdentity(policy: JsonNode, profile: string) =
  let expected = requiredObject(policy, "checker", "policy")
  let actual = checkerIdentity(profile)
  for field in ["implementation", "verifierSha256", "emitterSha256",
      "elabSha256", "codegenSha256", "kernelSha256", "nimVersion"]:
    if stringField(expected, field) != stringField(actual, field):
      raise newException(ValueError,
        "checker identity mismatch for " & field)
  # The pinned checker source closure must match exactly: every module
  # this verifier is built from pinned at its current hash, and no
  # extra entries a reviewer might mistake for enforced pins.
  let pinnedSources = expected.getOrDefault("sourceHashes")
  if pinnedSources.isNil or pinnedSources.kind != JObject:
    raise newException(ValueError,
      "policy checker needs sourceHashes for the complete checker source closure")
  let actualSources = actual["sourceHashes"]
  for path in CheckerSourceFiles:
    if path notin pinnedSources:
      raise newException(ValueError,
        "checker sourceHashes missing pin for " & path)
    if pinnedSources[path].kind != JString or
        pinnedSources[path].getStr() != actualSources[path].getStr():
      raise newException(ValueError,
        "checker source hash mismatch for " & path)
  for path in pinnedSources.keys:
    if path notin actualSources:
      raise newException(ValueError,
        "checker sourceHashes pins a source outside the checker closure: " & path)

proc checkReversalShape(artifact, policy: JsonNode): StrictArtifactShape =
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

proc checkGeneralizedReversalShape(artifact, policy: JsonNode): StrictArtifactShape =
  ## Closed v1.2 profile for PR #641's instance-checked accumulator
  ## generalization. It accepts this exact linear proof shape only; v1.2
  ## schema support by itself does not authorize other transitions.
  if stringField(artifact, "schema") != "eponym.refinement/v1.2" or
      stringField(artifact, "program") != "reversal-generalized":
    raise newException(ValueError,
      "generalized reversal profile requires v1.2 reversal-generalized")
  let spec = requiredObject(artifact, "spec", "artifact")
  let policySpec = requiredObject(policy, "spec", "policy")
  if stringField(spec, "file") != "lib/reverse.ep" or
      stringField(spec, "proc") != "reverse" or
      stringField(policySpec, "file") != "lib/reverse.ep" or
      stringField(policySpec, "proc") != "reverse":
    raise newException(ValueError,
      "generalized reversal profile requires lib/reverse.ep:reverse")
  if stringField(spec, "term") != "reverse A xs" or
      stringField(spec, "type") != "List A":
    raise newException(ValueError, "unsupported generalized reversal spec")

  let rootTel = spec.getOrDefault("telescope")
  if rootTel.isNil or rootTel.kind != JArray or rootTel.len != 2 or
      stringField(rootTel[0], "name") != "A" or
      stringField(rootTel[0], "type") != "Univ" or
      stringField(rootTel[1], "name") != "xs" or
      stringField(rootTel[1], "type") != "List A":
    raise newException(ValueError, "generalized reversal requires telescope (A:Univ, xs:List A)")

  let nodes = artifact.getOrDefault("nodes")
  if nodes.isNil or nodes.kind != JArray or nodes.len != 3:
    raise newException(ValueError,
      "generalized reversal profile requires one spec root and two steps")
  let root = nodes[0]
  let generalize = nodes[1]
  let rewrite = nodes[2]
  if stringField(root, "id") != "rev-generalize-acc" or
      stringField(root, "kind") != "spec" or
      stringField(root, "file") != "lib/reverse.ep" or
      stringField(root, "term") != "reverse A xs" or
      stringField(generalize, "id") != "rev-generalize" or
      stringField(generalize, "kind") != "step" or
      stringField(rewrite, "id") != "rev-acc-correct" or
      stringField(rewrite, "kind") != "step":
    raise newException(ValueError, "generalized reversal has unsupported node identities or order")
  for node in nodes:
    if stringField(node, "status") != "checked":
      raise newException(ValueError, "strict verifier rejects speculative or open nodes")
  if stringField(generalize, "parent") != stringField(root, "id") or
      stringField(rewrite, "parent") != stringField(generalize, "id"):
    raise newException(ValueError, "generalized reversal steps must form one checked chain")

  let generalizeTel = generalize.getOrDefault("telescope")
  let rewriteTel = rewrite.getOrDefault("telescope")
  if generalizeTel.isNil or generalizeTel.kind != JArray or generalizeTel.len != 3 or
      generalizeTel[0] != rootTel[0] or generalizeTel[1] != rootTel[1] or
      stringField(generalizeTel[2], "name") != "acc" or
      stringField(generalizeTel[2], "type") != "List A" or
      rewriteTel != generalizeTel:
    raise newException(ValueError,
      "generalize must add only trailing acc:List A and rewrite must preserve that telescope")
  if stringField(generalize, "stepKind") != "generalize" or
      stringField(rewrite, "stepKind") != "rewrite" or
      stringField(generalize, "from") != "reverse A xs" or
      stringField(generalize, "to") != "append A (reverse A xs) acc" or
      stringField(generalize, "toType") != "List A" or
      stringField(rewrite, "from") != stringField(generalize, "to") or
      stringField(rewrite, "to") != "revAcc A xs acc" or
      stringField(rewrite, "toType") != "List A":
    raise newException(ValueError, "generalized reversal transition endpoints are unsupported")
  let instance = generalize.getOrDefault("instance")
  if instance.isNil or instance.kind != JObject or instance.len != 1 or
      stringField(instance, "acc") != "nil A":
    raise newException(ValueError,
      "generalize instance must specialize acc to nil A in this profile")

  let genJustification = requiredObject(generalize, "justification", "generalize step")
  let genArgs = genJustification.getOrDefault("args")
  if stringField(genJustification, "kind") != "lemma" or
      stringField(genJustification, "file") != "lib/list.ep" or
      stringField(genJustification, "proc") != "appendNilR" or
      stringField(genJustification, "direction") != "sym" or
      genArgs.isNil or genArgs.kind != JArray or
      genArgs.len != 2 or
      genArgs[0].getStr() != "A" or
      genArgs[1].getStr() != "reverse A xs":
    raise newException(ValueError, "unsupported justification for accumulator generalization")
  let rewriteJustification = requiredObject(rewrite, "justification", "rewrite step")
  let rewriteArgs = rewriteJustification.getOrDefault("args")
  if stringField(rewriteJustification, "kind") != "induction" or
      stringField(rewriteJustification, "file") != "lib/reverse.ep" or
      stringField(rewriteJustification, "proc") != "revAccCorrect" or
      stringField(rewriteJustification, "eliminator") != "listElim" or
      stringField(rewriteJustification, "direction") != "sym" or
      stringField(rewriteJustification, "motive") !=
        "Pi(acc: List A, Eq (List A) (revAcc A u acc) (append A (reverse A u) acc))" or
      rewriteArgs.isNil or rewriteArgs.kind != JArray or
      rewriteArgs.len != 3 or
      rewriteArgs[0].getStr() != "A" or
      rewriteArgs[1].getStr() != "xs" or
      rewriteArgs[2].getStr() != "acc":
    raise newException(ValueError, "unsupported justification for generalized accumulator step")

  let projection = requiredObject(artifact, "projection", "artifact")
  let policyProjection = requiredObject(policy, "projection", "policy")
  for field in ["file", "term", "proof"]:
    if stringField(projection, field) != stringField(policyProjection, field):
      raise newException(ValueError, "artifact projection " & field & " does not match policy")
  if stringField(projection, "file") != "lib/reverse.ep" or
      stringField(projection, "term") != "revAcc" or
      stringField(projection, "proof") != "revAccNil":
    raise newException(ValueError, "generalized reversal requires projection revAcc/revAccNil")
  let claim = requiredObject(policy, "claim", "policy")
  result.rootTerm = "reverse A xs"
  result.middleTerm = "append A (reverse A xs) (nil A)"
  result.finalTerm = "revAcc A xs (nil A)"
  result.valueType = "List A"
  if stringField(claim, "from") != result.rootTerm or
      stringField(claim, "via") != result.middleTerm or
      stringField(claim, "to") != result.finalTerm or
      stringField(claim, "type") != result.valueType:
    raise newException(ValueError, "generalized reversal claim does not match the fixed instance endpoints")
  let witness = requiredObject(claim, "projectionWitness", "policy claim")
  let witnessArgs = witness.getOrDefault("args")
  if stringField(witness, "file") != "lib/reverse.ep" or
      stringField(witness, "proc") != "revAccNil" or
      stringField(witness, "direction") != "sym" or
      witnessArgs.kind != JArray or witnessArgs.len != 2 or
      witnessArgs[0].getStr() != "A" or witnessArgs[1].getStr() != "xs":
    raise newException(ValueError, "unsupported revAccNil projection witness in policy")
  result.telescope = @[ ("A", "Univ"), ("xs", "List A") ]

proc checkFoldFusionShape(artifact, policy: JsonNode): StrictArtifactShape =
  if stringField(artifact, "schema") != "eponym.refinement/v1.1" or
      stringField(artifact, "program") != "fold-fusion":
    raise newException(ValueError,
      "fold-fusion profile requires schema eponym.refinement/v1.1 and program=fold-fusion")
  let spec = requiredObject(artifact, "spec", "artifact")
  let policySpec = requiredObject(policy, "spec", "policy")
  let specFile = "examples/refinement-fold-fusion.ep"
  if stringField(spec, "file") != specFile or
      stringField(spec, "proc") != "mapThenLength" or
      stringField(policySpec, "file") != specFile or
      stringField(policySpec, "proc") != "mapThenLength":
    raise newException(ValueError,
      "fold-fusion profile requires examples/refinement-fold-fusion.ep:mapThenLength")

  let nodes = artifact.getOrDefault("nodes")
  if nodes.kind != JArray or nodes.len != 2:
    raise newException(ValueError,
      "fold-fusion profile requires one spec root and one checked step")
  let root = nodes[0]
  let step = nodes[1]
  if stringField(root, "kind") != "spec" or
      stringField(root, "id") != "fold-fusion-spec" or
      stringField(step, "kind") != "step" or
      stringField(step, "id") != "fold-fusion-step" or
      stringField(step, "parent") != "fold-fusion-spec":
    raise newException(ValueError,
      "fold-fusion profile has unsupported node identities or order")
  for node in nodes:
    if stringField(node, "status") != "checked":
      raise newException(ValueError,
        "strict verifier rejects speculative or open nodes")

  result.rootTerm = "mapThenLength xs"
  result.middleTerm = "lengthAfterMap xs"
  result.finalTerm = result.middleTerm
  result.valueType = "Nat"
  result.telescope = @[("xs", "List Nat")]
  result.stepIds = @[stringField(step, "id")]
  if stringField(root, "file") != specFile or
      stringField(root, "term") != result.rootTerm or
      stringField(step, "from") != result.rootTerm or
      stringField(step, "to") != result.finalTerm or
      stringField(step, "toType") != result.valueType:
    raise newException(ValueError,
      "fold-fusion step endpoints do not match the pinned mapThenLength claim")
  let telescope = step.getOrDefault("telescope")
  if telescope.kind != JArray or telescope.len != 1 or
      stringField(telescope[0], "name") != "xs" or
      stringField(telescope[0], "type") != "List Nat":
    raise newException(ValueError,
      "fold-fusion profile requires telescope (xs:List Nat)")

  let justification = requiredObject(step, "justification", "fold-fusion step")
  let args = justification.getOrDefault("args")
  let expectedArgs = @[
    "Nat", "Nat", "lam(u: List Nat) => Nat", "zero",
    "lam(x: Nat) => lam(tl: List Nat) => lam(ih: Nat) => suc ih", "suc", "xs"]
  if stringField(justification, "kind") != "lemma" or
      stringField(justification, "file") != "lib/schemes.ep" or
      stringField(justification, "proc") != "cataMapFusion" or
      args.kind != JArray or args.len != expectedArgs.len:
    raise newException(ValueError,
      "fold-fusion step must cite the pinned cataMapFusion specialization")
  for i, expected in expectedArgs:
    if args[i].kind != JString or args[i].getStr() != expected:
      raise newException(ValueError,
        "fold-fusion cataMapFusion argument " & $i & " does not match the pinned instance")

  let projection = requiredObject(artifact, "projection", "artifact")
  let policyProjection = requiredObject(policy, "projection", "policy")
  for field in ["file", "term", "proof"]:
    if stringField(projection, field) != stringField(policyProjection, field):
      raise newException(ValueError,
        "artifact projection " & field & " does not match policy")
  if stringField(projection, "file") != specFile or
      stringField(projection, "term") != "mapThenLength" or
      stringField(projection, "proof") != "mapThenLengthProof":
    raise newException(ValueError,
      "fold-fusion profile requires the pinned mapThenLength projection")

  let claim = requiredObject(policy, "claim", "policy")
  if stringField(claim, "from") != result.rootTerm or
      stringField(claim, "via") != result.finalTerm or
      stringField(claim, "to") != result.finalTerm or
      stringField(claim, "type") != result.valueType:
    raise newException(ValueError,
      "fold-fusion claim does not match the fixed mapThenLength endpoints")
  let witness = requiredObject(claim, "projectionWitness", "policy claim")
  let witnessArgs = witness.getOrDefault("args")
  if stringField(witness, "file") != specFile or
      stringField(witness, "proc") != "mapThenLengthProof" or
      stringField(witness, "direction") != "fwd" or
      witnessArgs.kind != JArray or witnessArgs.len != 1 or
      witnessArgs[0].kind != JString or witnessArgs[0].getStr() != "xs":
    raise newException(ValueError,
      "fold-fusion policy must pin mapThenLengthProof xs in the forward direction")

proc verificationDeclarations(shape: StrictArtifactShape,
    claim: JsonNode): string =
  let args = shape.telescope.mapIt("(" & it.name & " : " & it.ty & ")").join(" ")
  let binderNames = shape.telescope.mapIt(it.name)
  let stepProofs = shape.stepIds.mapIt("(" & it.replace('-', '_') & "_eq " &
    binderNames.join(" ") & ")")
  let equalityTy = "Eq (" & shape.valueType & ") (" & shape.rootTerm & ") (" & shape.finalTerm & ")"
  let chainProof = if shape.stepIds.len == 1:
    stepProofs[0]
  else:
    "calc" & $shape.stepIds.len & " (" & shape.valueType & ") " &
      ( @[shape.rootTerm, shape.middleTerm, shape.finalTerm]
        .mapIt("(" & it & ")").join(" ") ) & " " & stepProofs.join(" ")
  result = "\nproc __eponym_artifact_chain " & args & " : " & equalityTy & " =\n" &
    "  " & chainProof & "\n\n"
  let witness = requiredObject(claim, "projectionWitness", "policy claim")
  let direction = stringField(witness, "direction")
  let proofArgs = witness.getOrDefault("args")
  var proofCall = stringField(witness, "proc")
  for proofArg in proofArgs:
    if proofArg.kind != JString:
      raise newException(ValueError, "projection witness args must be strings")
    proofCall.add(" " & proofArg.getStr())
  let proof = if direction == "sym":
    "sym (" & shape.valueType & ") (" & shape.finalTerm & ") (" & shape.rootTerm & ") (" & proofCall & ")"
  else:
    proofCall
  result.add("proc __eponym_projection_witness " & args & " : " & equalityTy & " =\n  " & proof & "\n")

proc projectionVerificationDeclaration(shape: StrictArtifactShape,
    claim: JsonNode): string =
  let args = shape.telescope.mapIt("(" & it.name & " : " & it.ty & ")").join(" ")
  let equalityTy = "Eq (" & shape.valueType & ") (" & shape.rootTerm & ") (" & shape.finalTerm & ")"
  let witness = requiredObject(claim, "projectionWitness", "policy claim")
  let direction = stringField(witness, "direction")
  let proofArgs = witness.getOrDefault("args")
  var proofCall = stringField(witness, "proc")
  for proofArg in proofArgs:
    if proofArg.kind != JString:
      raise newException(ValueError, "projection witness args must be strings")
    proofCall.add(" " & proofArg.getStr())
  let proof = if direction == "sym":
    "sym (" & shape.valueType & ") (" & shape.finalTerm & ") (" & shape.rootTerm & ") (" & proofCall & ")"
  else:
    proofCall
  "\nproc __eponym_projection_witness " & args & " : " & equalityTy & " =\n  " & proof & "\n"

proc policyChainDeclaration(shape: StrictArtifactShape): string =
  let args = shape.telescope.mapIt("(" & it.name & " : " & it.ty & ")").join(" ")
  let binderNames = shape.telescope.mapIt(it.name)
  let equalityTy = "Eq (" & shape.valueType & ") (" & shape.rootTerm & ") (" & shape.finalTerm & ")"
  "\nproc __eponym_artifact_policy_chain " & args & " : " & equalityTy &
    " =\n  __eponym_artifact_chain " & binderNames.join(" ") & "\n"

proc verifyRefinementArtifact*(rootDir, artifactRelPath, policyRelPath,
    expectedPolicyHash: string): VerifyResult =
  var tempDir = ""
  try:
    let root = expandFilename(rootDir)
    let artifactPath = resolveInside(root, artifactRelPath)
    let policyPath = resolveInside(root, policyRelPath)
    let artifactBytes = readFile(artifactPath)
    let policyBytes = readFile(policyPath)
    rejectDuplicateJsonKeys(artifactBytes, "refinement artifact")
    rejectDuplicateJsonKeys(policyBytes, "trust policy")
    if expectedPolicyHash.len != 64 or expectedPolicyHash.toLowerAscii() != expectedPolicyHash:
      return fail("caller-supplied policy digest must be 64 lowercase SHA-256 hex characters")
    if sha256Hex(policyBytes) != expectedPolicyHash:
      return fail("trust policy SHA-256 does not match caller-pinned digest")

    let artifact = parseJson(artifactBytes)
    let policy = parseJson(policyBytes)
    rejectAdapterDeclarations(artifact, "artifact")
    rejectAdapterDeclarations(policy, "policy")
    validateArtifactFields(artifact)
    if stringField(policy, "schema") != "eponym.trust-policy/v1":
      return fail("unsupported trust policy schema")
    validateTrustPolicyFields(policy)
    let profile = stringField(policy, "profile")
    if profile notin ["reversal-v1", "reversal-v1.2-generalize", "fold-fusion-v1"]:
      return fail("unsupported strict verifier profile")
    checkPinnedCheckerIdentity(policy, profile)
    let pinnedArtifact = requiredObject(policy, "artifact", "policy")
    if stringField(pinnedArtifact, "path") != artifactRelPath:
      return fail("artifact path does not match policy pin")
    if stringField(pinnedArtifact, "sha256") != sha256Hex(artifactBytes):
      return fail("refinement artifact SHA-256 does not match policy pin")

    let shape = case profile
      of "reversal-v1": checkReversalShape(artifact, policy)
      of "reversal-v1.2-generalize": checkGeneralizedReversalShape(artifact, policy)
      else: checkFoldFusionShape(artifact, policy)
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
    var generated = readFile(generatedPath)
    let claim = requiredObject(policy, "claim", "policy")
    if profile in ["reversal-v1", "fold-fusion-v1"]:
      if profile == "reversal-v1":
        let calcPath = resolveInside(root, "lib/calc.ep")
        let firstProc = generated.find("\nproc ")
        if firstProc < 0: return fail("emitter produced no step declarations")
        let calcImport = "import \"" & relativePath(calcPath, tempDir).replace('\\', '/') & "\"\n"
        generated = generated[0 .. firstProc] & calcImport & generated[firstProc + 1 .. ^1]
      generated.add(verificationDeclarations(shape, claim))
    else:
      generated.add(policyChainDeclaration(shape))
      generated.add(projectionVerificationDeclaration(shape, claim))
    writeFile(generatedPath, generated)

    var driver = initModuleDriver()
    discard driver.elabFile(generatedPath)
    if "__eponym_artifact_chain" notin driver.allDefs or
        "__eponym_projection_witness" notin driver.allDefs:
      return fail("kernel checker did not register both verification declarations")
    if profile == "reversal-v1.2-generalize" and
        "__eponym_artifact_policy_chain" notin driver.allDefs:
      return fail("kernel checker did not register the policy-bound v1.2 artifact chain")

    var allDefs: seq[ElabDef] = @[]
    for _, definition in driver.allDefs: allDefs.add(definition)
    let graph = buildDefinitionDependencyGraph(driver.globals, allDefs)
    var actualAssumptions = initHashSet[string]()
    let checkedChainName = if profile == "reversal-v1.2-generalize":
      "__eponym_artifact_policy_chain"
    else:
      "__eponym_artifact_chain"
    for name in reachableAllPostulateDependenciesWithGraph(
        driver.allDefs[checkedChainName], driver.globals, graph):
      actualAssumptions.incl(name)
    for name in reachableAllPostulateDependenciesWithGraph(
        driver.allDefs["__eponym_projection_witness"], driver.globals, graph):
      actualAssumptions.incl(name)
    var allowed = initHashSet[string]()
    let allowedNode = policy.getOrDefault("allowedAssumptions")
    if "allowedAssumptions" notin policy or allowedNode.kind != JArray:
      return fail("policy allowedAssumptions must be an array")
    var duplicateAssumptions: seq[string] = @[]
    for name in allowedNode:
      if name.kind != JString: return fail("allowedAssumptions entries must be strings")
      let assumption = name.getStr()
      if assumption in allowed:
        duplicateAssumptions.add(assumption)
      else:
        allowed.incl(assumption)
    duplicateAssumptions.sort()
    if duplicateAssumptions.len > 0:
      return fail("duplicate allowed assumptions: " & duplicateAssumptions.join(", "))
    var unauthorized: seq[string] = @[]
    for name in actualAssumptions:
      if name notin allowed: unauthorized.add(name)
    unauthorized.sort()
    if unauthorized.len > 0:
      return fail("unapproved reachable postulates: " & unauthorized.join(", "))
    var unused: seq[string] = @[]
    for name in allowed:
      if name notin actualAssumptions: unused.add(name)
    unused.sort()
    if unused.len > 0:
      return fail("unused allowed assumptions: " & unused.join(", "))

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
    let projection = requiredObject(artifact, "projection", "artifact")
    let projectionWitness = requiredObject(
      requiredObject(policy, "claim", "policy"), "projectionWitness", "policy claim")
    let report = %*{
      "status": "verified-kernel-checked-relative-to-policy",
      "profile": profile,
      "artifactSha256": sha256Hex(artifactBytes),
      "policySha256": sha256Hex(policyBytes),
      "spec": {
        "file": policySpecFile,
        "proc": stringField(policySpec, "proc"),
        "sha256": specHash
      },
      "checker": checkerIdentity(profile),
      "claim": {
        "type": shape.valueType,
        "from": shape.rootTerm,
        "to": shape.finalTerm,
        "projection": stringField(projection, "term"),
        "projectionProof": stringField(projection, "proof"),
        "projectionProofDirection": stringField(projectionWitness, "direction")
      },
      "sourceHashes": hashes,
      "assumptions": assumptions,
      "runtimeSemantics": "not-verified; host adapters remain a separate trust boundary",
      "acceptanceScope": {
        "proof": "verified-relative-to-pinned-policy",
        "specificationFidelity": "assumed",
        "nimCodegen": "not-verified",
        "hostAdapters": "not-verified",
        "runtimeBehavior": "not-established"
      }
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
