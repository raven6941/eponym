## Consumer-side acceptance of an agent-produced checked result (#811).
##
## Usage:
##   nim c -r --path:src --path:src/eponym --path:tools \
##     tools/accept_agent_bundle.nim <bundle.json> <consumer-root> \
##     <expected-policy-sha256>
##
## The bundle (schema `eponym.agent-refinement-bundle/v1`) is untrusted
## producer output: the exact Nim document, proof/spec source, refinement
## artifact, trust policy, the full `.ep` source closure, and the producer's
## checked-state receipt. Acceptance never trusts producer-side statuses or
## hashes refreshed inside the bundle. The caller pins the trust policy by
## SHA-256 outside the bundle; the policy in turn pins the artifact, spec,
## source closure, checker identity, claim, and exact allowed assumptions,
## and the strict verifier re-checks the actual proof against that claim.
##
## The consumer root must not exist yet or be empty, so no producer cache,
## `.git` metadata, or stale files can leak into the verdict. On acceptance
## the materialized files stay in the consumer root for the caller to compile
## and run through ordinary Nim; host runtime semantics remain unverified.
##
## Exit codes: 0 accepted, 1 rejected, 2 usage error. The verdict is one
## JSON object on stdout in both the accepted and rejected cases.

import std/[json, os, sets, strutils, unicode]
import sha256
import verify_refinement_artifact

const BundleSchema = "eponym.agent-refinement-bundle/v1"
const VerdictSchema = "eponym.agent-bundle-acceptance/v1"

type
  BundleFile = object
    path: string
    source: string
  Bundle = object
    document: BundleFile
    proofSource: BundleFile
    artifact: BundleFile
    policy: BundleFile
    sources: seq[BundleFile]
    receipt: JsonNode

proc reject(reason: string): int =
  echo $(%*{
    "schema": VerdictSchema,
    "status": "rejected",
    "reason": reason,
    "proof": "not-verified",
    "producerReceiptTrusted": false,
    "hostRuntime": "not-verified; host adapters remain a separate trust boundary"
  })
  1

# Duplicate keys are rejected before parsing: Nim's JSON parser silently
# keeps the last value, which would let a producer smuggle a second policy
# or source past a reader that sees the first.
type DupScanner = object
  bytes: string
  pos: int

proc skipWs(s: var DupScanner) =
  while s.pos < s.bytes.len and s.bytes[s.pos] in {' ', '\t', '\n', '\r'}:
    inc s.pos

proc scanString(s: var DupScanner): string =
  if s.pos >= s.bytes.len or s.bytes[s.pos] != '"':
    raise newException(ValueError, "malformed bundle JSON: expected string")
  inc s.pos
  while s.pos < s.bytes.len:
    let c = s.bytes[s.pos]
    if c == '"':
      inc s.pos
      return
    if c == '\\':
      if s.pos + 1 >= s.bytes.len:
        raise newException(ValueError, "malformed bundle JSON: bad escape")
      let esc = s.bytes[s.pos + 1]
      if esc == 'u':
        if s.pos + 5 >= s.bytes.len:
          raise newException(ValueError, "malformed bundle JSON: bad \\u escape")
        let code = parseHexInt(s.bytes[s.pos + 2 .. s.pos + 5])
        result.add(Rune(code).toUTF8)
        s.pos += 6
      else:
        result.add(case esc
          of '"': "\""
          of '\\': "\\"
          of '/': "/"
          of 'b': "\b"
          of 'f': "\f"
          of 'n': "\n"
          of 'r': "\r"
          of 't': "\t"
          else: raise newException(ValueError,
            "malformed bundle JSON: bad escape"))
        s.pos += 2
    else:
      result.add(c)
      inc s.pos
  raise newException(ValueError, "malformed bundle JSON: unterminated string")

proc scanValue(s: var DupScanner)

proc scanObject(s: var DupScanner) =
  inc s.pos # '{'
  var seen = initHashSet[string]()
  s.skipWs()
  if s.pos < s.bytes.len and s.bytes[s.pos] == '}':
    inc s.pos
    return
  while true:
    s.skipWs()
    let key = s.scanString()
    if key in seen:
      raise newException(ValueError, "duplicate key in bundle: " & key)
    seen.incl(key)
    s.skipWs()
    if s.pos >= s.bytes.len or s.bytes[s.pos] != ':':
      raise newException(ValueError, "malformed bundle JSON: expected ':'")
    inc s.pos
    s.scanValue()
    s.skipWs()
    if s.pos < s.bytes.len and s.bytes[s.pos] == ',':
      inc s.pos
    elif s.pos < s.bytes.len and s.bytes[s.pos] == '}':
      inc s.pos
      return
    else:
      raise newException(ValueError, "malformed bundle JSON: expected ',' or '}'")

proc scanArray(s: var DupScanner) =
  inc s.pos # '['
  s.skipWs()
  if s.pos < s.bytes.len and s.bytes[s.pos] == ']':
    inc s.pos
    return
  while true:
    s.scanValue()
    s.skipWs()
    if s.pos < s.bytes.len and s.bytes[s.pos] == ',':
      inc s.pos
    elif s.pos < s.bytes.len and s.bytes[s.pos] == ']':
      inc s.pos
      return
    else:
      raise newException(ValueError, "malformed bundle JSON: expected ',' or ']'")

proc scanValue(s: var DupScanner) =
  s.skipWs()
  if s.pos >= s.bytes.len:
    raise newException(ValueError, "malformed bundle JSON: unexpected end")
  case s.bytes[s.pos]
  of '{': s.scanObject()
  of '[': s.scanArray()
  of '"': discard s.scanString()
  else:
    while s.pos < s.bytes.len and
        s.bytes[s.pos] notin {' ', '\t', '\n', '\r', ',', '}', ']'}:
      inc s.pos

proc rejectDuplicateKeys(bytes: string) =
  var s = DupScanner(bytes: bytes)
  s.scanValue()
  s.skipWs()
  if s.pos != s.bytes.len:
    raise newException(ValueError, "malformed bundle JSON: trailing content")

proc exactFields(node: JsonNode, where: string, fields: openArray[string]) =
  if node.kind != JObject:
    raise newException(ValueError, where & " must be a JSON object")
  for key in node.keys:
    if key notin fields:
      raise newException(ValueError, "unknown field in " & where & ": " & key)
  for field in fields:
    if field notin node:
      raise newException(ValueError, "missing field in " & where & ": " & field)

proc checkedPath(path, where, suffix: string): string =
  ## Bundle paths are materialization paths inside the consumer root:
  ## relative, forward-slash, no traversal, no hidden producer state.
  if path.len == 0 or path.isAbsolute or '\\' in path or
      path.startsWith("./") or path.endsWith("/"):
    raise newException(ValueError, "invalid bundle path for " & where & ": " & path)
  for part in path.split('/'):
    if part.len == 0 or part == "." or part == ".." or part == ".git":
      raise newException(ValueError,
        "invalid bundle path for " & where & ": " & path)
  if not path.endsWith(suffix):
    raise newException(ValueError,
      "bundle path for " & where & " must end in " & suffix & ": " & path)
  path

proc bundleFile(node: JsonNode, where, suffix: string): BundleFile =
  exactFields(node, where, ["path", "source"])
  if node["path"].kind != JString or node["source"].kind != JString:
    raise newException(ValueError, where & " path and source must be strings")
  result.path = checkedPath(node["path"].getStr(), where, suffix)
  result.source = node["source"].getStr()
  if result.source.len == 0:
    raise newException(ValueError, where & " source must not be empty")

proc parseBundle(bytes: string): Bundle =
  rejectDuplicateKeys(bytes)
  let root = parseJson(bytes)
  exactFields(root, "bundle", ["schema", "document", "proofSource",
    "artifact", "policy", "sources", "producerReceipt"])
  if root["schema"].kind != JString or root["schema"].getStr() != BundleSchema:
    raise newException(ValueError, "unsupported bundle schema")
  result.document = bundleFile(root["document"], "document", ".nim")
  result.proofSource = bundleFile(root["proofSource"], "proofSource", ".ep")
  result.artifact = bundleFile(root["artifact"], "artifact", ".json")
  result.policy = bundleFile(root["policy"], "policy", ".json")
  if root["sources"].kind != JArray:
    raise newException(ValueError, "bundle sources must be an array")
  for i, entry in root["sources"].elems:
    result.sources.add(bundleFile(entry, "sources[" & $i & "]", ".ep"))
  var paths = initHashSet[string]()
  for f in @[result.document, result.proofSource, result.artifact,
      result.policy] & result.sources:
    if f.path in paths:
      raise newException(ValueError, "duplicate bundle path: " & f.path)
    paths.incl(f.path)
  # The receipt is producer evidence only. It must at least be the versioned
  # checked-state receipt for this exact document; acceptance below does not
  # rely on it for proof validity or caller authorization.
  let receipt = root["producerReceipt"]
  exactFields(receipt, "producerReceipt", ["schema", "stateId",
    "sourceDigests", "assurance", "strictArtifactVerified"])
  if receipt["schema"].getStr() != "eponym.checked-state-receipt/v1" or
      receipt["assurance"].getStr() != "server-checked-state-only" or
      receipt["strictArtifactVerified"].kind != JBool or
      receipt["strictArtifactVerified"].getBool():
    raise newException(ValueError, "unsupported producer receipt")
  if receipt["sourceDigests"].kind != JArray:
    raise newException(ValueError, "producer receipt sourceDigests must be an array")
  var documentDigest = ""
  for entry in receipt["sourceDigests"]:
    if entry.kind == JObject and entry.getOrDefault("role").getStr() == "document":
      documentDigest = entry.getOrDefault("sha256").getStr()
  if documentDigest != sha256Hex(result.document.source):
    raise newException(ValueError,
      "bundle document does not match producer receipt digest")
  result.receipt = receipt

proc main(): int =
  if paramCount() != 3:
    stderr.writeLine("usage: accept_agent_bundle <bundle.json> " &
      "<consumer-root> <expected-policy-sha256>")
    return 2
  let bundlePath = paramStr(1)
  let consumerRoot = paramStr(2)
  let expectedPolicyHash = paramStr(3)
  var bundle: Bundle
  try:
    bundle = parseBundle(readFile(bundlePath))
  except CatchableError as e:
    return reject(e.msg)
  # Caller authorization first: the policy inside the bundle counts only if
  # it is byte-identical to the policy the caller pinned outside the bundle.
  # A producer that weakens the spec and refreshes every hash inside the
  # bundle still fails here, or against the pinned policy's own pins below.
  if expectedPolicyHash.len != 64 or
      expectedPolicyHash.toLowerAscii() != expectedPolicyHash:
    return reject("caller-supplied policy digest must be 64 lowercase " &
      "SHA-256 hex characters")
  if sha256Hex(bundle.policy.source) != expectedPolicyHash:
    return reject("bundle policy SHA-256 does not match caller-pinned digest")
  try:
    let policy = parseJson(bundle.policy.source)
    let artifact = parseJson(bundle.artifact.source)
    if policy["artifact"]["path"].getStr() != bundle.artifact.path:
      return reject("bundle artifact path does not match policy pin")
    if policy["spec"]["file"].getStr() != bundle.proofSource.path:
      return reject("bundle proof source path does not match policy spec pin")
    if artifact["spec"]["file"].getStr() != bundle.proofSource.path:
      return reject("bundle proof source path does not match artifact spec")
  except CatchableError as e:
    return reject("malformed bundle policy or artifact: " & e.msg)
  if dirExists(consumerRoot):
    for _ in walkDir(consumerRoot):
      return reject("consumer root is not empty: " & consumerRoot)
  elif fileExists(consumerRoot):
    return reject("consumer root is not a directory: " & consumerRoot)
  try:
    createDir(consumerRoot)
    for f in @[bundle.document, bundle.proofSource, bundle.artifact,
        bundle.policy] & bundle.sources:
      let dest = consumerRoot / f.path
      createDir(parentDir(dest))
      writeFile(dest, f.source)
  except CatchableError as e:
    return reject("could not materialize bundle: " & e.msg)
  let verified = verifyRefinementArtifact(consumerRoot, bundle.artifact.path,
    bundle.policy.path, expectedPolicyHash)
  if not verified.ok:
    return reject(verified.message)
  echo $(%*{
    "schema": VerdictSchema,
    "status": "accepted",
    "document": bundle.document.path,
    "proofSource": bundle.proofSource.path,
    "producerReceipt": {
      "stateId": bundle.receipt["stateId"].getStr(),
      "assurance": "server-checked-state-only",
      "trustedForAcceptance": false
    },
    "verification": verified.report,
    "hostRuntime": "not-verified; compile and run the materialized " &
      "document through ordinary Nim as a separate step"
  })
  0

when isMainModule:
  quit(main())
