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
## On rejection after materialization the materialized files are removed
## again (and the root too, if this tool created it), so a rejected bundle
## leaves nothing behind to compile by mistake and the same root can be
## retried with a corrected bundle.
##
## Exit codes: 0 accepted, 1 rejected, 2 usage error. The verdict is one
## JSON object on stdout in both the accepted and rejected cases.

import std/[json, os, strutils]
import agent_bundle
import sha256
import verify_refinement_artifact

const VerdictSchema = "eponym.agent-bundle-acceptance/v1"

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
    checkBundlePins(bundle)
  except CatchableError as e:
    return reject("malformed bundle policy or artifact: " & e.msg)
  let rootExisted = dirExists(consumerRoot)
  if rootExisted:
    for _ in walkDir(consumerRoot):
      return reject("consumer root is not empty: " & consumerRoot)
  elif fileExists(consumerRoot):
    return reject("consumer root is not a directory: " & consumerRoot)
  proc cleanupMaterialized() =
    ## Undo materialization after a rejection: the root was empty or
    ## absent before this run, so everything in it is ours to remove.
    try:
      if rootExisted:
        for kind, path in walkDir(consumerRoot):
          if kind in {pcDir, pcLinkToDir}: removeDir(path)
          else: removeFile(path)
      elif dirExists(consumerRoot):
        removeDir(consumerRoot)
    except CatchableError:
      discard
  try:
    createDir(consumerRoot)
    for f in @[bundle.document, bundle.proofSource, bundle.artifact,
        bundle.policy] & bundle.sources:
      let dest = consumerRoot / f.path
      createDir(parentDir(dest))
      writeFile(dest, f.source)
  except CatchableError as e:
    cleanupMaterialized()
    return reject("could not materialize bundle: " & e.msg)
  let verified = verifyRefinementArtifact(consumerRoot, bundle.artifact.path,
    bundle.policy.path, expectedPolicyHash)
  if not verified.ok:
    cleanupMaterialized()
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
