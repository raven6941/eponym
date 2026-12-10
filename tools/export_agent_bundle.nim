## Producer-side export of an agent-produced checked result (#811).
##
## Usage:
##   nim c -r --path:src --path:src/eponym --path:tools \
##     tools/export_agent_bundle.nim <producer-root> <bundle-out.json> \
##     --document=<relative .nim path> \
##     --proof-source=<relative .ep path> \
##     --artifact=<relative .json path> \
##     --policy=<relative .json path> \
##     --receipt=<relative .json path> \
##     [--source=<relative .ep path> ...]
##
## Every named path is relative to the producer root and becomes the
## bundle's materialization path unchanged, so the consumer root mirrors
## the producer layout the artifact and policy pins already name. The
## exporter reads the exact bytes, validates them through the same
## `agent_bundle` module the consumer acceptance tool uses (relative
## non-traversing paths, no duplicate paths, a checked-state receipt
## naming this exact document, artifact/policy pins matching the bundled
## paths), and refuses to overwrite an existing bundle file.
##
## Export establishes no trust. The summary prints the policy SHA-256 so
## the caller can compare it against the policy they authorized; a
## consumer must pin that digest from a trusted source outside the
## bundle, never from the bundle or this summary alone.
##
## Exit codes: 0 exported, 1 rejected, 2 usage error. The summary is one
## JSON object on stdout in both the exported and rejected cases.

import std/[json, os, sets, strutils]
import agent_bundle
import sha256

const ExportSchema = "eponym.agent-bundle-export/v1"

proc reject(reason: string): int =
  echo $(%*{
    "schema": ExportSchema,
    "status": "rejected",
    "reason": reason
  })
  1

proc readBundleFile(root, path, where, suffix: string): BundleFile =
  result.path = checkedPath(path, where, suffix)
  let full = root / result.path
  if not fileExists(full):
    raise newException(ValueError, where & " file does not exist: " & path)
  result.source = readFile(full)
  if result.source.len == 0:
    raise newException(ValueError, where & " source must not be empty")

proc main(): int =
  if paramCount() < 2:
    stderr.writeLine("usage: export_agent_bundle <producer-root> " &
      "<bundle-out.json> --document=<path> --proof-source=<path> " &
      "--artifact=<path> --policy=<path> --receipt=<path> " &
      "[--source=<path> ...]")
    return 2
  let producerRoot = paramStr(1)
  let bundleOut = paramStr(2)
  var document, proofSource, artifact, policy, receipt = ""
  var sources: seq[string] = @[]
  for i in 3 .. paramCount():
    let arg = paramStr(i)
    let eq = arg.find('=')
    if not arg.startsWith("--") or eq < 0:
      stderr.writeLine("unrecognized argument: " & arg)
      return 2
    let value = arg[eq + 1 .. ^1]
    case arg[2 ..< eq]
    of "document": document = value
    of "proof-source": proofSource = value
    of "artifact": artifact = value
    of "policy": policy = value
    of "receipt": receipt = value
    of "source": sources.add(value)
    else:
      stderr.writeLine("unrecognized argument: " & arg)
      return 2
  for (name, value) in [("document", document), ("proof-source", proofSource),
      ("artifact", artifact), ("policy", policy), ("receipt", receipt)]:
    if value.len == 0:
      stderr.writeLine("missing --" & name & "=<path>")
      return 2
  if not dirExists(producerRoot):
    return reject("producer root is not a directory: " & producerRoot)
  if fileExists(bundleOut) or dirExists(bundleOut):
    return reject("bundle output already exists: " & bundleOut)
  var bundle: Bundle
  try:
    bundle.document = readBundleFile(producerRoot, document, "document", ".nim")
    bundle.proofSource = readBundleFile(producerRoot, proofSource,
      "proofSource", ".ep")
    bundle.artifact = readBundleFile(producerRoot, artifact, "artifact", ".json")
    bundle.policy = readBundleFile(producerRoot, policy, "policy", ".json")
    for i, source in sources:
      bundle.sources.add(readBundleFile(producerRoot, source,
        "sources[" & $i & "]", ".ep"))
    var paths = initHashSet[string]()
    for f in @[bundle.document, bundle.proofSource, bundle.artifact,
        bundle.policy] & bundle.sources:
      if f.path in paths:
        raise newException(ValueError, "duplicate bundle path: " & f.path)
      paths.incl(f.path)
    let receiptPath = checkedPath(receipt, "producerReceipt", ".json")
    if not fileExists(producerRoot / receiptPath):
      raise newException(ValueError,
        "producerReceipt file does not exist: " & receipt)
    let receiptBytes = readFile(producerRoot / receiptPath)
    rejectDuplicateKeys(receiptBytes)
    bundle.receipt = parseJson(receiptBytes)
    checkReceipt(bundle.receipt, bundle.document.source)
    checkBundlePins(bundle)
    # Round-trip through the consumer's parser: what the exporter writes
    # must be exactly what the acceptance tool accepts as well-formed.
    discard parseBundle($bundleToJson(bundle))
  except CatchableError as e:
    return reject(e.msg)
  try:
    let parent = parentDir(bundleOut)
    if parent.len > 0:
      createDir(parent)
    writeFile(bundleOut, $bundleToJson(bundle))
  except CatchableError as e:
    return reject("could not write bundle: " & e.msg)
  echo $(%*{
    "schema": ExportSchema,
    "status": "exported",
    "bundle": bundleOut,
    "document": bundle.document.path,
    "proofSource": bundle.proofSource.path,
    "sourceCount": bundle.sources.len,
    "policySha256": sha256Hex(bundle.policy.source),
    "policyPinNote": "pin this digest only if it matches the policy " &
      "the caller authorized outside the bundle"
  })
  0

when isMainModule:
  quit(main())
