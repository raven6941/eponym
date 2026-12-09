## Focused strict-verifier coverage for supported artifact profiles.

import std/[json, os, strutils]
import ../tools/verify_refinement_artifact
import ../src/eponym/sha256

proc check(cond: bool, message: string) =
  if not cond:
    echo "FAIL: ", message
    quit(1)
  echo "ok: ", message

const RepoRoot = parentDir(parentDir(currentSourcePath()))
const ArtifactRel = "examples/refinement-reversal.json"
const PolicyRel = "examples/trust-policies/reversal-v1.json"
const ArtifactV12Rel = "examples/refinement-reversal-v1.2.json"
const PolicyV12Rel = "examples/trust-policies/reversal-v1.2-generalize.json"
const ArtifactFoldRel = "examples/refinement-fold-fusion.json"
const PolicyFoldRel = "examples/trust-policies/fold-fusion-v1.json"

let scratch = getTempDir() / ("eponym-refinement-verifier-test-" & $getCurrentProcessId())
if dirExists(scratch): removeDir(scratch)
createDir(scratch)
createDir(scratch / "lib")
createDir(scratch / "examples" / "trust-policies")
createDir(scratch / "tools")
createDir(scratch / "src" / "eponym")
for name in ["bool.ep", "calc.ep", "eq.ep", "list.ep", "nat.ep", "reverse.ep", "schemes.ep"]:
  copyFile(RepoRoot / "lib" / name, scratch / "lib" / name)
for name in ["verify_refinement_artifact.nim", "emit_refinement_ep.nim"]:
  copyFile(RepoRoot / "tools" / name, scratch / "tools" / name)
for name in ["elab.nim", "eponym_init.nim"]:
  copyFile(RepoRoot / "src" / "eponym" / name, scratch / "src" / "eponym" / name)
copyFile(RepoRoot / ArtifactRel, scratch / ArtifactRel)
copyFile(RepoRoot / PolicyRel, scratch / PolicyRel)
copyFile(RepoRoot / ArtifactV12Rel, scratch / ArtifactV12Rel)
copyFile(RepoRoot / PolicyV12Rel, scratch / PolicyV12Rel)
copyFile(RepoRoot / ArtifactFoldRel, scratch / ArtifactFoldRel)
copyFile(RepoRoot / PolicyFoldRel, scratch / PolicyFoldRel)
copyFile(RepoRoot / "examples/refinement-fold-fusion.ep",
  scratch / "examples/refinement-fold-fusion.ep")

proc loadPolicy(): JsonNode = parseJson(readFile(scratch / PolicyRel))
proc writePolicy(path: string, policy: JsonNode): string =
  let bytes = $policy
  writeFile(scratch / path, bytes)
  sha256Hex(bytes)
proc verify(policyPath, expectedHash: string,
    artifactPath = ArtifactRel): VerifyResult =
  verifyRefinementArtifact(scratch, artifactPath, policyPath, expectedHash)

proc replaceOnce(source, needle, replacement: string): string =
  let index = source.find(needle)
  doAssert index >= 0, "test fixture text not found: " & needle
  result = source[0 ..< index] & replacement &
    source[index + needle.len .. ^1]

let originalPolicy = loadPolicy()
let positive = verify(PolicyRel, sha256Hex(readFile(scratch / PolicyRel)))
check(positive.ok, "pinned reversal proof and revAccNil projection verify: " & positive.message)
check(positive.report["claim"]["from"].getStr() == "reverse A xs" and
      positive.report["claim"]["to"].getStr() == "revAcc A xs (nil A)",
  "verification reports the composed artifact endpoints")
check(positive.report["spec"]["file"].getStr() == "lib/reverse.ep" and
      positive.report["spec"]["proc"].getStr() == "reverse" and
      positive.report["spec"]["sha256"].getStr() ==
        originalPolicy["spec"]["sha256"].getStr(),
  "verification reports the policy-pinned specification identity")
check(positive.report["assumptions"].len == 5 and
      positive.report["assumptions"][0].getStr() == "Eq" and
      positive.report["assumptions"][1].getStr() == "List" and
      positive.report["assumptions"][2].getStr() == "cons" and
      positive.report["assumptions"][3].getStr() == "nil" and
      positive.report["assumptions"][4].getStr() == "refl",
  "policy records every reachable postulate, including type formers")
check(positive.report["sourceHashes"].len == 5,
  "result includes the complete five-file Eponym import closure")
check(positive.report["checker"]["commit"].getStr().len == 40 and
      positive.report["checker"]["kernelSha256"].getStr().len == 64 and
      positive.report["checker"]["codegenSha256"].getStr().len == 64,
  "result identifies the checker commit, kernel, and codegen source hashes")
check(positive.report["runtimeSemantics"].getStr().contains("not-verified"),
  "kernel theorem result keeps host runtime semantics outside the claim")

var unusedAssumptionPolicy = parseJson($originalPolicy)
unusedAssumptionPolicy["allowedAssumptions"].add(%"unusedPostulate")
let unusedAssumptionRel = "examples/trust-policies/unused-assumption.json"
let unusedAssumptionDigest = writePolicy(unusedAssumptionRel, unusedAssumptionPolicy)
let unusedAssumption = verify(unusedAssumptionRel, unusedAssumptionDigest)
check(not unusedAssumption.ok and unusedAssumption.message.contains(
    "unused allowed assumptions: unusedPostulate"),
  "rejects an allowed postulate that the checked proof does not reach")

var duplicateAssumptionPolicy = parseJson($originalPolicy)
duplicateAssumptionPolicy["allowedAssumptions"].add(%"Eq")
let duplicateAssumptionRel = "examples/trust-policies/duplicate-assumption.json"
let duplicateAssumptionDigest = writePolicy(duplicateAssumptionRel, duplicateAssumptionPolicy)
let duplicateAssumption = verify(duplicateAssumptionRel, duplicateAssumptionDigest)
check(not duplicateAssumption.ok and duplicateAssumption.message.contains(
    "duplicate allowed assumptions: Eq"),
  "rejects duplicate allowed postulates")

check(positive.report["checker"]["sourceHashes"].len == 17 and
      positive.report["checker"]["sourceHashes"]["src/eponym/unify.nim"].getStr() ==
        originalPolicy["checker"]["sourceHashes"]["src/eponym/unify.nim"].getStr(),
  "result pins the complete checker source closure, not only five named files")

var tamperedCheckerSourcePolicy = parseJson($originalPolicy)
tamperedCheckerSourcePolicy["checker"]["sourceHashes"]["src/eponym/unify.nim"] =
  %repeat('0', 64)
let tamperedCheckerSourceRel = "examples/trust-policies/tampered-checker-source.json"
let tamperedCheckerSourceDigest = writePolicy(tamperedCheckerSourceRel,
  tamperedCheckerSourcePolicy)
let tamperedCheckerSource = verify(tamperedCheckerSourceRel,
  tamperedCheckerSourceDigest)
check(not tamperedCheckerSource.ok and tamperedCheckerSource.message.contains(
    "checker source hash mismatch for src/eponym/unify.nim"),
  "rejects a policy whose unifier pin does not match the checker that ran")

var missingCheckerSourcePolicy = parseJson($originalPolicy)
missingCheckerSourcePolicy["checker"]["sourceHashes"].delete(
  "src/eponym/parse_surf.nim")
let missingCheckerSourceRel = "examples/trust-policies/missing-checker-source.json"
let missingCheckerSourceDigest = writePolicy(missingCheckerSourceRel,
  missingCheckerSourcePolicy)
let missingCheckerSource = verify(missingCheckerSourceRel,
  missingCheckerSourceDigest)
check(not missingCheckerSource.ok and missingCheckerSource.message.contains(
    "checker sourceHashes missing pin for src/eponym/parse_surf.nim"),
  "rejects a policy that leaves a checker module unpinned")

var extraCheckerSourcePolicy = parseJson($originalPolicy)
extraCheckerSourcePolicy["checker"]["sourceHashes"]["src/eponym/lsp.nim"] =
  %repeat('0', 64)
let extraCheckerSourceRel = "examples/trust-policies/extra-checker-source.json"
let extraCheckerSourceDigest = writePolicy(extraCheckerSourceRel,
  extraCheckerSourcePolicy)
let extraCheckerSource = verify(extraCheckerSourceRel,
  extraCheckerSourceDigest)
check(not extraCheckerSource.ok and extraCheckerSource.message.contains(
    "pins a source outside the checker closure: src/eponym/lsp.nim"),
  "rejects checker source pins this verifier does not enforce")

let rawDuplicatePolicy = replaceOnce($originalPolicy,
  "\"profile\":\"reversal-v1\"",
  "\"profile\":\"benign-first-value\",\"profile\":\"reversal-v1\"")
let rawDuplicatePolicyRel = "examples/trust-policies/raw-duplicate-key.json"
writeFile(scratch / rawDuplicatePolicyRel, rawDuplicatePolicy)
let rawDuplicatePolicyResult = verify(rawDuplicatePolicyRel,
  sha256Hex(rawDuplicatePolicy))
check(not rawDuplicatePolicyResult.ok and rawDuplicatePolicyResult.message.contains(
    "duplicate key in strict trust policy: profile"),
  "rejects a caller-pinned policy with a duplicate top-level key before last-value parsing")

let serializedArtifact = $parseJson(readFile(scratch / ArtifactRel))
let rawDuplicateArtifact = replaceOnce(serializedArtifact,
  "\"status\":\"checked\"",
  "\"status\":\"open\",\"status\":\"checked\"")
let rawDuplicateArtifactRel = "examples/refinement-reversal-raw-duplicate-key.json"
writeFile(scratch / rawDuplicateArtifactRel, rawDuplicateArtifact)
var rawDuplicateArtifactPolicy = parseJson($originalPolicy)
rawDuplicateArtifactPolicy["artifact"]["path"] = %rawDuplicateArtifactRel
rawDuplicateArtifactPolicy["artifact"]["sha256"] = %sha256Hex(rawDuplicateArtifact)
let rawDuplicateArtifactPolicyRel = "examples/trust-policies/raw-duplicate-artifact-key.json"
let rawDuplicateArtifactPolicyBytes = $rawDuplicateArtifactPolicy
writeFile(scratch / rawDuplicateArtifactPolicyRel, rawDuplicateArtifactPolicyBytes)
let rawDuplicateArtifactResult = verify(rawDuplicateArtifactPolicyRel,
  sha256Hex(rawDuplicateArtifactPolicyBytes), rawDuplicateArtifactRel)
check(not rawDuplicateArtifactResult.ok and rawDuplicateArtifactResult.message.contains(
    "duplicate key in strict refinement artifact: status"),
  "rejects a duplicate nested artifact key even with refreshed artifact and policy pins")

var artifactWithStringNote = parseJson(readFile(scratch / ArtifactRel))
artifactWithStringNote["projection"]["note"] = %"{ braces } \"quoted\" and \\ slash"
let stringNoteArtifactRel = "examples/refinement-reversal-string-note.json"
let stringNoteArtifactBytes = $artifactWithStringNote
writeFile(scratch / stringNoteArtifactRel, stringNoteArtifactBytes)
var stringNotePolicy = parseJson($originalPolicy)
stringNotePolicy["artifact"]["path"] = %stringNoteArtifactRel
stringNotePolicy["artifact"]["sha256"] = %sha256Hex(stringNoteArtifactBytes)
let stringNotePolicyRel = "examples/trust-policies/string-note.json"
let stringNotePolicyBytes = $stringNotePolicy
writeFile(scratch / stringNotePolicyRel, stringNotePolicyBytes)
let stringNoteResult = verify(stringNotePolicyRel, sha256Hex(stringNotePolicyBytes),
  stringNoteArtifactRel)
check(stringNoteResult.ok,
  "accepts braces, quotes, escaped quotes, and backslashes inside a JSON string value")

let v12Policy = parseJson(readFile(scratch / PolicyV12Rel))
let v12Positive = verify(PolicyV12Rel, sha256Hex(readFile(scratch / PolicyV12Rel)),
  ArtifactV12Rel)
check(v12Positive.ok and
      v12Positive.report["profile"].getStr() == "reversal-v1.2-generalize" and
      v12Positive.report["checker"]["profile"].getStr() == "reversal-v1.2-generalize" and
      v12Positive.report["claim"]["to"].getStr() == "revAcc A xs (nil A)",
  "strict v1.2 profile kernel-checks the instance-specialized generalization")
check(v12Positive.report["assumptions"].len == 5 and
      v12Positive.report["spec"]["sha256"].getStr() == v12Policy["spec"]["sha256"].getStr(),
  "v1.2 result preserves source identity and the pinned assumptions")

let foldPolicy = parseJson(readFile(scratch / PolicyFoldRel))
let foldPositive = verify(PolicyFoldRel,
  sha256Hex(readFile(scratch / PolicyFoldRel)), ArtifactFoldRel)
check(foldPositive.ok and foldPositive.report["profile"].getStr() == "fold-fusion-v1" and
      foldPositive.report["claim"]["from"].getStr() == "mapThenLength xs" and
      foldPositive.report["claim"]["to"].getStr() == "lengthAfterMap xs",
  "strict fold-fusion profile verifies the independent projection: " & foldPositive.message)
check(foldPositive.report["assumptions"].len == 8 and
      foldPositive.report["spec"]["sha256"].getStr() == foldPolicy["spec"]["sha256"].getStr() and
      foldPositive.report["sourceHashes"].len == 6,
  "fold-fusion result pins its source closure and reports every reachable assumption")

var badFoldCheckerPolicy = parseJson($foldPolicy)
badFoldCheckerPolicy["checker"]["verifierSha256"] = %repeat('0', 64)
let badFoldCheckerRel = "examples/trust-policies/fold-fusion-bad-checker.json"
let badFoldCheckerHash = writePolicy(badFoldCheckerRel, badFoldCheckerPolicy)
let badFoldChecker = verify(badFoldCheckerRel, badFoldCheckerHash, ArtifactFoldRel)
check(not badFoldChecker.ok and badFoldChecker.message.contains(
    "checker identity mismatch for verifierSha256"),
  "fold-fusion policy rejects a changed verifier identity")

var badFoldArtifact = parseJson(readFile(scratch / ArtifactFoldRel))
badFoldArtifact["nodes"][1]["to"] = %"mapThenLength xs"
let badFoldArtifactRel = "examples/refinement-fold-fusion-bad-endpoint.json"
writeFile(scratch / badFoldArtifactRel, $badFoldArtifact)
var badFoldPolicy = parseJson($foldPolicy)
badFoldPolicy["artifact"]["path"] = %badFoldArtifactRel
badFoldPolicy["artifact"]["sha256"] = %sha256Hex($badFoldArtifact)
let badFoldPolicyRel = "examples/trust-policies/fold-fusion-bad-endpoint.json"
let badFoldPolicyHash = writePolicy(badFoldPolicyRel, badFoldPolicy)
let badFold = verify(badFoldPolicyRel, badFoldPolicyHash, badFoldArtifactRel)
check(not badFold.ok and badFold.message.contains("fold-fusion step endpoints"),
  "fold-fusion profile rejects changed endpoints even when artifact and policy pins are refreshed")

var badV12InstanceArtifact = parseJson(readFile(scratch / ArtifactV12Rel))
badV12InstanceArtifact["nodes"][1]["instance"]["acc"] = %"reverse A xs"
let badV12InstanceRel = "examples/refinement-reversal-v1.2-bad-instance.json"
writeFile(scratch / badV12InstanceRel, $badV12InstanceArtifact)
var badV12InstancePolicy = parseJson($v12Policy)
badV12InstancePolicy["artifact"]["path"] = %badV12InstanceRel
badV12InstancePolicy["artifact"]["sha256"] = %sha256Hex($badV12InstanceArtifact)
let badV12InstancePolicyRel = "examples/trust-policies/v1.2-bad-instance.json"
let badV12InstancePolicyHash = writePolicy(badV12InstancePolicyRel, badV12InstancePolicy)
let badV12Instance = verify(badV12InstancePolicyRel, badV12InstancePolicyHash,
  badV12InstanceRel)
check(not badV12Instance.ok and badV12Instance.message.contains(
    "generalize instance must specialize acc to nil A"),
  "v1.2 rejects a changed instance even when its artifact and policy pins are refreshed")

var missingV12InstanceArtifact = parseJson(readFile(scratch / ArtifactV12Rel))
missingV12InstanceArtifact["nodes"][1].delete("instance")
let missingV12InstanceRel = "examples/refinement-reversal-v1.2-missing-instance.json"
writeFile(scratch / missingV12InstanceRel, $missingV12InstanceArtifact)
var missingV12InstancePolicy = parseJson($v12Policy)
missingV12InstancePolicy["artifact"]["path"] = %missingV12InstanceRel
missingV12InstancePolicy["artifact"]["sha256"] = %sha256Hex($missingV12InstanceArtifact)
let missingV12InstancePolicyRel = "examples/trust-policies/v1.2-missing-instance.json"
let missingV12InstanceHash = writePolicy(missingV12InstancePolicyRel, missingV12InstancePolicy)
let missingV12Instance = verify(missingV12InstancePolicyRel, missingV12InstanceHash,
  missingV12InstanceRel)
check(not missingV12Instance.ok and missingV12Instance.message.contains(
    "generalize instance must specialize acc to nil A"),
  "v1.2 rejects missing required instance data")

let badPolicyDigest = verify(PolicyRel, repeat('0', 64))
check(not badPolicyDigest.ok and badPolicyDigest.message.contains("policy SHA-256"),
  "rejects a caller-supplied trust-policy digest mismatch")

var openArtifact = parseJson(readFile(scratch / ArtifactRel))
openArtifact["nodes"][1]["status"] = %"open"
let openArtifactRel = "examples/refinement-reversal-open-step.json"
writeFile(scratch / openArtifactRel, $openArtifact)
var openPolicy = parseJson($originalPolicy)
openPolicy["artifact"]["path"] = %openArtifactRel
openPolicy["artifact"]["sha256"] = %sha256Hex($openArtifact)
let openPolicyRel = "examples/trust-policies/open-step.json"
let openPolicyDigest = writePolicy(openPolicyRel, openPolicy)
let openStep = verify(openPolicyRel, openPolicyDigest, openArtifactRel)
check(not openStep.ok and openStep.message.contains("rejects speculative or open nodes"),
  "rejects an open refinement step even when artifact and caller policy pins are refreshed")

var adapterArtifact = parseJson(readFile(scratch / ArtifactRel))
adapterArtifact["hostAdapters"] = %*[{"name": "unverified-evaluator"}]
let adapterArtifactRel = "examples/refinement-reversal-with-adapter.json"
writeFile(scratch / adapterArtifactRel, $adapterArtifact)
var adapterPolicy = parseJson($originalPolicy)
adapterPolicy["artifact"]["path"] = %adapterArtifactRel
adapterPolicy["artifact"]["sha256"] = %sha256Hex($adapterArtifact)
let adapterPolicyRel = "examples/trust-policies/adapter-artifact.json"
let adapterPolicyDigest = writePolicy(adapterPolicyRel, adapterPolicy)
let adapterArtifactResult = verify(adapterPolicyRel, adapterPolicyDigest, adapterArtifactRel)
check(not adapterArtifactResult.ok and
      adapterArtifactResult.message.contains("do not accept adapter declarations"),
  "rejects an artifact adapter declaration even when its hashes are refreshed")

var policyWithAdapter = parseJson($originalPolicy)
policyWithAdapter["allowedAdapters"] = %*["unverified-evaluator"]
let policyWithAdapterRel = "examples/trust-policies/adapter-policy.json"
let policyWithAdapterDigest = writePolicy(policyWithAdapterRel, policyWithAdapter)
let policyWithAdapterResult = verify(policyWithAdapterRel, policyWithAdapterDigest)
check(not policyWithAdapterResult.ok and
      policyWithAdapterResult.message.contains("do not accept adapter declarations"),
  "rejects policy adapter allowances that this verifier cannot enforce")

var policyWithUnsupportedClaim = parseJson($originalPolicy)
policyWithUnsupportedClaim["specificationFidelity"] = %"verified"
let unsupportedClaimRel = "examples/trust-policies/unsupported-claim.json"
let unsupportedClaimDigest = writePolicy(unsupportedClaimRel,
  policyWithUnsupportedClaim)
let unsupportedClaimResult = verify(unsupportedClaimRel, unsupportedClaimDigest)
check(not unsupportedClaimResult.ok and unsupportedClaimResult.message.contains(
    "unknown field in strict trust policy: policy.specificationFidelity"),
  "rejects unsupported top-level trust claims even with a caller-pinned digest")

var policyWithUnsupportedCheckerField = parseJson($originalPolicy)
policyWithUnsupportedCheckerField["checker"]["binaryAttestation"] = %"verified"
let unsupportedCheckerRel = "examples/trust-policies/unsupported-checker-field.json"
let unsupportedCheckerDigest = writePolicy(unsupportedCheckerRel,
  policyWithUnsupportedCheckerField)
let unsupportedCheckerResult = verify(unsupportedCheckerRel,
  unsupportedCheckerDigest)
check(not unsupportedCheckerResult.ok and unsupportedCheckerResult.message.contains(
    "unknown field in strict trust policy: policy.checker.binaryAttestation"),
  "rejects unsupported nested checker claims even with a caller-pinned digest")

var artifactWithUnsupportedClaim = parseJson(readFile(scratch / ArtifactRel))
artifactWithUnsupportedClaim["runtimeSemantics"] = %"verified"
let unsupportedArtifactRel = "examples/refinement-reversal-unsupported-claim.json"
let unsupportedArtifactBytes = $artifactWithUnsupportedClaim
writeFile(scratch / unsupportedArtifactRel, unsupportedArtifactBytes)
var unsupportedArtifactPolicy = parseJson($originalPolicy)
unsupportedArtifactPolicy["artifact"]["path"] = %unsupportedArtifactRel
unsupportedArtifactPolicy["artifact"]["sha256"] = %sha256Hex(unsupportedArtifactBytes)
let unsupportedArtifactPolicyRel = "examples/trust-policies/unsupported-artifact-claim.json"
let unsupportedArtifactDigest = writePolicy(unsupportedArtifactPolicyRel,
  unsupportedArtifactPolicy)
let unsupportedArtifactResult = verify(unsupportedArtifactPolicyRel,
  unsupportedArtifactDigest, unsupportedArtifactRel)
check(not unsupportedArtifactResult.ok and unsupportedArtifactResult.message.contains(
    "unknown field in strict refinement artifact: artifact.runtimeSemantics"),
  "rejects unsupported top-level artifact claims even with refreshed artifact and policy pins")

var artifactWithUnsupportedProofClaim = parseJson(readFile(scratch / ArtifactRel))
artifactWithUnsupportedProofClaim["nodes"][1]["justification"]["hostAssumption"] = %"trusted"
let unsupportedProofArtifactRel = "examples/refinement-reversal-unsupported-proof-claim.json"
let unsupportedProofArtifactBytes = $artifactWithUnsupportedProofClaim
writeFile(scratch / unsupportedProofArtifactRel, unsupportedProofArtifactBytes)
var unsupportedProofPolicy = parseJson($originalPolicy)
unsupportedProofPolicy["artifact"]["path"] = %unsupportedProofArtifactRel
unsupportedProofPolicy["artifact"]["sha256"] = %sha256Hex(unsupportedProofArtifactBytes)
let unsupportedProofPolicyRel = "examples/trust-policies/unsupported-proof-claim.json"
let unsupportedProofDigest = writePolicy(unsupportedProofPolicyRel,
  unsupportedProofPolicy)
let unsupportedProofResult = verify(unsupportedProofPolicyRel,
  unsupportedProofDigest, unsupportedProofArtifactRel)
check(not unsupportedProofResult.ok and unsupportedProofResult.message.contains(
    "unknown field in strict refinement artifact: artifact.nodes[1].justification.hostAssumption"),
  "rejects unsupported nested proof claims with refreshed caller pins")

var artifactWithWrongProfileField = parseJson(readFile(scratch / ArtifactRel))
artifactWithWrongProfileField["nodes"][1]["stepKind"] = %"generalize"
let wrongProfileArtifactRel = "examples/refinement-reversal-wrong-profile-field.json"
let wrongProfileArtifactBytes = $artifactWithWrongProfileField
writeFile(scratch / wrongProfileArtifactRel, wrongProfileArtifactBytes)
var wrongProfilePolicy = parseJson($originalPolicy)
wrongProfilePolicy["artifact"]["path"] = %wrongProfileArtifactRel
wrongProfilePolicy["artifact"]["sha256"] = %sha256Hex(wrongProfileArtifactBytes)
let wrongProfilePolicyRel = "examples/trust-policies/wrong-profile-artifact-field.json"
let wrongProfileDigest = writePolicy(wrongProfilePolicyRel, wrongProfilePolicy)
let wrongProfileResult = verify(wrongProfilePolicyRel, wrongProfileDigest,
  wrongProfileArtifactRel)
check(not wrongProfileResult.ok and wrongProfileResult.message.contains(
    "unknown field in strict refinement artifact: artifact.nodes[1].stepKind"),
  "rejects fields from unsupported artifact profile variants")

var badSpecIdentityPolicy = parseJson($originalPolicy)
badSpecIdentityPolicy["spec"]["sha256"] = %repeat('0', 64)
let badSpecIdentityDigest = writePolicy("examples/trust-policies/bad-spec-identity.json", badSpecIdentityPolicy)
let badSpecIdentity = verify("examples/trust-policies/bad-spec-identity.json", badSpecIdentityDigest)
check(not badSpecIdentity.ok and badSpecIdentity.message.contains(
    "spec SHA-256 must match its sourceHashes pin"),
  "rejects a spec identity that differs from the checked source pin")

var badSourcePolicy = parseJson($originalPolicy)
badSourcePolicy["sourceHashes"]["lib/list.ep"] = %repeat('0', 64)
let badSourceDigest = writePolicy("examples/trust-policies/bad-source.json", badSourcePolicy)
let badSource = verify("examples/trust-policies/bad-source.json", badSourceDigest)
check(not badSource.ok and badSource.message.contains("source SHA-256 mismatch"),
  "rejects a changed pinned import source")

var missingPinPolicy = parseJson($originalPolicy)
var sourcePins = newJObject()
for path, digest in missingPinPolicy["sourceHashes"]:
  if path != "lib/eq.ep": sourcePins[path] = digest
missingPinPolicy["sourceHashes"] = sourcePins
let missingPinDigest = writePolicy("examples/trust-policies/missing-pin.json", missingPinPolicy)
let missingPin = verify("examples/trust-policies/missing-pin.json", missingPinDigest)
check(not missingPin.ok and missingPin.message.contains("un-pinned imported Eponym source: lib/eq.ep"),
  "rejects a source omitted from the import-closure pin set")

var badEndpointArtifact = parseJson(readFile(scratch / ArtifactRel))
badEndpointArtifact["projection"]["term"] = %"reverse"
let badEndpointRel = "examples/refinement-reversal-bad-endpoint.json"
writeFile(scratch / badEndpointRel, $badEndpointArtifact)
var badEndpointPolicy = parseJson($originalPolicy)
badEndpointPolicy["artifact"]["path"] = %badEndpointRel
badEndpointPolicy["artifact"]["sha256"] = %sha256Hex($badEndpointArtifact)
let badEndpointDigest = writePolicy("examples/trust-policies/bad-endpoint.json", badEndpointPolicy)
let badEndpoint = verify("examples/trust-policies/bad-endpoint.json", badEndpointDigest,
  badEndpointRel)
check(not badEndpoint.ok and badEndpoint.message.contains("projection term does not match policy"),
  "rejects a projection endpoint that disagrees with the pinned claim")

var wrongOrientationPolicy = parseJson($originalPolicy)
wrongOrientationPolicy["claim"]["projectionWitness"]["direction"] = %"fwd"
let wrongOrientationDigest = writePolicy("examples/trust-policies/wrong-orientation.json",
  wrongOrientationPolicy)
let wrongOrientation = verify("examples/trust-policies/wrong-orientation.json",
  wrongOrientationDigest)
check(not wrongOrientation.ok and
      wrongOrientation.message.contains("does not match expected type"),
  "kernel rejects the wrong orientation for the declared revAccNil proof")

let reversePath = scratch / "lib" / "reverse.ep"
let reverseSource = readFile(reversePath)
let start = reverseSource.find("proc revAccCorrect ")
let finish = reverseSource.find("proc revAccNil ", start)
check(start >= 0 and finish > start, "locates the reversal induction proof for the adversarial fixture")
let adversarial =
  "postulate(unapprovedRevAccCorrect, " &
  "Pi(A: Univ, Pi(xs: List A, Pi(acc: List A, " &
  "Eq (List A) (revAcc A xs acc) (append A (reverse A xs) acc)))))\n\n" &
  "proc revAccCorrect (A : Univ) (xs : List A) " &
  ": Pi(acc: List A, Eq (List A) (revAcc A xs acc) " &
  "(append A (reverse A xs) acc)) =\n" &
  "  unapprovedRevAccCorrect A xs\n\n"
writeFile(reversePath, reverseSource[0 ..< start] & adversarial & reverseSource[finish .. ^1])
var unapprovedPolicy = parseJson($originalPolicy)
unapprovedPolicy["sourceHashes"]["lib/reverse.ep"] = %sha256Hex(readFile(reversePath))
unapprovedPolicy["spec"]["sha256"] = %sha256Hex(readFile(reversePath))
let unapprovedDigest = writePolicy("examples/trust-policies/unapproved-postulate.json", unapprovedPolicy)
let unapproved = verify("examples/trust-policies/unapproved-postulate.json", unapprovedDigest)
check(not unapproved.ok and unapproved.message.contains("unapproved reachable postulates: unapprovedRevAccCorrect"),
  "rejects a newly pinned but unauthorized proof postulate")

removeDir(scratch)
echo "test_refinement_verifier: strict profile checks passed"
