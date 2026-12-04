---
name: verifier-assurance
description: Use when changing or evaluating Eponym's verification tools, especially the independent kernel audit, elaborator, usage checker, or codegen validators. Keeps verification claims scoped and checks that the verification machinery itself fails on representative defects.
---

# Assurance for Eponym's verification tooling

Eponym is both a dependently typed language and a project for building
verification tooling. Changes to a verifier can weaken the evidence that
other checks rely on, so validate the checker and the harness separately.
This workflow provides regression evidence; it is not a machine-checked
proof of the implementation's soundness.

## Pick the affected claim

Start with the changed code and name the property it is meant to enforce.
For the independent kernel audit, the central property is:

> A term in the documented kernel fragment is accepted only when it checks
> against its claimed type; unsupported terms produce an explicit fragment
> error rather than being counted as audited.

Use `docs/kernel-fragment-spec.md` as the accepted-language contract. Its
audit has three distinct outcomes: accepted definitions must pass, terms
outside the fragment may be reported as `SKIP`, and an elaborator/kernel
disagreement must fail the harness. Do not turn a skip into a pass or hide a
disagreement by broadening the fragment without independently checking the
new rules.

For changes outside the kernel audit, state the affected guarantee and use
its closest independent evidence: `tests/adequacy_props.nim` for
elaboration adequacy, `tests/trust_adversarial.nim` for host-boundary checks,
or the focused property/differential suites named beside the checker in
`tools/ci-local.sh`. Do not run unrelated proof experiments merely to make
the change appear more formal.

## Run the kernel audit checks

From the repository root, run:

```sh
nim c -r --path:src/eponym --nimcache:/tmp/eponym-kernel-check-cache --hints:off src/eponym/kernel_check.nim
nim c -r --path:src/eponym --nimcache:/tmp/eponym-kernel-audit-cache --hints:off tests/kernel_audit.nim
```

The first command exercises the kernel's hand-built positive and negative
core-term checks, including ill-typed terms and invalid eliminator rules. The
second audits the `.ep` corpus under `lib/`, `examples/`, and `examples/ep/`;
it reports `PASS`, `SKIP`, and `DISAGREE` separately. A clean run requires
zero disagreements. Review any skip count and reason against
`docs/kernel-fragment-spec.md`; zero skips is not a requirement when a term
is explicitly outside the documented fragment.

The authoritative full build/test matrix is `sh tools/ci-local.sh`, mirrored
by `.github/workflows/ci.yml`. Run it for changes that cross checker
boundaries or alter shared core terms. For a narrow kernel change, the two
commands above are the focused first check, not a replacement for required CI.

## Test that the check can fail

For a new or changed acceptance guard, add a nearby malformed core term or
invalid rule that violates that exact guard, and assert that the kernel
rejects it. Also retain a neighboring valid example so an over-restrictive
checker fails visibly.

When the checker's top-level accept/reject path changes, temporarily mutate
that path on a scratch diff so it accepts an existing invalid self-test term
(for example, bypassing the `kCheck` rejection in `kernelCheck`). Run the
focused command and confirm it fails. Revert the scratch mutation before
continuing. Never leave the deliberately broken checker in the worktree.

Treat the failure as evidence that the harness detects that mutation only;
it does not establish soundness for all terms. For a new local check, mutate
that specific check instead of relying only on a no-op-kernel mutation.

## Keep the verification story current

- Map each check to the implementation file/function and state exactly what
  inputs or corpus it covers. Distinguish exhaustive proof, bounded/property
  testing, differential checking, and hand-picked regressions.
- When extending the accepted core language, update
  `docs/kernel-fragment-spec.md`, its tests, and the relevant limitations or
  trust-model text in the same change.
- When changing verification evidence or its scope, update this skill in the
  same change. Update the coverage commit below only after rerunning the
  relevant checks and confirming that this workflow matches the implementation.
- Report counterexamples in the project's terms. Do not weaken a property or
  adjust the model just to make a failing check pass; first decide whether the
  finding is a code bug, a specification mismatch, or an unsupported case.

## Coverage record

- Kernel implementation: `src/eponym/kernel_check.nim` (`kCheck`,
  `kernelCheck`, `kernelCheckDef`, `validateElimRules`).
- Corpus harness: `tests/kernel_audit.nim`.
- Accepted-fragment contract: `docs/kernel-fragment-spec.md`.
- CI entry: `tools/ci-local.sh` (module self-test and corpus audit).
- Verified here with Nim 2.2.12; CI selects Nim 2.4.0 via choosenim.
- Last successful sync: `48d8c3213d7cf5782ccc84ab2e1e5ecdaa164bcb` (kernel self-tests and corpus audit rerun after restoring the deliberate bypass mutation).
