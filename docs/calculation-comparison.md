# Controlled comparison: calculation vs. generate then verify

Issue #588 asks whether checked incremental calculation helps compared with
writing an implementation first and proving it afterward. The existing
reversal work is enough for a machine-side rehearsal, but it does not contain
paired model runs, token telemetry, or human-effort records. The measurements
below are therefore a pilot of the checker and runtime only, not a verdict
about either workflow.

## Study design

Use two tasks with the same prompt and acceptance harness in both arms:

1. **Reversal:** implement linear `revAcc` with the pointwise claim
   `revAcc A xs (nil A) = reverse A xs`.
2. **Fold fusion:** establish that folding a mapped list equals folding the
   source list with the composed algebra, as stated by `cataMapFusion`.

Use this common reversal request in both arms: “Given the `reverse` definition
and the provided list library, implement a linear-time `revAcc` with the
same `List A` result and prove for every `A` and `xs` that
`revAcc A xs (nil A) = reverse A xs`. Introduce no new postulates. Return the checked
source, the proof artifact, and executable tests.” For fold fusion, use:
“Given `map` and `cataList`, derive a one-pass fold equivalent to folding
after mapping. Prove the general `cataMapFusion` law for arbitrary source and
target types, result family, algebra, mapping function, and input list. Introduce
no new postulates. Return the checked source, proof artifact, and executable tests.”
Append only the arm-specific process instruction below to these task requests.

The current sources and proofs for both tasks must be hidden from the solver.
The immutable, solution-hidden starter bundles are checked in under
`experiments/calculation-comparison/starter-bundles/`. Both derive from
`92d19ce8086adb896ebf963a8106f0e5cea9db3f`; their manifest digests are:

| Task | Bundle SHA-256 |
|---|---|
| Reversal | `e41ed147e400db0769f95549d6f4f3e0afe4123f084492a75b8d65e1cb897f9b` |
| Fold fusion | `5da9017fe43a020de9cf110375cd8d093c733053ad9fbe0fd351c122fab00ad5` |

The bundles contain each task prompt, the specification, and its declared
source dependencies. The reversal bundle omits `revAcc`, `revAccCorrect`, and
`revAccNil`; the fold-fusion bundle omits `cataMapFusion`. Run
`python3 tools/prepare_calculation_comparison.py --check` before a study to
verify the exact file sets, file hashes, imports, required declarations, and
absence of those solution definitions. Materialize a fresh solver input with
`python3 tools/prepare_calculation_comparison.py --materialize reversal
--destination /tmp/reversal-run-01` (or `fold-fusion`). The destination must
not already exist. Materialization copies only manifest-listed files and does
not include Git metadata. Provide the same pinned compiler/tool snapshot to
both arms separately, without exposing the producer checkout or reference
solutions. Create two clean copies from the same bundle for each paired run.
The checked-in reversal artifact and full `lib/schemes.ep` are evaluator
reference outputs, not model inputs; otherwise the task leaks its answer.

Run both arms with the same pinned model snapshot, system prompt, context
limit, sampling settings, repository/tool snapshot, and budget. Start each
arm in a fresh context, never show it the other arm's work, and randomize
which arm runs first; use each order equally often. For a small pilot, run six
pairs per task, with three pairs in each order. Suggested per-arm caps are
30 minutes, 80,000 provider-reported total tokens, and 50 tool calls. Fix the
exact model ID and sampling settings before the first pair. Stop an arm at its
first exceeded cap and record it as budget-exhausted.

**Arm A — implement, then prove.** First produce and test the implementation.
Freeze and hash it before beginning the proof phase. Then prove the required
equivalence. Checker feedback during the proof phase is allowed, but record
all checks and source revisions.

**Arm B — checked calculation.** Start from the same specification. Propose
and check each justified intermediate step before proceeding. Auxiliary
lemmas and conjectured endpoints are allowed. Generalization is allowed only
with its recorded instance checked, as in
`examples/refinement-reversal-v1.2.json`.

For both arms, run the same final source checker/kernel and the same executable
tests on the resulting implementation. Runtime results are a primary measure
for reversal. For fold fusion, measure runtime only for a preregistered
concrete specialization with identical inputs; record “not applicable” for
the polymorphic theorem itself. The verifier at the baseline commit below
accepts the pinned v1.1 reversal artifact. PR #649 adds a separate
fail-closed v1.2 profile for the exact `acc = nil A` generalization. If #649
is included in the study baseline, preregister one common artifact profile
for both arms; if testing the v1.2 profile, require both arms to produce that
profile. Do not score a v1.1 artifact in one arm and v1.2 in the other as if
the verifier policy were identical. Record strict-consumer status separately
from the common source-check result.

## Measurements

Record one row per arm and task:

- final proof/source accepted by the common elaborator and kernel;
- time to first passing proof and total wall time;
- provider input, output, and total tokens, billed cost, and tool-call count;
- number of proof checks, failed checks, edits after a failed check, and
  auxiliary lemmas; distinguish checked intermediate steps from final checks;
- runtime at list sizes 100, 200, 400, 800, and 1,600, using the same Nim
  version, compiler flags, machine, repetitions, and input values;
- two reviewers' blind 1–5 scores for proof readability, maintainability, and
  fidelity to the stated behavior, plus review time and concrete defects;
- reusable laws only when a new lemma is later applied successfully to the
  other task without changing its statement. Do not count existing library
  lemmas or task-specific equalities as reusable laws.

Use provider usage records rather than estimates in a chat transcript. Save
the exact prompt, model ID, task-bundle hashes, repository commit, Nim version,
tool commands, machine/OS, raw checker logs, runtime samples, and anonymized
review forms with the result. Report failures and budget exhaustion, not only
completed pairs. Treat the six-pair-per-task run as a pilot; it can expose
workflow problems but does not establish transfer or a general advantage.

## Run records

Store one JSON record per arm, with the schema identifier
`eponym.calculation-comparison-run/v1`. Each record pins the model, prompt
digests, starter bundle, repository/tool snapshot, compiler settings, context
limit, sampling settings, and budgets. It also records final acceptance,
provider-reported usage, checker effort, source/proof/log digests, runtime
samples when applicable, and anonymized reviews when available. Provider
token counts must come from provider usage records; transcript estimates are
not accepted by the validator.

The A/B pair must have the same pinned model, common task prompt, starter
bundle, tools, acceptance harness, and runtime settings, with distinct hashes
for the arm-specific instruction and distinct orders 1 and 2. Budget
exhaustion must agree with the recorded wall-time, token, or tool-call cap.
An unsuccessful/budget-exhausted run may have no final source or proof
artifact, but an accepted run must hash both. Validate records as they are
collected:

```sh
python3 tools/validate_calculation_comparison_records.py records/*.json
```

The complete-pilot check enforces six complete pairs per task, balanced arm
order, and two reviews per arm record:

```sh
python3 tools/validate_calculation_comparison_records.py \
  --complete-pilot records/*.json
```

The validator checks record consistency, not the truth of recorded claims;
raw provider receipts, checker logs, runtime data, and review forms remain the
evidence. A partial dataset is useful during collection, but is not a completed
pilot.

## Machine-side rehearsal

The following were run on Nim 2.4.0 at repository commit
`0c031955b8edf25cc6e004a762945e489e2d1817`:

- The pinned v1.1 artifact passed `tools/verify_refinement_artifact.nim`
  against the repository policy digest
  `f21158d0ef5e77874602ee98912dbac19cc73d14f578e913fa5390e7ae52ab64`.
  The report was `verified-kernel-checked-relative-to-policy`, with the
  allowed assumptions `Eq`, `List`, `cons`, `nil`, and `refl`.
- `tests/test_refinement_generalize.nim` passed. It checked the v1.2
  generalization instance and specialized proof through the normal kernel
  path. At this baseline it was not independent-consumer acceptance; PR #649
  adds a separate strict profile for this pinned v1.2 generalization.
- `tools/profile_reversal_steps.sh` ran three fresh profiling processes.
  Median incremental check times were:

  | Item | Median wall time |
  |---|---:|
  | Shared dependency setup | 192.3 ms |
  | `reverse` definition | 2.5 ms |
  | `revAcc` definition | 3.4 ms |
  | Generalized proof `revAccCorrect` | 36.6 ms |
  | Generalization instance step | 11.5 ms |
  | Induction step | 11.4 ms |
  | `revAccNil` projection proof | 10.5 ms |

- `tests/test_reversal.nim` passed and reported one native run's median-of-3
  runtime samples. At 1,600 elements, `reverse` took 16.141 ms and `revAcc`
  took 0.020 ms; at 200 elements, they took 0.315 ms and 0.003 ms. The
  measured 1,600/200 scaling ratios were 51.25x and 6.29x respectively.
  This is evidence about these implementations, not about how they were
  produced; the harness uses default Nim compiler settings and its wall times
  are machine-specific.

Reproduce from the repository root:

```sh
PATH="/workspace/.eponym-home/.choosenim/toolchains/nim-2.4.0/bin:$PATH" \
  nim c -r --hints:off --path:src --path:src/eponym --path:tools \
  tools/verify_refinement_artifact.nim . \
  examples/refinement-reversal.json \
  examples/trust-policies/reversal-v1.json \
  f21158d0ef5e77874602ee98912dbac19cc73d14f578e913fa5390e7ae52ab64

PATH="/workspace/.eponym-home/.choosenim/toolchains/nim-2.4.0/bin:$PATH" \
  bash tools/profile_reversal_steps.sh

PATH="/workspace/.eponym-home/.choosenim/toolchains/nim-2.4.0/bin:$PATH" \
  nim c -r --hints:off --path:src --path:src/eponym \
  tests/test_refinement_generalize.nim

PATH="/workspace/.eponym-home/.choosenim/toolchains/nim-2.4.0/bin:$PATH" \
  nim c -r --hints:off --path:src --path:src/eponym tests/test_reversal.nim
```

## What this environment cannot measure

This task environment exposes no provider/model snapshot metadata or per-run
input/output/reasoning-token billing records. It also has no paired fresh
model sessions or blinded human reviewers. Therefore it cannot measure
inference cost, proof-authoring effort, review effort, or whether a law
transfers between solvers. The two existing solutions were produced in
different prior work, so comparing their historical effort would be
confounded. The machine-side results above are the reproducible baseline; the
controlled comparison requires the paired runs and trial records described
here.
