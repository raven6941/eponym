# Reversal refinement step cost

Issue #591 asks whether checking a refinement one step at a time is
practical on the reversal chain from #583. This profile measures the
existing `ModuleDriver` incrementally: it loads the shared `nat`, `list`,
and `calc` imports once, then parses and checks one declaration at a time
while retaining the driver's accepted definitions and conversion cache.
Three fresh processes were run. The measurements include parsing the new
declaration, elaboration, usage checking, and the kernel check; they exclude
Nim compilation of the profiling tool, which happens before the timed runs.

## Reproduction

Use Nim 2.4.0 from the repository root:

```sh
HOME=/workspace/.eponym-home \
PATH="/workspace/.eponym-home/.nimble/bin:$PATH" \
  bash tools/profile_reversal_steps.sh
```

The script builds with `-d:elabProfile`, uses a temporary Nim cache, and
starts three separate native profiling processes. Within each process, it
checks `reverse`, `revAcc`, `revAccCorrect`, the two checked artifact steps,
and the `revAccNil` projection proof in one reused driver. The dependency
load time is reported separately because the interactive path pays it once
before checking successive steps.

The two artifact-step declarations mirror the telescope, endpoints, and
lemma applications in `examples/refinement-reversal.json`.

Toolchain: Nim 2.4.0. Profiled repository revision: `0c23bd6`.

## Results

Wall time in milliseconds; each cell is the median of three fresh-process
measurements (the range is shown to make session variation visible).

| Checked declaration or artifact step | Median | Range |
| --- | ---: | ---: |
| Shared `nat` / `list` / `calc` dependency load | 246.3 | 222.0–255.9 |
| `reverse` | 2.7 | 2.5–2.8 |
| `revAcc` | 3.5 | 3.4–4.0 |
| Generalized induction proof `revAccCorrect` | 48.8 | 47.8–54.7 |
| `rev-nil-instance` artifact step | 15.8 | 14.9–18.8 |
| `rev-induction-nil` artifact step | 16.4 | 15.3–16.8 |
| `revAccNil` projection proof | 14.2 | 13.4–14.5 |

`epEval` accounts for about 79% of `revAccCorrect`'s profiled phase time
and 74% of the two artifact-step checks. `epConv` accounts for about 3–5%.
The two artifact steps each check in under 20 ms once the shared context is
loaded; the dependency setup is a one-time cost of about 0.25 s.

## Verdict and limits

For this reversal chain, step-by-step checking is feasible with the current
elaborator. The measurements do not make conversion-cache work from #575 a
prerequisite for this workflow: evaluation, rather than conversion, is the
largest measured phase, and each artifact step checks in under 20 ms.

This is evidence for one small calculation and a reused in-memory driver,
not a latency guarantee for other programs or a full LSP round trip. Larger
proof steps and end-to-end agent interaction should be profiled separately
before extending this conclusion.
