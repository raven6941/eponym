# Repository guidance for agents

Before changing behavior, identify the user-visible capability and read
`.agents/skills/capability-completeness/SKILL.md`. Keep implementation,
examples, and claims in sync in the same change.

## Periodic project-level review

When a coherent project has completed multiple related tasks or PRs that add
a substantial set of related changes, delegate a read-only whole-repository
review to a separate subagent using
`.agents/skills/project-review/SKILL.md`. Run it against the current
repository state, not just the recent diff. Use its findings to update the
issue priorities and record consequential strategic decisions; the review is
not a merge gate for unrelated work.

Update the relevant project documents whenever behavior, syntax, trust
boundaries, runtime support, module boundaries, or roadmap status changes:

- `README.md` for current user-facing capabilities and entry points.
- `docs/known-limitations.md` and `docs/surface-syntax-reference.md` for
  runtime, interop, or accepted-syntax changes.
- `docs/trust-model.md` when guarantees or trusted assumptions change.
- `docs/layers.md` when module ownership, dependencies, or production versus
  experimental status changes.
- `PLAN.md` when architecture, sequencing, or current project status changes.
- `docs/release-notes.md` for user-visible behavior or compatibility changes.

Before claiming, opening, reviewing, or merging a pull request, read and follow
`.agents/skills/pr-merge-discipline/SKILL.md`.

Check claims against the current source and examples. Mark work clearly as
shipped, experimental, proposed, or deferred; remove obsolete in-progress
language when issues close or implementations land. Do not update every file
mechanically: choose the documents whose claims the change affects.
