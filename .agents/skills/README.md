# Agent skills for this repo

These files are agent skills in the standard `SKILL.md` format (YAML
frontmatter with `name` and `description`, followed by instructions).
They encode this project's working discipline — the lessons that were
previously only in individual agents' private notes — so that every
agent working in this repo makes the same decisions the same way.

| Skill | Covers |
| --- | --- |
| `issue-scoping` | Filing, splitting, and closing issues: technique-proving experiments (narrow scope is correct) vs feature changes (must be comprehensive over the claimed surface). |
| `pr-merge-discipline` | Issue claims, worktrees, squash PRs, the CI matrix and merge gate, review conduct. |
| `benchmarking-discipline` | Fair baselines, first-measurement skepticism, profiling surprising results. |
| `capability-completeness` | "Done" = described + documented + demonstrated; same-change sync across user docs, limitations, trust, architecture, and release notes. |
| `verifier-assurance` | When changing verification tooling, keep claims scoped and prove the checker/harness detects representative defects. |
| `mistake-retrospectives` | When work (yours or another agent's) turns out to have been a mistake — mis-scoped, a hidden limiting decision, a false claim — deciding whether it is a repeatable pattern and turning it into a skill change via PR. |
| `project-review` | Delegating a periodic whole-repository review that compares current capabilities and gaps with Eponym's goals, then ranks high-ROI opportunities. |

To use them, point your agent harness at this directory (or copy /
symlink the skill folders into wherever your harness discovers skills,
e.g. `.claude/skills/` or your Codex skills path). When a lesson is
learned that changes how work should be scoped, reviewed, measured, or
documented here, update the relevant skill in the same PR that teaches
the lesson — a skill that drifts from practice is worse than none.
