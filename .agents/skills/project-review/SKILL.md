---
name: project-review
description: Use at the end of a substantial project made up of multiple related tasks or PRs. Delegates an independent, read-only review of the current Eponym repository against its goals and ranks high-return improvement opportunities.
---

# Periodic project-level review

Use this review after a coherent body of work has landed across multiple
related tasks or PRs. It replaces ad hoc external re-reviews pasted into the
conversation. It is a strategic review of the current repository, not a
review of only the latest diff and not a merge gate for unrelated changes.

## Delegate an independent review

The orchestrating agent should create a separate subagent for the review when
the agent environment supports delegation. Give it this skill and ask it to
inspect the current repository read-only. The reviewer must not edit files,
file or modify issues, comment on PRs, or merge changes. If delegation is not
available, explain that constraint and perform the review as a distinct
read-only pass.

Ask the reviewer to:

1. Read the `Project goals` declaration at the top of `decisions.org`, the
   relevant architecture and trust documents, `PLAN.md`, and the current
   issue queue. Confirm the current branch/commit and whether the worktree is
   dirty before interpreting findings.
2. Inspect implementation, examples, and tests across the repository to
   evaluate the product as it exists now. Verify important claims against
   source or executable evidence where practical; distinguish direct
   evidence from an inference or an unverified claim.
3. Evaluate progress against each project goal:
   - Useful, predictable dependent types for Nim programmers, including
     least surprise and properties that application programmers care about.
   - Testing Epigram ideas in a modern, applied programming context.
   - Agent-assisted or agent-driven development, including both proofs about
     completed code and interactive tools for constructing correct code.
4. Evaluate whether these directions reinforce each other through clean
   boundaries. Treat Squiggol or other proof workflows as possible layers
   over Eponym; assess any proposed package split from evidence about stable
   APIs rather than assuming one is required.
5. Identify important shortcomings and opportunities, especially work that
   removes surprising behavior, closes a shared runtime/codegen or Nim value
   boundary gap, validates a real application property, or unlocks multiple
   use cases.
6. Search the issue queue for existing tickets that cover each finding.
   Clearly label gaps already tracked, partially tracked, and not tracked.
   Do not file issues or change priorities; return recommendations for the
   maintainer to act on.

## Return a decision-ready report

Keep the report concise and specific. Include:

- The repository commit and review scope.
- A short assessment of progress against all three goals.
- The highest-impact shortcomings, each with evidence (file/test/example
  paths and issue or PR numbers) and a confidence level.
- A ranked list of actionable opportunities. For each, state expected user
  value, approximate scope or effort, dependencies/blockers, whether an issue
  already tracks it, and why it ranks above or below adjacent work.
- Any architectural seams or boundaries that appear stable or premature,
  including implications for keeping a Squiggol layer in this repository or
  eventually extracting it.
- Claims the reviewer could not verify and evidence needed to verify them.

Do not produce a generic SWOT, capability-count leaderboard, or an
unprioritized list of ideas. Prefer a small number of changes with clear
mechanisms and shared payoff. Separate implemented capability from evidence
that it works, and separate a checked theorem from host/runtime assumptions.

The orchestrating agent should compare the report with active work and prior
decisions, resolve factual disagreements, then update issue ordering and
`decisions.org` only where the review reveals a consequential choice. Treat
the review as evidence, not authority; record what changed in priorities and
why.
