---
name: capability-completeness
description: Use when finishing a feature, updating docs, or judging whether a capability is "done". Covers described + documented + demonstrated, same-change documentation sync across the project, and what counts as a demonstration (embedded examples with real surface area).
---

# Capability completeness: described, documented, demonstrated

A capability is only complete when all three hold. A merged
implementation with none of them is how known-but-unused results
accrue cost of delay: they exist, nobody can find or trust them, and
later work assumes they were never built.

## The three parts

1. **Described** — the design and its rationale are written down where
   the project keeps them (`decisions.org` for choices, the relevant
   `docs/` page for mechanism), including the trust boundary: what
   Eponym checks, what the host language checks, and what stays
   trusted.
2. **Documented** — user-facing docs match the shipped behavior. Select the
   documents affected by the change and update them in the same change:
   `README.md` for user-facing capability claims;
   `docs/known-limitations.md` and `docs/surface-syntax-reference.md` for
   runtime, interop, or syntax changes; `docs/trust-model.md` for guarantees
   and trusted assumptions; `docs/layers.md` for module boundaries or
   production/experimental status; `PLAN.md` for architecture, sequencing,
   and current status; and `docs/release-notes.md` for user-visible behavior
   or compatibility changes. Do not edit every file mechanically; follow the
   change's claims to their sources of truth.
3. **Demonstrated** — an embedded example where normal Nim code uses
   the capability through Eponym's checked definitions. Eponym is
   first and foremost an embedded language in Nim; demonstrate through
   embedded examples unless that is strongly infeasible. The
   standalone (`.ep`) grammar and semantics are identical to the
   embedded context's — never maintain separate syntax for the two.

## Same-change sync rule

Any codegen or interop change that changes runtime behavior,
per-definition tiering/back-end selection, or wrapper/codec coverage
must update `docs/known-limitations.md` **in the same change**. Check other
affected documents too. Verify status against current source and examples;
distinguish shipped, experimental, proposed, and deferred work. Remove stale
"planned" or "in progress" statements when work lands or its issue closes.
Do not defer sync to a later cleanup pass. A stale statement that a feature is
unsupported can mislead just as much as an unsupported feature being claimed.

## What counts as a demonstration

- The example must have surface area a programmer could reasonably
  mess up without guardrails. A session-types demo whose protocol is
  trivially correct by construction demonstrates nothing; the Paxos
  example replaced it because the value-indexed ticket discipline can
  actually be gotten wrong.
- If a simpler motivating case doesn't need dependent types (it was
  already expressible in ordinary typed code), it is not the headline
  example. Pick the case where the checker earns its keep.
- Examples use the prelude (`lib/bool.ep`, `lib/list.ep`, `lib/vec.ep`,
  `lib/nat_lemmas.ep`) via real `import` instead of redefining standard
  types locally.
- When architecture, dependency direction, or production/experimental
  boundaries change, update `PLAN.md` and `docs/layers.md` in the same change.
  Keep README capability claims current as experiments evolve or graduate.
