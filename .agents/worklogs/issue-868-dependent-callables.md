1. Capability: pass runtime-dependent Vec callbacks through a recursive container and invoke them with checked argument/result lengths.
2. Failing layer: current Pi analysis admits one exact dependent-Vec callback shape; container adapters already recurse, but that shape has no cross-container evidence.
3. Shared mechanism: reuse the existing ReprType callback adapter and child plan; do not add a container-specific production predicate.
4. Candidate benefits: List, Option, and Vec callback payloads; keep a simple dependent Pi result and indexed-family dependency rejected until its index obligation is modeled.
5. Evidence: typed and direct entry calls, wrong callback result length rejection, and one nested payload; test only after confirming Nim setup.
6. Exit for this slice: one unanticipated container composition passes without codegen edits; sync runtime contract/manifest/coverage. Broader #868 remains open.
