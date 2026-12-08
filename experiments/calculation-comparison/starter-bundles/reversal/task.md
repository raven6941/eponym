# Common task: linear list reversal

Given `lib/reverse.ep` and the bundled list library, implement a linear-time
accumulator-based reversal and prove that it computes the existing `reverse`
when started with the empty accumulator. In Eponym notation, the required
claim is `revAcc A xs (nil A) = reverse A xs` for arbitrary `A` and `xs`. Do not
introduce postulates. Return the checked source, a refinement proof artifact,
and executable Nim tests. The evaluator will use the same pinned checker and
runtime harness for both study arms.

The source import closure listed in `bundle.json` is the full task workspace.
It intentionally contains no `.git` directory; materialize it into a fresh
directory for each arm. The compiler/tool snapshot is supplied separately and
must not expose the producer repository or its solution files.
