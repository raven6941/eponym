# Common task: fold fusion for lists

Given `map` from `lib/list.ep` and `cataList` from `lib/schemes.ep`, derive a
one-pass fold equivalent to folding the mapped list. Prove the general law for
arbitrary source type `A`, target type `B`, result family `P : List B -> Univ`,
empty case `nilC`, cons algebra `consC`, mapping function `g : A -> B`, and
input `xs : List A`. Do not introduce postulates.

The required proposition is:

```text
Eq (P (map A B g xs))
   (cataList B P nilC consC (map A B g xs))
   (cataList A (lam(u: List A) => P (map A B g u))
     nilC
     (lam(x: A) => lam(tl: List A) =>
       lam(ih: P (map A B g tl)) => consC (g x) (map A B g tl) ih)
     xs)
```

Return checked source, a refinement proof artifact, and executable tests. For
runtime comparison, preregister one concrete specialization and use identical
inputs in both arms; do not claim a runtime result for the polymorphic theorem.
The evaluator will use the same pinned checker and runtime harness for both
study arms.

The source import closure listed in `bundle.json` is the full task workspace.
It intentionally contains no `.git` directory; materialize it into a fresh
directory for each arm. The compiler/tool snapshot is supplied separately and
must not expose the producer repository or its solution files.
