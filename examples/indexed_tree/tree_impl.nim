## Leaf-count-indexed tree library (issue #925).
##
## The checked definitions live in `tree.ep` (the `Tree` family) and in
## the `eponymBlock` below (`mkLeaf`, `mkBranch`, `flattenMap`). The
## block is elaborated and kernel-checked at compile time; under
## `requireCompiled()` every definition must lower to ordinary Nim --
## there is no evaluator fallback. Importing modules see only the
## exported checked wrappers; the unchecked direct entries
## (`eponymCompiledRepr_*`) are not exported.
##
## `Tree[A, n]` is a binary tree whose index `n` is its leaf count:
## a leaf has index 1 and a branch adds its children's indices.
## `flattenMap` therefore produces a `Vec[B, n]` -- a Nim `seq[B]`
## whose length the boundary validates against `n` -- from a
## `Tree[A, n]` and a callback `A -> B`. The length relation is
## checked once, in the definition; callers cannot construct a tree
## whose stated leaf count disagrees with its shape, and a host value
## forged to claim the wrong index is rejected at the boundary.

import eponym_mac
import eponym_embed
import std/options

export options

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  import "../../lib/option.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeOption(Option)
  import "tree.ep"
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkLeaf[A: Univ](x: A): Tree[A, 1] = leaf[A](x)
  proc mkBranch[A: Univ](m: Nat, n: Nat, l: Tree[A, m], r: Tree[A, n]):
      Tree[A, add(m, n)] = branch[A](m, n, l, r)
  def(flattenMap, Pi({A: Univ}, Pi({B: Univ},
      Pi({n: Nat}, Tree[A, n] -> (A -> B) -> Vec[B, n])))):
    clause([leaf(x), f], cons[B, 0](f(x), vecnil[B]()))
    clause([branch(m, k, l, r), f],
      vappend[B, m, k](flattenMap(l, f), flattenMap(r, f)))
  proc mkNatLeaf(x: Nat): Tree[Nat, 1] = leaf[Nat](x)
  def(flattenCount, Pi({A: Univ},
      Pi({n: Nat}, Tree[A, n] -> (A -> Nat) -> Vec[Nat, n]))):
    clause([leaf(x), f], cons[Nat, 0](f(x), vecnil[Nat]()))
    clause([branch(m, k, l, r), f],
      vappend[Nat, m, k](flattenCount(l, f), flattenCount(r, f)))
