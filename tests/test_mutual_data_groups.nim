## Issue #724: bounded parsing and positivity validation for mutual data groups.

import strutils
import ../src/eponym/elab

proc accepts(src: string): bool =
  try:
    discard elabCheck(src)
    true
  except CatchableError as e:
    echo "unexpected error: ", e.msg
    false

proc rejects(src, fragment: string): bool =
  try:
    discard elabCheck(src)
    false
  except ElabError as e:
    fragment in e.msg

let prelude = """
data(Nat, Univ) where
| zero : Nat
| suc (n : Nat) : Nat
"""

let positive = prelude & """
mutual
data(Expr, Nat -> Univ) where
| eLeaf : Expr zero
| ePattern (n : Nat) (p : Pattern n) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
"""
doAssert accepts(positive), "direct cross-family recursive fields elaborate"

let mutualFold = positive & """
postulate(Eq, Pi(A: Univ, A -> A -> Univ))
postulate(refl, Pi(A: Univ, Pi(x: A, Eq A x x)))
proc exprCount (n : Nat) (e : Expr n) : Nat =
  exprElim (lam(i: Nat) => lam(v: Expr i) => Nat)
    (lam(i: Nat) => lam(v: Pattern i) => Nat)
    zero
    (lam(n: Nat) => lam(p: Pattern n) => lam(ih: Nat) => suc ih)
    (lam(n: Nat) => lam(e: Expr n) => lam(ih: Nat) => suc ih)
    n e
proc nestedProof : Eq Nat
    (exprCount zero (ePattern zero (pExpr zero eLeaf)))
    (suc (suc zero)) = refl Nat (suc (suc zero))
"""
doAssert accepts(mutualFold), "mutual eliminators recurse across both families"

let higherOrder = prelude & """
mutual
data(Expr, Nat -> Univ) where
| eBad (n : Nat) (k : Pattern n -> Expr n) : Expr n
data(Pattern, Nat -> Univ) where
| pExpr (n : Nat) (e : Expr n) : Pattern n
"""
doAssert rejects(higherOrder, "nested, higher-order, or unsupported family occurrence"),
  "higher-order group recursion is rejected"

let familyInIndex = prelude & """
mutual
data(Expr, Nat -> Univ) where
| eLeaf : Expr zero
data(Pattern, Nat -> Univ) where
| pBad (n : Nat) (e : Expr n) : Pattern (Expr n)
"""
doAssert rejects(familyInIndex, "uses a group family in its result index"),
  "group-family occurrences in result indices are rejected"

echo "test_mutual_data_groups: grouped declaration and positivity checks passed"
