## Generic equality elimination (#581 Gate 3): a standalone generic
## definition whose body eliminates an equality over its type parameter
## compiles to one Nim generic proc; the erased proof passes the base
## value through. Dependent motive results (Vec[A, i]) compose, and
## boundary validation still rejects a wrong-length Vec.

import eponym_mac

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/vec.ep"
  import "../lib/bool.ep"
  runtimeType(Bool, bool)
  runtimeType(Nat, int)
  runtimeVector(Vec)
  requireCompiled()
  proc transportA[A: Univ](x: A): A =
    eqElim[A, x](lam(y: A) => lam(q: Eq[A, x, y]) => A, x, x, refl[A, x]())
  proc transportVec[A: Univ](n: Nat, xs: Vec[A, n]): Vec[A, n] =
    eqElim[Nat, n](lam(i: Nat) => lam(q: Eq[Nat, n, i]) => Vec[A, i],
      xs, n, refl[Nat, n]())
  proc transportPair[A: Univ, B: Univ](p: Sig(A, B)): Sig(A, B) =
    eqElim[Sig(A, B), p](
      lam(y: Sig(A, B)) => lam(q: Eq[Sig(A, B), p, y]) => Sig(A, B),
      p, p, refl[Sig(A, B), p]())
  proc useTransport(x: Nat): Nat = transportA[Nat](x)

proc expect(ok: bool, message: string) =
  if not ok: quit("FAIL: " & message, 1)
  echo "ok: ", message

when isMainModule:
  expect(transportA(5) == 5, "generic eqElim over Nat")
  expect(transportA(true), "generic eqElim over Bool")
  expect(transportA("s") == "s", "generic eqElim over host string")
  expect(transportVec(2, @[true, false]) == @[true, false],
    "dependent Vec motive over generic element")
  expect(transportPair((3, true)) == (3, true), "Sigma motive generic")
  expect(useTransport(9) == 9, "checked caller of generic transport")
  var rejected = false
  try:
    discard transportVec(3, @[true, false])
  except ValueError:
    rejected = true
  expect(rejected, "wrong-length Vec rejected at boundary")
  echo "generic eqElim: all checks passed"
