## Body-only type parameter standalone (#581 Gate 3): a generic
## definition whose type parameter is mentioned only in the body
## admits standalone as one Nim generic proc; instantiation is
## explicit (`ghide[int, string](x)`), the typed wrapper passing its
## own parameters explicitly, exactly Nim's semantics for a body-only
## generic parameter. Checked call sites still specialize, phantom
## parameters still drop from the direct proc, and a body-only
## parameter composes with a static bracket length. An imported
## body-only helper runs through a checked caller, and a body-only
## signature-index helper still validates Vec lengths at the
## boundary.

import eponym_mac
import std/options

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/vec.ep"
  import "fixtures/body_only_generic.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeVector(Vec)
  # `B` appears only in the body, not in the compiled signature.
  proc ghide[A: Univ, B: Univ](x: A): A =
    let y: Option[B] = none[B]()
    x
  # Body-only use through equality elimination at `B`, discarded.
  proc ghideEq[A: Univ, B: Univ](x: A, b: B): A =
    let z: B = eqElim[B, b](lam(y: B) => lam(q: Eq[B, b, y]) => B, b, b,
      refl[B, b]())
    x
  # Phantom `C` drops from the direct proc; body-only `B` stays.
  proc ghidePhantom[A: Univ, B: Univ, C: Univ](x: A): A =
    let y: Option[Option[B]] = none[Option[B]]()
    x
  # Static bracket length plus body-only `B`: explicit instantiation
  # lists both.
  proc ghideVec[B: Univ, n: Nat](xs: Vec[Nat, n]): Vec[Nat, n] =
    let y: Option[B] = none[B]()
    xs
  # Checked caller specializes at (Nat, Bool).
  proc useGhide(x: Nat): Nat = ghide[Nat, Bool](x)
  # Imported body-only helper through a checked caller.
  proc useImp(x: Nat): Nat = ghideImp[Nat, Bool](x)
  # Body-only signature-index helper: the boundary still evaluates
  # the index and rejects a wrong-length Vec.
  proc twiceHide[B: Univ](n: Nat): Nat =
    let y: Option[B] = none[B]()
    add(n, n)
  proc lenTwiceHide(n: Nat, xs: Vec[Bool, twiceHide[Nat](n)],
                    g: Pi(ys: Vec[Bool, twiceHide[Nat](n)], Nat)): Nat =
    add(g(xs), n)
  requireCompiled()

when isMainModule:
  doAssert ghide[int, string](5) == 5
  doAssert ghide[string, int]("s") == "s"
  doAssert eponymCompiledRepr_ghide[int, string](6) == 6
  doAssert ghideEq[int, string](5, "s") == 5
  doAssert ghidePhantom[int, string, bool](7) == 7
  doAssert ghideVec[string, 3]([1, 2, 3]) == [1, 2, 3]
  doAssert useGhide(9) == 9
  doAssert useImp(11) == 11
  let boolLen: proc(ys: seq[bool]): int {.closure.} =
    proc(ys: seq[bool]): int = ys.len
  doAssert lenTwiceHide(2, @[true, false, true, false], boolLen) == 6
  var rejected = false
  try:
    discard lenTwiceHide(2, @[true, false], boolLen)
  except ValueError:
    rejected = true
  doAssert rejected, "wrong-length Vec rejected at boundary"
  echo "test_generic_body_only_type_param: passed"
