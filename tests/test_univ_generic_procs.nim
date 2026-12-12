## Issue #866: Univ-binder generics emit one Nim generic proc with type
## parameters; Nim call sites instantiate it. Before this slice the
## generic route was restricted to List folds -- a pair swap, pair
## construction, Option map, or composition over abstract types kept
## call-site specialization and a standalone definition was rejected
## under strict compilation. The probe in `canCompileGenericDefRepr`
## is now the decision for every shape the direct backend lowers with
## the type parameters abstract.
##
## Checked call sites inside Eponym still specialize (beta-reduce) the
## generic body, so concrete scalar validation at the caller's
## boundary is preserved; the generic proc serves the Nim boundary.
import eponym_mac
import std/options
import std/strutils

eponymBlock:
  import "../lib/nat.ep"
  import "../lib/bool.ep"
  import "../lib/option.ep"
  import "../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)

  proc gswap[A: Univ, B: Univ](p: Sig(A, B)): Sig(B, A) =
    (snd p, fst p)
  proc gpair[A: Univ, B: Univ](x: A, y: B): Sig(A, B) = (x, y)
  proc gmapOpt[A: Univ, B: Univ](f: Pi(x: A, B), o: Option[A]):
      Option[B] =
    optionElim[A, lam(z: Option[A]) => Option[B]](
      none[B](), lam(x: A) => some[B](f x), o)
  proc gcomp[A: Univ, B: Univ, C: Univ](f: Pi(x: B, C),
      g: Pi(x: A, B), x: A): C = f (g x)
  # Phantom/erased-only type parameters: `B` appears in no compiled
  # signature position (its argument is erased) and `A` in none at
  # all. The direct proc drops them -- Nim cannot instantiate a
  # parameter no call mentions -- while the typed wrapper keeps the
  # checked interface.
  proc gconst[A: Univ, B: Univ](x: A, y: B): A = x
  proc gphantom[A: Univ](x: Nat): Nat = suc x
  # Checked caller: specializes `gswap` at (Nat, Bool), so the
  # boundary still validates the Bool component canonicality.
  proc useSwap(p: Sig(Nat, Bool)): Sig(Bool, Nat) = gswap[Nat, Bool](p)
  requireCompiled()

when isMainModule:
  # One generic proc, instantiated at two types from ordinary Nim.
  doAssert gswap[int, string]((1, "a")) == ("a", 1)
  doAssert gswap[bool, int]((true, 2)) == (2, true)
  doAssert eponymCompiledRepr_gswap[int, string]((1, "a")) == ("a", 1)
  doAssert gpair[int, string](1, "a") == (1, "a")
  doAssert gpair[bool, bool](true, false) == (true, false)
  doAssert gmapOpt[int, string](proc(x: int): string = $x,
    some(3)) == some("3")
  doAssert gmapOpt[string, int](proc(s: string): int = s.len,
    none(string)).isNone
  doAssert gcomp[int, string, int](proc(s: string): int = s.len,
    proc(x: int): string = $x, 42) == 2
  doAssert gconst[int, string](1, "a") == 1
  doAssert gphantom[string](1) == 2
  doAssert useSwap((3, true)) == (true, 3)
  # The checked caller's boundary rejects a noncanonical Bool even
  # though the generic body itself is representation-abstract.
  var rejected = false
  try:
    discard eponymCompiledRepr_useSwap((3, 2))
  except ValueError as err:
    rejected = err.msg.contains("Bool")
  doAssert rejected, "checked caller validates concrete components"
  echo "test_univ_generic_procs: passed"
