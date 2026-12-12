# Univ-binder generics as Nim type parameters, embedded (issue #866).
#
# A type-polymorphic Eponym definition emits ONE Nim generic proc;
# ordinary Nim code instantiates it at each type. The checked body is
# lowered once with the type parameters abstract -- transport,
# projection, pair/container construction, and eliminators over
# containers of the abstract type all compose. Shapes the direct
# backend cannot lower abstractly keep call-site specialization for
# checked callers and fail closed by name standalone; there is no
# silent boxing.
#
# Checked call sites inside Eponym still specialize the generic body,
# so concrete scalar validation (Bool canonicality, Nat
# nonnegativity) at the caller's boundary is preserved. The generic
# proc serves the Nim boundary, where the typed wrapper converts
# e.g. `bool` to the checked Bool-as-int representation.

import eponym_mac
import std/options

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/option.ep"
  import "../../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)

  proc swap[A: Univ, B: Univ](p: Sig(A, B)): Sig(B, A) =
    (snd p, fst p)
  proc mapOption[A: Univ, B: Univ](f: Pi(x: A, B), o: Option[A]):
      Option[B] =
    optionElim[A, lam(z: Option[A]) => Option[B]](
      none[B](), lam(x: A) => some[B](f x), o)
  requireCompiled()

when isMainModule:
  # The same checked definition, instantiated at two types.
  doAssert swap[int, string]((1, "a")) == ("a", 1)
  doAssert swap[bool, int]((true, 2)) == (2, true)
  doAssert mapOption[int, string](proc(x: int): string = $x,
    some(3)) == some("3")
  doAssert mapOption[string, int](proc(s: string): int = s.len,
    none(string)).isNone
  echo "generic_procs: swap and mapOption at two types each"
