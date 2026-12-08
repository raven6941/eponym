## A small Nim-shaped pure expression with a checked simplification.
## `doubleNegation` uses embedded Nim `not` syntax; Eponym checks the body
## and the theorem that it is equivalent to the original Boolean value.

import eponym_mac

eponymBlock:
  import "../../lib/bool.ep"
  import "../../lib/eq.ep"
  runtimeType(Bool, bool)

  proc doubleNegation(flag: Bool): Bool = not (not flag)
  proc unchanged(flag: Bool): Bool = flag

  # A small policy expression with a checked refactoring: when authenticated,
  # either administrators or owners are allowed through. Use the core Bool
  # eliminator, whose strict runtime representation is supported. The
  # embedded infix `and`/`or` conveniences are covered separately by the
  # short-circuit tests and use thunked conditionals.
  proc boolAnd(left: Bool, right: Bool): Bool =
    boolElim(lam(value: Bool) => Bool, right, false, left)
  proc boolOr(left: Bool, right: Bool): Bool =
    boolElim(lam(value: Bool) => Bool, true, right, left)
  proc allowDirect(authenticated: Bool, isAdmin: Bool, isOwner: Bool): Bool =
    boolAnd(authenticated, boolOr(isAdmin, isOwner))
  proc allowFactored(authenticated: Bool, isAdmin: Bool, isOwner: Bool): Bool =
    boolOr(boolAnd(authenticated, isAdmin), boolAnd(authenticated, isOwner))

  compileTimeOnly(andDistributes)
  proc andDistributes(enabled: Bool, left: Bool, right: Bool): Eq[Bool,
      boolAnd(enabled, boolOr(left, right)),
      boolOr(boolAnd(enabled, left), boolAnd(enabled, right))] =
    boolElim(
      lam(flag: Bool) => Eq[Bool,
        boolAnd(flag, boolOr(left, right)),
        boolOr(boolAnd(flag, left), boolAnd(flag, right))],
      refl[Bool](boolOr(left, right)),
      refl[Bool](false),
      enabled)

  compileTimeOnly(doubleNegationCorrect)
  proc doubleNegationCorrect(flag: Bool): Eq[Bool, doubleNegation(flag), unchanged(flag)] = notNot(flag)

  compileTimeOnly(allowFactoredCorrect)
  proc allowFactoredCorrect(authenticated: Bool, isAdmin: Bool,
      isOwner: Bool): Eq[Bool,
        allowDirect(authenticated, isAdmin, isOwner),
        allowFactored(authenticated, isAdmin, isOwner)] =
    andDistributes(authenticated, isAdmin, isOwner)

when isMainModule:
  doAssert doubleNegation(true)
  doAssert not doubleNegation(false)
  for authenticated in [false, true]:
    for isAdmin in [false, true]:
      for isOwner in [false, true]:
        doAssert allowDirect(authenticated, isAdmin, isOwner) ==
          allowFactored(authenticated, isAdmin, isOwner)
  echo "pure Nim subset: checked Boolean rewrites passed"
