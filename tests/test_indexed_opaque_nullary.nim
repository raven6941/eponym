## A host constructor can implement an indexed opaque family while erasing
## its compile-time-only Nat index at the direct representation boundary.

import eponym_mac

type AstExpr = ref object
  kind: string

proc hostVariable(): AstExpr = AstExpr(kind: "variable")

eponymBlock:
  import "../lib/nat.ep"
  postulate(Expr, Nat -> Univ)
  postulate(variable, Pi(n: Nat, Expr[n]))
  runtimeType(Nat, int)
  runtimeType(Expr, AstExpr)
  bindPostulate(variable, hostVariable, Expr)

  proc makeVariable(): Expr[2] = variable[2]()

static:
  doAssert declared(eponymCompiledRepr_makeVariable)

doAssert makeVariable().kind == "variable"
echo "test_indexed_opaque_nullary: mapped family constructor passed"
