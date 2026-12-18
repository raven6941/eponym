## Wrapper parameter container positions in a mutual group
## (#581 Gate 3 remainder): a mutual member wrapped in a
## datatype whose field puts the parameter under an Option
## layer admits at typed and direct boundaries. Separate
## file: the combined block exceeds the macro VM iteration
## limit.
import std/options
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_nested_inductive_wrapper_containers.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(WrapC)
  runtimeIndexedFamilyGroup(ExprC, PatternC)
  requireCompiled()
  proc mkPatLeaf(): PatternC[zero] = pcLeaf
  proc mkExprWrap(n: Nat, p: WrapC[PatternC[n]]): ExprC[suc(n)] =
    ecWrap(n, p)
  proc mkPatWOpt(n: Nat, x: Option[PatternC[n]]):
      WrapC[PatternC[n]] = wcOpt[PatternC[n]](x)
  proc mkPatWRec(n: Nat, x: Option[WrapC[PatternC[n]]]):
      WrapC[PatternC[n]] = wcRecOpt[PatternC[n]](x)
  proc mkPatWSome(n: Nat, x: PatternC[n]): WrapC[PatternC[n]] =
    wcSome[PatternC[n]](x)
  proc passExpr(n: Nat, e: ExprC[n]): ExprC[n] = e

let patLeaf = mkPatLeaf()
discard passExpr(1, mkExprWrap(0, mkPatWOpt(0, some(patLeaf))))
discard passExpr(1, mkExprWrap(0,
  mkPatWRec(0, some(mkPatWSome(0, patLeaf)))))
discard eponymCompiledRepr_passExpr(
  mkExprWrap(0, mkPatWOpt(0, some(patLeaf))))

echo "wrapper container positions mutual ok"
