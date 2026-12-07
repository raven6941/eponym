import eponym_mac
import eponym_embed

type Matrix = seq[seq[int]]

when defined(eponymRuntimeBridgeTests):
  eponymRuntimeBridgeTestBlock:
    import "fixtures/runtime_indexed_cross_family.ep"
    runtimeType(Nat, int)
    runtimeType(Mat, Matrix)
    runtimeVector(Vec)
    runtimeIndexedFamily(VExpr)
    runtimeIndexedFamily(CExpr)

    proc roundTrip(expression: CExpr): CExpr = expression
    runtimeValue(roundTrip)

  export roundTrip
