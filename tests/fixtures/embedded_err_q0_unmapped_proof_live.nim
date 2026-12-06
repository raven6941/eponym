## A checked q0 proof parameter needs no Nim representation. The same
## dependent proof type remains uncallable at runtime when its binder is live.
import eponym_mac

type FMat = seq[seq[float64]]
type FVec = seq[float64]

eponymBlock:
  import "runtime_cexpr_logsum.ep"
  data(Convex, CExpr -> Univ):
    proc cvLogSum(e: CExpr): Convex[e]
  runtimeType(Int, int)
  runtimeType(Nat, int)
  runtimeType(Float, float64)
  runtimeType(Mat, FMat)
  runtimeType(VectorData, FVec)
  runtimeVector(Vec)
  runtimeIndexedNatRecursive(VExpr)
  runtimeCExprLogSum(CExpr, VExpr)

  proc liveCExpr(e: CExpr, proof {.unrestricted.}: Convex[e]): CExpr =
    e
