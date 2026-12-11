import eponym_mac
import eponym_embed

type RuntimePoint = object
  length: int
  values: seq[int]

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/vec.ep"
  record(Point):
    field(length, Nat)
    field(values, Vec[Nat, length])
  runtimeType(Point, RuntimePoint)
  proc pointIdN[n: Nat](value: Point): Point = value

discard pointIdN(RuntimePoint(length: 1, values: @[1]))
