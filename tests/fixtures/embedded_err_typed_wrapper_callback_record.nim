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
  proc callPoint(g: Point -> Point, value: Point): Point = g(value)

discard callPoint(proc(p: RuntimePoint): RuntimePoint = p,
  RuntimePoint(length: 1, values: @[1]))
