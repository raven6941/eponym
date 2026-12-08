type
  HostScalarCell* = object
    value*: int
    enabled*: int
    nestedValues*: seq[int]
    pair*: tuple[f0: int, f1: int]
  HostScalarBatch* = object
    cells*: seq[HostScalarCell]
