import eponym_mac

eponymBlock:
  # `unitv` elaborates to a core constant (`tC`) for which the direct
  # representation backend has no runtime value representation.
  proc unitValue(): unitTy = unitv
  requireCompiled()
