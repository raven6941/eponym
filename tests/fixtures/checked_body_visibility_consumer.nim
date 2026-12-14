import checked_body_visibility_producer

doAssert classifyFlag(false) == 1
doAssert classifyFlag(true) == 0
doAssert eponymCompiledRepr_classifyFlag(0) == 1
doAssert eponymCompiledRepr_classifyFlag(1) == 0

var rejected = false
try:
  discard eponymCompiledRepr_classifyFlag(2)
except ValueError:
  rejected = true
doAssert rejected, "the exported direct entry must validate Bool payloads"
