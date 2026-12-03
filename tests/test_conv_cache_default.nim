## Issue #595: the default elaboration path reuses successful conversion goals.

import elab

when isMainModule:
  var drv = initModuleDriver()
  discard drv.elabFile("lib/nat_lemmas.ep")
  doAssert drv.ms.convCacheProbes > 0
  doAssert drv.ms.convCacheHits > 0
  echo "ok: default conversion cache probes=", drv.ms.convCacheProbes,
    " hits=", drv.ms.convCacheHits
