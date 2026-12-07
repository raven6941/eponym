## A source-language inline lambda is immediately applied and compiled through
## the strict public wrapper, exercising tLam beta reduction in direct codegen.
import eponym_mac

eponymBlock:
  import "fixtures/require_compiled_beta_red.ep"
  runtimeType(Int, int)
  proc checkedBetaRed(value: Int): Int = betaRed(value)
  requireCompiled()

doAssert checkedBetaRed(6) == 12
echo "test_codegen_strict_beta_red: strict inline-lambda beta reduction passed"
