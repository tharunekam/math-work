prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR0
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r0 : Row := ⟨0,[15630042089,29357711504,44047567981,16638150599,38444587056,16318845838,15365915876],[3,5,7,11,13,29,31,41,83,101,163,239,293,1447,1559]⟩
theorem r0_ok : valid .y r0 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r0_ok
end Support26407ZeroYR0
