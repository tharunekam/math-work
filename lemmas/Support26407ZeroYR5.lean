prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR5
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r5 : Row := ⟨5,[17045918075,31735774552,4326357170,26132793627,4007052409,3054122447,2886236750,3764097846],[3,5,7,13,17,23,29,83,101,229,239,499,1447,1559,3989]⟩
theorem r5_ok : valid .y r5 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r5_ok
def r6 : Row := ⟨6,[19560947335,6841386431,28647822887,6522081669,5569151707,23878029593,6279127106],[3,5,7,11,13,17,29,83,101,229,239,1447,1559,3989]⟩
theorem r6_ok : valid .y r6 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r6_ok
end Support26407ZeroYR5
