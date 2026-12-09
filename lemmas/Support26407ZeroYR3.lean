prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR3
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r3 : Row := ⟨3,[3941716339,17669385754,4949824850,26756261306,4630520088,3677590126,3509704429,21986468012],[3,5,7,13,17,23,29,31,83,101,173,229,239,293,1447,1559,11149]⟩
theorem r3_ok : valid .y r3 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r3_ok
def r4 : Row := ⟨4,[24103062364,38792918841,11383501459,33189937916,11064196698,10111266736,10821242135],[3,5,7,11,13,29,31,83,101,163,229,239,1447,1559,3989]⟩
theorem r4_ok : valid .y r4 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r4_ok
end Support26407ZeroYR3
