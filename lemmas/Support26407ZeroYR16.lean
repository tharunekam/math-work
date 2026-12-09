prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR16
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r16 : Row := ⟨16,[12982096584,26709765999,41399622476,13990205094,13670900333,12717970371,13263134806],[3,5,7,11,13,19,29,31,41,83,101,163,229,239,293,1447,1559]⟩
theorem r16_ok : valid .y r16 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r16_ok
def r17 : Row := ⟨17,[5599114419,19326783834,34016640311,6607222929,6287918168,5334988206,5167102509,5880152641],[3,5,7,11,13,17,19,23,29,83,101,173,229,239,293,1447,1559,11149]⟩
theorem r17_ok : valid .y r17 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r17_ok
end Support26407ZeroYR16
