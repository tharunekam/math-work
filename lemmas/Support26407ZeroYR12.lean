prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR12
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r12 : Row := ⟨12,[18267916550,32957773027,5548355645,27354792102,5229050884,4276120922,4986096321,4979979488],[3,5,7,11,13,17,29,83,101,229,239,1447,1559,3989]⟩
theorem r12_ok : valid .y r12 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r12_ok
def r14 : Row := ⟨14,[14293565564,1574004660,23380441116,1254699898,301769936,18610647822,1011745335,1005628502],[3,5,7,13,17,29,31,43,83,101,229,499,1447,1889,3989,28669]⟩
theorem r14_ok : valid .y r14 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r14_ok
end Support26407ZeroYR12
