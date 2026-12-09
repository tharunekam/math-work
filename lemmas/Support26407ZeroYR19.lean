prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR19
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r19 : Row := ⟨19,[1624763401,15352432816,2632871911,2313567150,1360637188,1192751491,19669515074,1905801623],[3,5,7,13,17,19,23,29,31,53,83,101,173,229,251,293,499,1447,1811,11149]⟩
theorem r19_ok : valid .y r19 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r19_ok
def r20 : Row := ⟨20,[21455116548,36144973025,8735555643,8416250882,7463320920,8173296319,8008485355],[3,5,7,11,13,19,29,83,101,229,239,1447,1559,3989]⟩
theorem r20_ok : valid .y r20 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r20_ok
end Support26407ZeroYR19
