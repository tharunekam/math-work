prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR10
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r10 : Row := ⟨10,[5163714816,18891384231,6171823327,27978259783,5852518565,4899588603,23208466489,5603447169],[3,5,7,11,13,17,29,31,83,101,173,229,239,293,1447,1559,11149]⟩
theorem r10_ok : valid .y r10 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r10_ok
end Support26407ZeroYR10
