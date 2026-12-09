prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR1
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r1 : Row := ⟨1,[7916067082,21643736497,36333592974,8924175592,30730612049,8604870831,7651940869,7484055172],[3,5,7,11,13,23,29,31,83,101,173,229,239,293,1447,1559]⟩
theorem r1_ok : valid .y r1 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r1_ok
def r2 : Row := ⟨2,[11087927446,24815596861,12096035957,33902472413,11776731195,10823801233,29132679119],[3,5,7,11,13,29,31,83,101,229,239,293,1447,1559]⟩
theorem r2_ok : valid .y r2 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r2_ok
end Support26407ZeroYR1
