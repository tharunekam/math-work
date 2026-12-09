prelude
import Support26407ZeroComputation
namespace Support26407ZeroYR8
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroComputation
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
def r8 : Row := ⟨8,[9138065464,22865734879,37555591356,10146173974,31952610431,9826869213,8873939251,9577797817],[3,5,7,11,13,29,31,83,101,163,173,229,239,293,1447,1559]⟩
theorem r8_ok : valid .y r8 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r8_ok
def r9 : Row := ⟨9,[3002529152,16730198567,31420055044,4010637662,25817074119,3691332901,2738402939,2570517242,3442261505],[3,5,7,13,17,23,29,31,83,101,173,229,239,293,499,1447,1559,1889,11149]⟩
theorem r9_ok : valid .y r9 = true := by
  rw [valid_eq]
  decide +kernel
#print axioms r9_ok
end Support26407ZeroYR8
