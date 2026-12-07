prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem growth_certified : all 31 (fun i => let s := i+1; let x := perron s; let y := step perron s; decide (0 < x ∧ 8952454197616700*x < 1000000000000000*y ∧ 1000000000000000*y < 8952454197616701*x)) = true := by decide +kernel
#print axioms growth_certified

end W9061561.Packed
