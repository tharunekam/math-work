prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem transition_certified : all 32 (fun s => all 10 (fun d => next s d == digitMask s d)) = true := by decide +kernel
#print axioms transition_certified

theorem initial_certified : all 32 (fun s => sample 0 s == (if s == 0 || s == 4 then 0 else 1)) = true := by decide +kernel
#print axioms initial_certified

end W9061561.Packed
