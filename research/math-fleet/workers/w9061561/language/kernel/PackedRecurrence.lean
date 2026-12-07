prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem recurrence_residual_certified : all 32 (fun s => total 29 (fun i => coeff i * sample i s) == defect s) = true := by decide +kernel
#print axioms recurrence_residual_certified

theorem stationary_certified : all 32 (fun s => step defect s == defect s) = true ∧ defect 31 = 0 := by decide +kernel
#print axioms stationary_certified

end W9061561.Packed
