import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks16 : ∀ r : Fin 64, maskCheck (1024 + r.val) = true := by decide +kernel
theorem masks17 : ∀ r : Fin 64, maskCheck (1088 + r.val) = true := by decide +kernel
theorem masks18 : ∀ r : Fin 64, maskCheck (1152 + r.val) = true := by decide +kernel
theorem masks19 : ∀ r : Fin 64, maskCheck (1216 + r.val) = true := by decide +kernel
theorem masks20 : ∀ r : Fin 64, maskCheck (1280 + r.val) = true := by decide +kernel
theorem masks21 : ∀ r : Fin 64, maskCheck (1344 + r.val) = true := by decide +kernel
theorem masks22 : ∀ r : Fin 64, maskCheck (1408 + r.val) = true := by decide +kernel
theorem masks23 : ∀ r : Fin 64, maskCheck (1472 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
