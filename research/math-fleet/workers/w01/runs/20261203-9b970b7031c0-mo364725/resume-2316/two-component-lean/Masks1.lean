import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks8 : ∀ r : Fin 64, maskCheck (512 + r.val) = true := by decide +kernel
theorem masks9 : ∀ r : Fin 64, maskCheck (576 + r.val) = true := by decide +kernel
theorem masks10 : ∀ r : Fin 64, maskCheck (640 + r.val) = true := by decide +kernel
theorem masks11 : ∀ r : Fin 64, maskCheck (704 + r.val) = true := by decide +kernel
theorem masks12 : ∀ r : Fin 64, maskCheck (768 + r.val) = true := by decide +kernel
theorem masks13 : ∀ r : Fin 64, maskCheck (832 + r.val) = true := by decide +kernel
theorem masks14 : ∀ r : Fin 64, maskCheck (896 + r.val) = true := by decide +kernel
theorem masks15 : ∀ r : Fin 64, maskCheck (960 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
