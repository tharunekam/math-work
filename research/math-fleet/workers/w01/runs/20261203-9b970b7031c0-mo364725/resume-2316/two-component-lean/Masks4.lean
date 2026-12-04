import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks32 : ∀ r : Fin 64, maskCheck (2048 + r.val) = true := by decide +kernel
theorem masks33 : ∀ r : Fin 64, maskCheck (2112 + r.val) = true := by decide +kernel
theorem masks34 : ∀ r : Fin 64, maskCheck (2176 + r.val) = true := by decide +kernel
theorem masks35 : ∀ r : Fin 64, maskCheck (2240 + r.val) = true := by decide +kernel
theorem masks36 : ∀ r : Fin 64, maskCheck (2304 + r.val) = true := by decide +kernel
theorem masks37 : ∀ r : Fin 64, maskCheck (2368 + r.val) = true := by decide +kernel
theorem masks38 : ∀ r : Fin 64, maskCheck (2432 + r.val) = true := by decide +kernel
theorem masks39 : ∀ r : Fin 64, maskCheck (2496 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
