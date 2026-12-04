import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks48 : ∀ r : Fin 64, maskCheck (3072 + r.val) = true := by decide +kernel
theorem masks49 : ∀ r : Fin 64, maskCheck (3136 + r.val) = true := by decide +kernel
theorem masks50 : ∀ r : Fin 64, maskCheck (3200 + r.val) = true := by decide +kernel
theorem masks51 : ∀ r : Fin 64, maskCheck (3264 + r.val) = true := by decide +kernel
theorem masks52 : ∀ r : Fin 64, maskCheck (3328 + r.val) = true := by decide +kernel
theorem masks53 : ∀ r : Fin 64, maskCheck (3392 + r.val) = true := by decide +kernel
theorem masks54 : ∀ r : Fin 64, maskCheck (3456 + r.val) = true := by decide +kernel
theorem masks55 : ∀ r : Fin 64, maskCheck (3520 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
