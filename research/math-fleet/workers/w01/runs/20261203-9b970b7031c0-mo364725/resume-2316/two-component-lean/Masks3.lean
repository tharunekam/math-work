import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks24 : ∀ r : Fin 64, maskCheck (1536 + r.val) = true := by decide +kernel
theorem masks25 : ∀ r : Fin 64, maskCheck (1600 + r.val) = true := by decide +kernel
theorem masks26 : ∀ r : Fin 64, maskCheck (1664 + r.val) = true := by decide +kernel
theorem masks27 : ∀ r : Fin 64, maskCheck (1728 + r.val) = true := by decide +kernel
theorem masks28 : ∀ r : Fin 64, maskCheck (1792 + r.val) = true := by decide +kernel
theorem masks29 : ∀ r : Fin 64, maskCheck (1856 + r.val) = true := by decide +kernel
theorem masks30 : ∀ r : Fin 64, maskCheck (1920 + r.val) = true := by decide +kernel
theorem masks31 : ∀ r : Fin 64, maskCheck (1984 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
