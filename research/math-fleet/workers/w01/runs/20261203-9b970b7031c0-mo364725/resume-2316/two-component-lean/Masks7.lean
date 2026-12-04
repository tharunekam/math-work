import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks56 : ∀ r : Fin 64, maskCheck (3584 + r.val) = true := by decide +kernel
theorem masks57 : ∀ r : Fin 64, maskCheck (3648 + r.val) = true := by decide +kernel
theorem masks58 : ∀ r : Fin 64, maskCheck (3712 + r.val) = true := by decide +kernel
theorem masks59 : ∀ r : Fin 64, maskCheck (3776 + r.val) = true := by decide +kernel
theorem masks60 : ∀ r : Fin 64, maskCheck (3840 + r.val) = true := by decide +kernel
theorem masks61 : ∀ r : Fin 64, maskCheck (3904 + r.val) = true := by decide +kernel
theorem masks62 : ∀ r : Fin 64, maskCheck (3968 + r.val) = true := by decide +kernel
theorem masks63 : ∀ r : Fin 64, maskCheck (4032 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
