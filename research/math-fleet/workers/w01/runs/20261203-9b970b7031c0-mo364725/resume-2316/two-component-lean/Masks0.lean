import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks0 : ∀ r : Fin 64, maskCheck (0 + r.val) = true := by decide +kernel
theorem masks1 : ∀ r : Fin 64, maskCheck (64 + r.val) = true := by decide +kernel
theorem masks2 : ∀ r : Fin 64, maskCheck (128 + r.val) = true := by decide +kernel
theorem masks3 : ∀ r : Fin 64, maskCheck (192 + r.val) = true := by decide +kernel
theorem masks4 : ∀ r : Fin 64, maskCheck (256 + r.val) = true := by decide +kernel
theorem masks5 : ∀ r : Fin 64, maskCheck (320 + r.val) = true := by decide +kernel
theorem masks6 : ∀ r : Fin 64, maskCheck (384 + r.val) = true := by decide +kernel
theorem masks7 : ∀ r : Fin 64, maskCheck (448 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
