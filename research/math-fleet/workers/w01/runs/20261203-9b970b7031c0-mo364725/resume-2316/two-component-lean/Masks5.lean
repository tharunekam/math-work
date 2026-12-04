import FiniteData
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem masks40 : ∀ r : Fin 64, maskCheck (2560 + r.val) = true := by decide +kernel
theorem masks41 : ∀ r : Fin 64, maskCheck (2624 + r.val) = true := by decide +kernel
theorem masks42 : ∀ r : Fin 64, maskCheck (2688 + r.val) = true := by decide +kernel
theorem masks43 : ∀ r : Fin 64, maskCheck (2752 + r.val) = true := by decide +kernel
theorem masks44 : ∀ r : Fin 64, maskCheck (2816 + r.val) = true := by decide +kernel
theorem masks45 : ∀ r : Fin 64, maskCheck (2880 + r.val) = true := by decide +kernel
theorem masks46 : ∀ r : Fin 64, maskCheck (2944 + r.val) = true := by decide +kernel
theorem masks47 : ∀ r : Fin 64, maskCheck (3008 + r.val) = true := by decide +kernel

end W01MO364725.TwoComponent
