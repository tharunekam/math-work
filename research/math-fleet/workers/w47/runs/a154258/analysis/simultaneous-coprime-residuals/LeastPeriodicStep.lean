module

prelude
public import LeastPeriodicData
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

theorem step_spec : ∀ d : Fin 522, 0 < d.val → d.val ∣ step := by decide +kernel
theorem palette_spec : ∀ i, 1 < palette i ∧ palette i ≤ 521 := by decide +kernel

end A154258.ResidueCertificate.Core.LeastPeriodicLower
