module

prelude
public import LeastPeriodicData
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

theorem smooth_spec : ∀ i, ∀ d : Fin 522, 0<d.val → d.val<palette i → d.val ∣ smooth i := by decide +kernel

end A154258.ResidueCertificate.Core.LeastPeriodicLower
