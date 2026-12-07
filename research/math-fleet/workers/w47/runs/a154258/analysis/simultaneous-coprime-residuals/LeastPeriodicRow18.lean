module

prelude
public import LeastPeriodicData
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

theorem rows_from_18 : ∀ u : Fin 3, ∀ t : Fin 15,
    2 ≤ (18+u.val) → 2 ≤ t.val → (fib (18+u.val)%2=1 ∨ fib t.val%2=1) →
    let h := fib (18+u.val)+fib t.val^2
    h≤142131 → h%2=0 → ∃ i, Trial h i := by decide +kernel

end A154258.ResidueCertificate.Core.LeastPeriodicLower
