module

prelude
public import LeastPeriodicData
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

theorem rows_from_15 : ∀ u : Fin 3, ∀ t : Fin 15,
    2 ≤ (15+u.val) → 2 ≤ t.val → (fib (15+u.val)%2=1 ∨ fib t.val%2=1) →
    let h := fib (15+u.val)+fib t.val^2
    h≤142131 → h%2=0 → ∃ i, Trial h i := by decide +kernel

end A154258.ResidueCertificate.Core.LeastPeriodicLower
