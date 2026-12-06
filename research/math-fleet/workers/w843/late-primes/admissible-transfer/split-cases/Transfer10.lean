import AdmissibleTransfer
import Case10Upper

/-! Specialization of a kernel-checked bounded-gap classification to the canonical sieve. -/

namespace Fleet687.Progression
open Fleet687.Component

theorem next_prime_bound_gap10 {x z p : ℕ} (oldEnough : 59 ≤ z) (zp : z < p)
    (hp : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < 22*p) :
    Erdos687.Y x+1 ≤ 2*(Erdos687.Y z+1)+8846*p := by
  have checked : Case10.primes.all (fun q => decide (q ≤ 59 ∧ q.Prime ∧ q ≠ 2)) = true := by
    decide +kernel
  have old : ∀ q ∈ Case10.primes, q ≤ z ∧ q.Prime ∧ q ≠ 2 := by
    intro q hq
    have info : q ≤ 59 ∧ q.Prime ∧ q ≠ 2 := of_decide_eq_true (List.all_eq_true.mp checked q hq)
    exact ⟨info.1.trans oldEnough, info.2⟩
  have bound := next_prime_bound_of_admissible (width := 10) (diameter := 4423)
    (by omega) zp hp only old Case10.upper (by omega)
  omega

#print axioms next_prime_bound_gap10

end Fleet687.Progression
