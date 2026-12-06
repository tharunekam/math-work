import AdmissibleTransfer
import Case9Upper

/-! Specialization of a kernel-checked bounded-gap classification to the canonical sieve. -/

namespace Fleet687.Progression
open Fleet687.Component

theorem next_prime_bound_gap9 {x z p : ℕ} (oldEnough : 41 ≤ z) (zp : z < p)
    (hp : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < 20*p) :
    Erdos687.Y x+1 ≤ 2*(Erdos687.Y z+1)+6908*p := by
  have checked : Case9.primes.all (fun q => decide (q ≤ 41 ∧ q.Prime ∧ q ≠ 2)) = true := by
    decide +kernel
  have old : ∀ q ∈ Case9.primes, q ≤ z ∧ q.Prime ∧ q ≠ 2 := by
    intro q hq
    have info : q ≤ 41 ∧ q.Prime ∧ q ≠ 2 := of_decide_eq_true (List.all_eq_true.mp checked q hq)
    exact ⟨info.1.trans oldEnough, info.2⟩
  have bound := next_prime_bound_of_admissible (width := 9) (diameter := 3454)
    (by omega) zp hp only old Case9.upper (by omega)
  omega

#print axioms next_prime_bound_gap9

end Fleet687.Progression
