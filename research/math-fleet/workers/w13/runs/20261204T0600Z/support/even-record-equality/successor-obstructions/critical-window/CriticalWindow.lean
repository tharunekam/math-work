module
public import Mathlib.Tactic
@[expose] public section
namespace W13CriticalWindow

/-- Lower bound on multiples in a block, expressed by quotient differences. -/
theorem interval_multiples_lower {N J p : ℕ} (hp : 0 < p) (hJ : J ≤ N) :
    J / p ≤ N / p - (N-J)/p := by
  have h₁ := Nat.div_mul_le_self (N-J) p
  have h₂ := Nat.div_mul_le_self J p
  have h : (N-J)/p + J/p ≤ N/p := by
    apply (Nat.le_div_iff_mul_le hp).2
    rw [Nat.add_mul]
    omega
  omega

/-- Compensation by a deterministic lower bound, once the full hit
budget and the interval-count formula have been certified. -/
theorem compensated_budget (P : Finset ℕ) (N J H R : ℕ)
    (hP : ∀ p ∈ P, 0 < p) (hJ : J ≤ N)
    (hBudget : R + ∑ p ∈ P, (N/p - (N-J)/p) ≤ H) :
    R + ∑ p ∈ P, J/p ≤ H := by
  have h : (∑ p ∈ P, J/p) ≤ ∑ p ∈ P, (N/p - (N-J)/p) := by
    apply Finset.sum_le_sum
    intro p hp
    exact interval_multiples_lower (hP p hp) hJ
  omega

#print axioms interval_multiples_lower
#print axioms compensated_budget

end W13CriticalWindow
