import Mathlib

/-! Arithmetic certificates for the logarithmic signed-orbit lattice count.
The full floor-sum recurrence and finite graph assembly remain separate. -/
namespace Erdos552.SignedOrbitFloorSum

theorem envelope_cross (A B C D M T x : ℤ) :
    (A*x+B)*T ≤ (C*x+D)*M ↔ (A*T-C*M)*x ≤ D*M-B*T := by
  constructor <;> intro h <;> nlinarith only [h]

theorem strict_integral (C D x : ℤ) :
    C*x < D ↔ C*x ≤ D-1 := by omega

theorem budget_monotone (E : ℕ → ℤ)
    (h : ∀ n, E n ≤ E (n+1)+1) :
    Monotone (fun n : ℕ => (n : ℤ)+E n) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_add, Nat.cast_one]
  have hn := h n
  omega

theorem lower_branch (t : ℝ) :
    1-2*(t+t^2/2) = 2-(t+1)^2 := by ring

theorem upper_branch (t : ℝ) :
    1-2*(t+(t^2-(3*t-1)^2)/2) = 8*(t-1/2)^2 := by ring

end Erdos552.SignedOrbitFloorSum

#print axioms Erdos552.SignedOrbitFloorSum.envelope_cross
#print axioms Erdos552.SignedOrbitFloorSum.strict_integral
#print axioms Erdos552.SignedOrbitFloorSum.budget_monotone
#print axioms Erdos552.SignedOrbitFloorSum.lower_branch
#print axioms Erdos552.SignedOrbitFloorSum.upper_branch
