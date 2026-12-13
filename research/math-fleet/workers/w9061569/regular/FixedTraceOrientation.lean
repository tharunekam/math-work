import Mathlib

namespace Erdos552

open scoped BigOperators

theorem trace_orientation_quartic (T B C d x : ℝ) :
    (x^2+x+B-d)*(x^2-T*x+C-d) =
      (d-x^2)^2+(T-1)*x*(d-x^2)+(T-B-C)*(d-x^2)
      +(C-T*B)*x-T*d+B*C := by
  ring

/-- A high-degree row has a deficit of at least half the reference degree. -/
theorem trace_orientation_high_triangle (d N H q : ℝ)
    (hN : N ≤ d^2+d/2+1) (hH : 0 ≤ H)
    (hrow : -q ≤ N-d^2-d-H-1) : d/2 ≤ q := by linarith

theorem trace_orientation_negative_mass (T p rho : ℝ)
    (hT : 1 < T) (hp : 0 ≤ p) (hrho : 0 ≤ rho)
    (h : rho = -(T-1)*p) : p=0 ∧ rho=0 := by
  by_cases h0 : p=0
  · exact ⟨h0, by simp [h0] at h; exact h⟩
  · have hp0 : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
    have hprod : 0 < (T-1)*p := mul_pos (by linarith) hp0
    exfalso
    linarith

/-- The negative sector of the positive central trace cannot have enough
mass to cancel the first moment when the second moment is at most 3/2. -/
theorem trace_orientation_mirror_budget (T p : ℝ)
    (hT : 3 ≤ T) (h : 1+(T^2-1)*p ≤ 3/2) :
    1-1/(2*(T-1)) ≤ 1-(T+1)*p := by
  have hden : 0 < 2*(T-1) := by linarith
  have hmul : (T+1)*p*(2*(T-1)) ≤ 1 := by nlinarith only [h]
  have hp : (T+1)*p ≤ 1/(2*(T-1)) :=
    (le_div_iff₀ hden).2 hmul
  linarith

theorem trace_orientation_linear_budget (alpha E R : ℝ)
    (h : 1/2 = 2*alpha+E) (ha : alpha ≤ 9/2*R)
    (he : E ≤ 9/4*R) : 2/45 ≤ R := by linarith

theorem trace_orientation_negative_budget (R : ℝ)
    (h : 1/2 ≤ 9/4*R) : 2/9 ≤ R := by linarith

theorem trace_orientation_edge_gap (T B C : ℝ) :
    (2+T-B-C)*(1-1/(2*(T-1)))+(T-1)+(C-T*B)
       -(9/4+3*(T-1)/2) =
    T/2+1/4-(T+1)*B-(2+T-B-C)/(2*(T-1)) := by
  ring

end Erdos552

#print axioms Erdos552.trace_orientation_quartic
#print axioms Erdos552.trace_orientation_high_triangle
#print axioms Erdos552.trace_orientation_negative_mass
#print axioms Erdos552.trace_orientation_mirror_budget
#print axioms Erdos552.trace_orientation_linear_budget
#print axioms Erdos552.trace_orientation_negative_budget
#print axioms Erdos552.trace_orientation_edge_gap
