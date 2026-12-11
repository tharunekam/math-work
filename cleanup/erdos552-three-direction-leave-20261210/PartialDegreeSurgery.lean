import Mathlib

/-! Auxiliary algebra and counting for partial-degree odd-field surgery.
The graph assembly and finite-field character calculation remain in the written proof. -/
namespace Erdos552.PartialDegreeSurgery

theorem capacity (n0 n1 n2 n3 : ℕ) :
    6 * (n0+n1+n2+n3) ≤ (6*n0+4*n1) + 3*(n1+2*n2+3*n3) := by
  omega

theorem progression_budget (Q k r : ℕ) (hr : 1 ≤ r)
    (h : r ≤ 1 + (Q-1-k)/3) (hk : k ≤ Q-1) :
    k + 3*(r-1) ≤ Q-1 := by
  omega

theorem spectral_rearrange (s r B : ℝ) (hs : 0 < s)
    (h : r - 1 - 2*B ≤ s - r/s) :
    r ≤ s + 2*B*s/(s+1) := by
  have h1 : 0 < s+1 := by linarith
  have h2 : r - 1 - 2*B + r/s ≤ s := by linarith
  have h3 : (r - 1 - 2*B + r/s)*s ≤ s*s :=
    mul_le_mul_of_nonneg_right h2 hs.le
  have h4 : r/s*s = r := by field_simp
  have h5 : r*(s+1) ≤ s*(s+1)+2*B*s := by
    rw [add_mul, h4] at h3
    nlinarith only [h3]
  have h6 : r ≤ (s*(s+1)+2*B*s)/(s+1) := (le_div_iff₀ h1).2 h5
  calc
    r ≤ (s*(s+1)+2*B*s)/(s+1) := h6
    _ = s + 2*B*s/(s+1) := by field_simp

end Erdos552.PartialDegreeSurgery

#print axioms Erdos552.PartialDegreeSurgery.capacity
#print axioms Erdos552.PartialDegreeSurgery.progression_budget
#print axioms Erdos552.PartialDegreeSurgery.spectral_rearrange
