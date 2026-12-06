import Mathlib

namespace Fleet661

/-- Algebraic Cauchy-to-wedge step for a partial coverage graph. -/
theorem partial_cover_wedge_lower (E S n G : ℝ)
    (hn : 0 < n) (hG : 0 < G) (hE : 0 ≤ E)
    (hsize : 2*n*G ≤ E) (hCS : E^2 ≤ n*G*S) :
    E ≤ S-E := by
  have h₁ : (n*G)*(2*E) ≤ E*E := by
    calc
      (n*G)*(2*E) = (2*n*G)*E := by ring
      _ ≤ E*E := mul_le_mul_of_nonneg_right hsize hE
  have h₂ : (n*G)*(2*E) ≤ (n*G)*S :=
    h₁.trans (by simpa only [pow_two] using hCS)
  have h₃ := (mul_le_mul_left₀ (mul_pos hn hG)).mp h₂
  linarith

/-- Scaling the partial cover bound into the cubic-density form. -/
theorem partial_cover_cubic_density (η n L C : ℝ)
    (hη : 0 ≤ η) (h : η^2*n/4 ≤ L*C)
    (hC : η*C ≤ C) (hL : 0 ≤ L) :
    η^3*n ≤ 4*L*C := by
  calc
    η^3*n = 4*η*(η^2*n/4) := by ring
    _ ≤ 4*η*(L*C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4*L*(η*C) := by ring
    _ ≤ 4*L*C := mul_le_mul_of_nonneg_left hC (by positivity)

end Fleet661
