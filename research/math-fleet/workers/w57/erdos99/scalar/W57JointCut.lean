import Mathlib

namespace W57.JointCut

/-- Exact unit-contact squared-length variation for a tangent speed a
and second-order contraction coefficient (1-e)/2. -/
theorem contact_variation (e a t : ℝ) :
    (1-(1-e)*a^2*t^2/2)^2+(a*t)^2-1 =
      e*a^2*t^2+(1-e)^2*a^4*t^4/4 := by
  ring

theorem contact_positive (e a t : ℝ) (he : 0 < e)
    (ha : 0 < a^2) (ht : 0 < t) :
    0 < e*a^2*t^2+(1-e)^2*a^4*t^4/4 := by
  have h : 0 < e*a^2*t^2 := mul_pos (mul_pos he ha) (by positivity)
  have h' : 0 ≤ (1-e)^2*a^4*t^4/4 := by positivity
  linarith

/-- The exact two-dimensional diameter squared-length expansion, with
(x,y) the original diameter, (a,b) the first-order velocity, and
(c,d) the (unscaled) second-order contraction vector. -/
theorem diameter_variation (x y a b c d e t : ℝ) :
    (x+t*a-(1-e)*t^2*c/2)^2+
      (y+t*b-(1-e)*t^2*d/2)^2-(x^2+y^2) =
      2*t*(x*a+y*b)+t^2*(a^2+b^2-(1-e)*(x*c+y*d))
        -(1-e)*t^3*(a*c+b*d)+(1-e)^2*t^4*(c^2+d^2)/4 := by
  ring

/-- Strict projection advantage on a nonempty support, including zero
coefficients outside the active support. -/
theorem weighted_projection_gap {ι : Type*} (s : Finset ι)
    (a w : ι → ℝ) (R : ℝ)
    (h : ∀ i ∈ s, R < w i)
    (hs : ∃ i ∈ s, 0 < (a i)^2) :
    R * (∑ i ∈ s, (a i)^2) < ∑ i ∈ s, w i * (a i)^2 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_right (le_of_lt (h i hi)) (sq_nonneg _)
  · obtain ⟨i, hi, hai⟩ := hs
    exact ⟨i, hi, mul_lt_mul_of_pos_right (h i hi) hai⟩

theorem quadratic_gap (V R S W : ℝ)
    (hV : V ≤ R*S) (hW : R*S < W) : V-W < 0 := by
  linarith

/-- Once the higher-order tail fits inside the negative quadratic gap,
even a zero first-order diameter derivative gives strict shortening. -/
theorem negative_tail (L Q C K t : ℝ) (ht : 0 < t) (hL : L ≤ 0)
    (hsmall : C*t+K*t^2 < -Q) :
    2*t*L+t^2*Q+t^3*C+t^4*K < 0 := by
  have h : 0 < (-Q-C*t-K*t^2)*t^2 :=
    mul_pos (by linarith) (by positivity)
  have h' : 2*t*L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hL
  nlinarith

/-- The fixed narrow-sector arithmetic bound at D>=160: eleven
candidate cuts are inside the second-order projection regime. -/
theorem narrow_sector_budget (D : ℝ) (hD : 160 ≤ D) :
    11 < D-50/D := by
  have hp : 0 < D := by linarith
  have hq : 50/D < 1 := (div_lt_iff₀ hp).2 (by linarith)
  linarith

end W57.JointCut
