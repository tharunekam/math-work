import Mathlib

namespace FleetHelpers.OccupancyBooleanHarris

/-- Boolean OR convolution: counts for absence and presence of a retained triple. -/
def orConv (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 * b.1, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)

theorem orConv_total (a b : ℕ × ℕ) :
    (orConv a b).1 + (orConv a b).2 = (a.1 + a.2) * (b.1 + b.2) := by
  simp only [orConv]
  ring

theorem orConv_assoc (a b c : ℕ × ℕ) :
    orConv (orConv a b) c = orConv a (orConv b c) := by
  apply Prod.ext <;> simp only [orConv] <;> ring

theorem orConv_unit (a : ℕ × ℕ) :
    orConv (1, 0) a = a := by
  apply Prod.ext <;> simp [orConv]

/-- Conditional expectation on a Bernoulli coordinate. -/
def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

theorem covariance_identity (p a b c d : ℝ) :
    mix p (a*c) (b*d) - mix p a b * mix p c d =
      p*(1-p)*(b-a)*(d-c) := by
  unfold mix
  ring

theorem mix_products (p a b c d : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    mix p a b * mix p c d ≤ mix p (a*c) (b*d) := by
  have h : 0 ≤ p*(1-p)*(b-a)*(d-c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)
  rw [← covariance_identity p a b c d] at h
  linarith

/-- The numerical induction step of positive association, given the two
conditional lower bounds and monotonicity of the two conditional means. -/
theorem conditional_harris_step (p a b c d e f : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hab : a ≤ b) (hcd : c ≤ d)
    (he : a*c ≤ e) (hf : b*d ≤ f) :
    mix p a b * mix p c d ≤ mix p e f := by
  calc
    _ ≤ mix p (a*c) (b*d) := mix_products p a b c d hp hp' hab hcd
    _ ≤ _ := by
      unfold mix
      exact add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left hf hp)

end FleetHelpers.OccupancyBooleanHarris
