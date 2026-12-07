import CubicInverseCore

namespace E138Regularity.Higher

open scoped BigOperators

/-- Second moment after n independent samples, keeping the initial offset. -/
noncomputable def independent_sum_second {I : Type*} [Fintype I]
    (p X : I → ℝ) : ℕ → ℝ → ℝ
  | 0, a => a ^ 2
  | n + 1, a => ∑ i, p i * independent_sum_second p X n (a + X i)

/-- Exact finite-sample variance, applied pointwise to the translated
threefold convolution before summing over its physical argument. -/
theorem independent_centered_second {I : Type*} [Fintype I]
    (p X : I → ℝ) (total : ∑ i, p i = 1) (centered : ∑ i, p i * X i = 0) :
    ∀ (n : ℕ) (a : ℝ), independent_sum_second p X n a =
      a ^ 2 + (n : ℝ) * (∑ i, p i * (X i) ^ 2) := by
  intro n
  induction n with
  | zero => intro a; simp [independent_sum_second]
  | succ n ih =>
      intro a
      let V := ∑ i, p i * (X i) ^ 2
      simp only [independent_sum_second, ih]
      change (∑ i, p i * ((a + X i) ^ 2 + (n : ℝ) * V)) =
        a ^ 2 + (n.succ : ℝ) * V
      calc
        _ = ∑ i, ((a ^ 2 + (n : ℝ) * V) * p i +
            (2 * a) * (p i * X i) + p i * X i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (a ^ 2 + (n : ℝ) * V) * (∑ i, p i) +
            (2 * a) * (∑ i, p i * X i) + V := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, V]
        _ = _ := by rw [total, centered, Nat.cast_succ]; ring

/-- A common empirical translate approximating both endpoints gives a true
period in normalized squared Hilbert distance. -/
theorem common_probe_period_squared (x y witness : ℝ) :
    (x - y) ^ 2 ≤ 2 * ((x - witness) ^ 2 + (y - witness) ^ 2) := by
  nlinarith [sq_nonneg (x + y - 2 * witness)]

/-- The two arithmetic bounds in the smoothing argument combine directly
with the actual endpoint-transport energy estimate. -/
theorem sampled_transport_budget (v6 v8 v24 s16 eta k lam rad err : ℝ)
    (h8 : v8 ≤ v6) (h24 : 0 ≤ v24) (hr : 0 ≤ rad)
    (hs : 0 < s16) (err_bound : err ≤ 4 * k * lam * v6 + rad * v8)
    (scale1 : 8 * k * lam * v6 * v24 ≤ eta * s16 / 2)
    (scale2 : 2 * rad * v6 * v24 ≤ eta * s16 / 2) :
    2 * err * v24 / s16 ≤ eta := by
  apply (div_le_iff₀ hs).mpr
  have small := mul_le_mul_of_nonneg_left h8 hr
  have both := mul_le_mul_of_nonneg_right err_bound h24
  have radmono := mul_le_mul_of_nonneg_right small h24
  nlinarith

end E138Regularity.Higher
