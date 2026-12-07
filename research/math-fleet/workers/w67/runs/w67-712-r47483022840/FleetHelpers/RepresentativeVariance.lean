import Mathlib

namespace FleetHelpers.RepresentativeVariance

theorem positive_square_remainder (x y : ℝ) :
    max y 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * (y-x) + (y-x)^2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    by_cases hy : 0 ≤ y
    · rw [max_eq_left hy]
      nlinarith
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hy))]
      nlinarith only [sq_nonneg y]
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    rw [max_eq_right hx']
    by_cases hy : 0 ≤ y
    · rw [max_eq_left hy]
      nlinarith only [sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos hy hx']
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hy))]
      nlinarith only [sq_nonneg (y-x)]

theorem finite_positive_square {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hone : ∑ i ∈ s, w i = 1)
    (hcenter : ∑ i ∈ s, w i * (f i-a) = 0) :
    ∑ i ∈ s, w i * max (f i) 0 ^ 2 ≤
      max a 0 ^ 2 + ∑ i ∈ s, w i * (f i-a)^2 := by
  calc
    _ ≤ ∑ i ∈ s, w i * (max a 0 ^ 2 + 2*max a 0*(f i-a) + (f i-a)^2) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (positive_square_remainder a (f i)) (hw i hi)
    _ = max a 0 ^ 2 * (∑ i ∈ s, w i) +
        (2*max a 0) * (∑ i ∈ s, w i*(f i-a)) +
        ∑ i ∈ s, w i*(f i-a)^2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hone, hcenter]; ring

theorem group_variance (mass marked : ℝ) :
    marked * (mass-marked)^2 + (mass-marked)*marked^2 =
      mass*marked*(mass-marked) := by ring

theorem pair_remainder (total part : ℝ) :
    part^2 + part*(total-part) = total*part := by ring

theorem unique_source_opposite {x B : ℝ} (hx0 : 0 ≤ x) (hcap : x ≤ 23/80)
    (hscore : 1 < 3*x^2*B) : 4 < B := by
  by_contra! hB
  have hx2 : x^2 ≤ (23/80 : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcap)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 23/80) hx0)]
  have hm := mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg x))
  nlinarith only [hscore, hx2, hm]

end FleetHelpers.RepresentativeVariance
