import Mathlib

open scoped BigOperators
namespace Erdos552

theorem low_leave_centered_column {ι : Type*} [DecidableEq ι]
    (H : Finset ι) (P L : ι → ι → ℝ) (x : ι → ℝ) (s : ℝ)
    (hsum : ∑ j ∈ H, x j = 0)
    (hp : ∀ i j, j ∈ H → P i j = 1 + (if i = j then s else 0) - L i j)
    (i : ι) :
    (∑ j ∈ H, (P i j - (if i = j then s else 0))*x j) =
      -(∑ j ∈ H, L i j*x j) := by
  calc
    _ = ∑ j ∈ H, (x j - L i j*x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hp i j hj]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, hsum]; ring

theorem low_leave_tail_capture {ι : Type*} (H : Finset ι)
    (e w : ι → ℝ) (γ : ℝ)
    (he : ∀ i ∈ H, γ ≤ e i) (hw : ∀ i ∈ H, 0 ≤ w i) :
    γ*(∑ i ∈ H, w i) ≤ ∑ i ∈ H, e i*w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (he i hi) (hw i hi))

theorem low_leave_cross_capture (q b c l : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 ≤ c)
    (hc : q-4*b ≤ c) (hCS : c^2 ≤ l*(q*(1-q))) :
    (max 0 (q-4*b))^2/(q*(1-q)) ≤ l := by
  have hmax : max 0 (q-4*b) ≤ c := max_le hc0 hc
  have hpos : 0 ≤ max 0 (q-4*b) := le_max_left _ _
  apply (div_le_iff₀ (mul_pos hq0 (by linarith))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hmax)
    (show 0 ≤ c+max 0 (q-4*b) by linarith)]

theorem low_leave_zero_complement (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1-z-z*(1-z)/(1-z*(1-z)) =
      (1-z)^3/(1-z*(1-z)) := by
  have hd : 0 < 1-z*(1-z) := by nlinarith [sq_nonneg (z-1/2)]
  field_simp [ne_of_gt hd]
  <;> ring

theorem low_leave_near_q (z : ℝ) (hz0 : 4999/10000 ≤ z) (hz1 : z ≤ 1/2) :
    2499/10000 ≤ z*(1-z) ∧ z*(1-z) ≤ 1/4 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz0)
        (show 0 ≤ 1/2-z by linarith)]
  · nlinarith [sq_nonneg (z-1/2)]

theorem low_leave_near_mass (z b q m : ℝ)
    (hz : 4999/10000 ≤ z) (hb : b ≤ 1/200)
    (hq0 : 2499/10000 ≤ q) (hq1 : q ≤ 1/4)
    (hm : m ≤ 1-z+b-(max 0 (q-4*b))^2/(q*(1-q))) :
    m < 9/40 := by
  have hc : 2299/10000 ≤ max 0 (q-4*b) :=
    le_trans (by linarith) (le_max_right _ _)
  have hc2 : (2299/10000 : ℝ)^2 ≤ (max 0 (q-4*b))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ max 0 (q-4*b)+2299/10000 by linarith)]
  have hden : 0 < q*(1-q) := mul_pos (by linarith) (by linarith)
  have hdenupper : q*(1-q) ≤ 3/16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1)
      (show 0 ≤ 3/4-q by linarith)]
  have hratio : (2299/10000 : ℝ)^2/(3/16) ≤ (max 0 (q-4*b))^2/(q*(1-q)) := by
    apply (le_div_iff₀ hden).2
    have hh := mul_le_mul_of_nonneg_left hdenupper
      (show 0 ≤ (2299/10000 : ℝ)^2/(3/16) by norm_num)
    norm_num at hh ⊢
    linarith
  linarith

theorem low_leave_near_triangle (τ x : ℝ)
    (hτ : τ ≤ 1/10+x) (hx : x^2 ≤ (9/40)*(2501/5000)) :
    τ < 11/25 := by
  by_contra h
  have hx0 : 17/50 ≤ x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx0)
    (show 0 ≤ x+17/50 by linarith)]

theorem low_leave_saturated_triangle (τ : ℝ) (h : τ^2 ≤ 1/12) :
    τ < 29/100 := by
  by_contra hh
  have ht : 29/100 ≤ τ := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ τ+29/100 by linarith)]

end Erdos552

#print axioms Erdos552.low_leave_centered_column
#print axioms Erdos552.low_leave_tail_capture
#print axioms Erdos552.low_leave_cross_capture
#print axioms Erdos552.low_leave_zero_complement
#print axioms Erdos552.low_leave_near_q
#print axioms Erdos552.low_leave_near_mass
#print axioms Erdos552.low_leave_near_triangle
#print axioms Erdos552.low_leave_saturated_triangle
