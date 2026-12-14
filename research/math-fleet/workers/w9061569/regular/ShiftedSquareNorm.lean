import Mathlib

namespace Erdos552

private theorem shifted_norm_log_lower_pow (q x : ℝ) (k : ℕ)
    (hq : 0 < q) (hx : 0 < x) (hb : q^k ≤ x) :
    (k:ℝ)*(1-q⁻¹) ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  have h' := (Real.log_le_log_iff (pow_pos hq k) hx).2 hb
  rw [Real.log_pow] at h'
  have hh := mul_le_mul_of_nonneg_left
    (show 1-q⁻¹ ≤ Real.log q by linarith) (show 0 ≤ (k:ℝ) by positivity)
  linarith

theorem shifted_norm_log_bounds :
    (9:ℝ)/10 ≤ Real.log (5/2) ∧
    (1:ℝ)/2 ≤ Real.log (5/3) ∧ Real.log 2 ≤ (3:ℝ)/4 := by
  have h1 := shifted_norm_log_lower_pow (30/29) (5/2) 27
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := shifted_norm_log_lower_pow (30/29) (5/3) 15
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := (Real.log_le_log_iff (by norm_num : (0:ℝ)<2)
    (pow_pos (by norm_num : (0:ℝ)<9/8) 6)).2
    (by norm_num : (2:ℝ) ≤ (9/8)^6)
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)
  norm_num at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem shifted_norm_tangent (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c+x/c-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

theorem shifted_norm_pointwise (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) :
    (4/5)*Real.log x+(3/5)*Real.log |x-1| ≤ x-7/5 := by
  obtain ⟨h1,h2,h3⟩ := shifted_norm_log_bounds
  by_cases h : x < 1
  · have ht1 := shifted_norm_tangent x (2/5) hx (by norm_num)
    have ht2 := shifted_norm_tangent (1-x) (3/5) (by linarith) (by norm_num)
    have he1 : Real.log (2/5:ℝ) = -Real.log (5/2) := by
      rw [show (2/5:ℝ) = (5/2:ℝ)⁻¹ by norm_num, Real.log_inv]
    have he2 : Real.log (3/5:ℝ) = -Real.log (5/3) := by
      rw [show (3/5:ℝ) = (5/3:ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [he1] at ht1
    rw [he2] at ht2
    rw [abs_of_neg (sub_neg.mpr h), show -(x-1) = 1-x by ring]
    linarith only [h1,h2,ht1,ht2]
  · have hh : 1 < x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    have ht1 := shifted_norm_tangent x 2 hx (by norm_num)
    have ht2 := Real.log_le_sub_one_of_pos (show 0 < x-1 by linarith)
    rw [abs_of_pos (sub_pos.mpr hh)]
    linarith only [h3,ht1,ht2]

theorem shifted_norm_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < x i) (hn : ∀ i ∈ S, x i ≠ 1)
    (h1 : 0 ≤ ∑ i ∈ S, Real.log (x i))
    (h2 : 0 ≤ ∑ i ∈ S, Real.log |x i-1|) :
    (7/5)*(S.card:ℝ) ≤ ∑ i ∈ S, x i := by
  classical
  have h := Finset.sum_le_sum (fun i hi => shifted_norm_pointwise (x i) (hp i hi) (hn i hi))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith

theorem shifted_norm_interpolation (a m r : ℝ) :
    (1-r)*(a-m)^2+r*(a-m-1)^2 = (a-m-r)^2+r*(1-r) := by ring

theorem shifted_norm_cost (r s E : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (h : (23/5-4*r*(1-r))*s ≤ E) :
    (18/5)*s ≤ E := by
  have hh := mul_nonneg (sq_nonneg (2*r-1)) hs
  nlinarith only [h,hh]

end Erdos552

#print axioms Erdos552.shifted_norm_log_bounds
#print axioms Erdos552.shifted_norm_pointwise
#print axioms Erdos552.shifted_norm_sum
#print axioms Erdos552.shifted_norm_interpolation
#print axioms Erdos552.shifted_norm_cost
