import Mathlib

namespace Erdos552

theorem balanced_transport_variance_point (x y m : ℝ) :
    2*m*(x+y)-m^2-(x-y)^2 ≤ 4*x*y := by
  nlinarith [sq_nonneg (x+y-m)]

theorem balanced_transport_variance_sum {ι : Type*} (s : Finset ι)
    (x y : ι → ℝ) (m : ℝ) :
    (∑ i ∈ s, (2*m*(x i+y i)-m^2-(x i-y i)^2)) ≤
      ∑ i ∈ s, 4*x i*y i := by
  exact Finset.sum_le_sum fun i _ => balanced_transport_variance_point (x i) (y i) m

theorem balanced_transport_min_split (u v b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b+c)*min u v ≤ b*u+c*v := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left u v) hb
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right u v) hc
  linarith [add_mul b c (min u v)]

theorem balanced_transport_min_product (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    u*v+(u*(1-u))*(v*(1-v)) ≤ min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    have h₁ : 0 ≤ u*(1-v) := mul_nonneg hu (sub_nonneg.mpr hv')
    have h₂ : v*(1-u) ≤ 1 := by nlinarith [mul_nonneg hu hv]
    have h₃ := mul_nonneg h₁ (sub_nonneg.mpr h₂)
    nlinarith only [h₃]
  · rw [min_eq_right h]
    have h₁ : 0 ≤ v*(1-u) := mul_nonneg hv (sub_nonneg.mpr hu')
    have h₂ : u*(1-v) ≤ 1 := by nlinarith [mul_nonneg hu hv]
    have h₃ := mul_nonneg h₁ (sub_nonneg.mpr h₂)
    nlinarith only [h₃]

theorem balanced_transport_contact_gap (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/5) :
    1/100 ≤ (1/2-a)^2-(a-a^2)/2 := by
  have h := mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 4/5-a by linarith)
  nlinarith only [h]

theorem balanced_transport_contact_excluded (a v w k : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/5) (hv : v = (a-a^2)/2)
    (hw : (1/2-a)^2-v ≤ 4*w)
    (hk : k ≤ 1+v-a-2*w) :
    k ≤ 1+v-a-1/200 := by
  have h := balanced_transport_contact_gap a ha ha'
  rw [← hv] at h
  linarith

theorem balanced_transport_rational_separation :
    let a : ℝ := 7/40
    let v := (a-a^2)/2
    let w := ((1/2-a)^2-v)/4
    (89/100 : ℝ) ≤ 1+v-a ∧
    (89/100 : ℝ) ≤ 3/4+2*v ∧
    1+v-a-2*w < (89/100 : ℝ) := by
  norm_num

end Erdos552

#print axioms Erdos552.balanced_transport_variance_point
#print axioms Erdos552.balanced_transport_variance_sum
#print axioms Erdos552.balanced_transport_min_split
#print axioms Erdos552.balanced_transport_min_product
#print axioms Erdos552.balanced_transport_contact_gap
#print axioms Erdos552.balanced_transport_contact_excluded
#print axioms Erdos552.balanced_transport_rational_separation
