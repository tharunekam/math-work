import Mathlib

namespace Erdos552

theorem balanced_central_ranges (a v k : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hv : 2*v ≤ a-a^2)
    (h₁ : k ≤ 1+v-a) (h₂ : k ≤ 3/4+2*v)
    (hk : 2239/2500 ≤ k) :
    22/125 ≤ a ∧ a ≤ 89/500 ∧ v ≤ 183/2500 := by
  have hlo : 22/125 ≤ a := by
    by_contra! h
    have hm := mul_nonneg (show 0 ≤ 22/125-a by linarith)
      (show 0 ≤ 1-22/125-a by linarith)
    nlinarith
  have hhi : a ≤ 89/500 := by
    by_contra! h
    have hm := mul_nonneg (show 0 ≤ a-89/500 by linarith)
      (show 0 ≤ 1+a+89/500 by linarith)
    nlinarith
  have hvhi : v ≤ 183/2500 := by
    have hm := mul_nonneg (show 0 ≤ 89/500-a by linarith)
      (show 0 ≤ 1-89/500-a by linarith)
    nlinarith
  exact ⟨hlo,hhi,hvhi⟩

theorem balanced_central_slack (a v k : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (h₁ : k ≤ 1+v-a) (h₂ : k ≤ 3/4+2*v)
    (hk : 2239/2500 ≤ k) :
    a-a^2-2*v ≤ 201/1000000 := by
  by_cases h : a ≤ 443/2500
  · have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1-443/2500-a by linarith)
    nlinarith
  · have hm := mul_nonneg (show 0 ≤ a-443/2500 by linarith)
      (show 0 ≤ 1+a+443/2500 by linarith)
    nlinarith

theorem balanced_central_small_defect (a s l h : ℝ)
    (ha : 22/125 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 201/1000000)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (h_sum : l+h = 2*(a^2+s)) (h_prod : l*h ≤ s) :
    min l h ≤ 13/2000 := by
  have ha2 : (22/125 : ℝ)^2 ≤ a^2 := by
    have hm := mul_nonneg (show 0 ≤ a-22/125 by linarith)
      (show 0 ≤ a+22/125 by linarith)
    nlinarith only [hm]
  rcases le_total l h with hle | hle
  · rw [min_eq_left hle]
    have hh2 : (22/125 : ℝ)^2 ≤ h := by linarith
    have hm := mul_le_mul_of_nonneg_left hh2 hl
    linarith
  · rw [min_eq_right hle]
    have hl2 : (22/125 : ℝ)^2 ≤ l := by linarith
    have hm := mul_le_mul_of_nonneg_left hl2 hh
    linarith [mul_comm h l]

theorem balanced_central_covariance (a s l loss j : ℝ)
    (ha : 22/125 ≤ a) (ha' : a ≤ 89/500)
    (hs : s ≤ 201/1000000) (hl : l ≤ 13/2000)
    (hloss : 0 ≤ loss) (hcap : 2*(1/4-a)*loss ≤ s)
    (hj : a/2-l-loss ≤ j) :
    2/25 ≤ j := by
  have hm := mul_nonneg (show 0 ≤ 89/500-a by linarith) hloss
  have hb : loss ≤ 7/5000 := by nlinarith
  linarith

theorem balanced_central_transport_polynomial (v j w k : ℝ)
    (hw : (1/2-2*j)^2-v ≤ 4*w)
    (hk : k ≤ 1+v-2*j-2*w) :
    k ≤ 7/8+3*v/2-j-2*j^2 := by
  nlinarith

theorem balanced_central_final (v j w k : ℝ)
    (hv : v ≤ 183/2500) (hj : 2/25 ≤ j)
    (hw : (1/2-2*j)^2-v ≤ 4*w)
    (hk : k ≤ 1+v-2*j-2*w) :
    k ≤ 223/250 := by
  have hp := balanced_central_transport_polynomial v j w k hw hk
  have hm := mul_nonneg (show 0 ≤ j-2/25 by linarith)
    (show 0 ≤ j+2/25 by linarith)
  nlinarith

end Erdos552

#print axioms Erdos552.balanced_central_ranges
#print axioms Erdos552.balanced_central_slack
#print axioms Erdos552.balanced_central_small_defect
#print axioms Erdos552.balanced_central_covariance
#print axioms Erdos552.balanced_central_transport_polynomial
#print axioms Erdos552.balanced_central_final
