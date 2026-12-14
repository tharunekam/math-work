import Mathlib

namespace Erdos552

theorem triangle_binary_weight_budget (p r alpha z R B b d : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ R)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ R)
    (hz : |z| ≤ B) (hd : 0 ≤ d)
    (h : |2*d*p-d+(4*p-1)*r-2*p*alpha+2*z| ≤ b) :
    d * |2*p-1| ≤ b+5*R+2*B := by
  have hrl : -R ≤ (4*p-1)*r := by
    nlinarith [mul_nonneg hp0 hr0]
  have hru : (4*p-1)*r ≤ 3*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hr0]
  have hal : 0 ≤ 2*p*alpha := by positivity
  have hau : 2*p*alpha ≤ 2*R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) ha0]
  obtain ⟨hzl,hzu⟩ := abs_le.mp hz
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hraw : |2*d*p-d| ≤ b+5*R+2*B :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [show 2*d*p-d = d*(2*p-1) by ring, abs_mul, abs_of_nonneg hd] at hraw
  exact hraw

theorem triangle_binary_weight_gap (p delta : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdelta : 0 ≤ delta)
    (h : p * |2*p-1| ≤ delta) :
    p ≤ 2*delta ∨ (1/2-2*delta ≤ p ∧ p ≤ 1/2+delta) := by
  by_cases hlow : p ≤ 1/4
  · left
    rw [abs_of_nonpos (by linarith : 2*p-1 ≤ 0)] at h
    nlinarith [mul_nonneg hp0 (show 0 ≤ 1/2-2*p by linarith)]
  · right
    by_cases hmid : p ≤ 1/2
    · rw [abs_of_nonpos (by linarith : 2*p-1 ≤ 0)] at h
      constructor
      · nlinarith [mul_nonneg (show 0 ≤ p-1/4 by linarith) (show 0 ≤ 1-2*p by linarith)]
      · linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2*p-1)] at h
      constructor
      · linarith
      · nlinarith [mul_nonneg (show 0 ≤ p-1/2 by linarith) (show 0 ≤ 2*p-1 by linarith)]

theorem triangle_binary_small_addition (p q r delta : ℝ)
    (hd : delta ≤ 1/16) (hp : p ≤ 2*delta) (hq : q ≤ 2*delta)
    (hr : r ≤ p+q)
    (hgap : r ≤ 2*delta ∨ (1/2-2*delta ≤ r ∧ r ≤ 1/2+delta)) :
    r ≤ 2*delta := by
  rcases hgap with h | h
  · exact h
  · linarith [h.1]

theorem triangle_support_mean (u m : ℝ) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (h : m^2 ≤ u-1+m) : m ≤ Real.sqrt u+1/2 := by
  have hs := Real.sq_sqrt hu
  have hs0 := Real.sqrt_nonneg u
  by_contra! hbad
  have hh : 0 < (m-Real.sqrt u-1/2)*(m+Real.sqrt u-1/2) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem triangle_support_debit (u m d total : ℝ) (hu : 0 ≤ u)
    (hm : m ≤ Real.sqrt u+1/2) (h : u*(d-2*m) ≤ total) :
    u*(d-2*Real.sqrt u-1) ≤ total := by
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hu) h

#print axioms Erdos552.triangle_binary_weight_budget
#print axioms Erdos552.triangle_binary_weight_gap
#print axioms Erdos552.triangle_binary_small_addition
#print axioms Erdos552.triangle_support_mean
#print axioms Erdos552.triangle_support_debit

end Erdos552
