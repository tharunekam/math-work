import Mathlib

namespace Erdos552

theorem tilted_joint_gap (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    41209/390625 ≤ 11*s^2/8-3*s^4/8-max 0 (25*s/18-7/18)+|25*s/18-7/18| := by
  by_cases h : s ≤ 7/25
  · rw [max_eq_left (show 25*s/18-7/18 ≤ 0 by linarith),
        abs_of_nonpos (show 25*s/18-7/18 ≤ 0 by linarith)]
    have ha := mul_nonneg (show 0 ≤ s+7/25 by linarith)
      (show 0 ≤ s^2+(7/25)^2 by positivity)
    have hb : 0 ≤ 25/18-(s+7/25)*(11/8-3/8*(s^2+(7/25)^2)) := by
      nlinarith only [ha,h]
    have hc := mul_nonneg (show 0 ≤ 7/25-s by linarith) hb
    nlinarith only [hc]
  · rw [max_eq_right (show 0 ≤ 25*s/18-7/18 by linarith),
        abs_of_nonneg (show 0 ≤ 25*s/18-7/18 by linarith)]
    have hs2 : s^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by linarith)]
    have ha := mul_nonneg (show 0 ≤ s-7/25 by linarith) (show 0 ≤ s+7/25 by linarith)
    have hb : 0 ≤ 11/8-3/8*(s^2+(7/25)^2) := by linarith
    have hc := mul_nonneg (show 0 ≤ s^2-(7/25)^2 by nlinarith only [ha]) hb
    nlinarith only [hc]

theorem tilted_joint_error (m delta w e : ℝ) (hd : 0 ≤ delta) (he : 0 ≤ e)
    (heu : e ≤ 1) (h : m ≤ delta+w) :
    m*e ≤ delta+w*e := by
  have h1 := mul_le_mul_of_nonneg_right h he
  have h2 := mul_le_mul_of_nonneg_left heu hd
  nlinarith only [h1,h2]

theorem tilted_joint_budget (s v : ℝ) (h : s+v ≤ 9/12500) :
    (s+v)/(41209/390625) ≤ 1125/164836 := by
  linarith

theorem tilted_joint_middle (t : ℝ) (h : 1/4 ≤ t) (hu : t ≤ 3/4) :
    3/16 ≤ t*(1-t) := by
  nlinarith [mul_nonneg (show 0 ≤ t-1/4 by linarith) (show 0 ≤ 3/4-t by linarith)]

theorem tilted_joint_low_high (t : ℝ) (h : 0 ≤ t) (hu : t ≤ 1) :
    (t ≤ 3/4 → t ≤ 4*t*(1-t)) ∧
    (1/4 ≤ t → 1-t ≤ 4*t*(1-t)) := by
  constructor
  · intro ht
    nlinarith [mul_nonneg h (show 0 ≤ 3-4*t by linarith)]
  · intro ht
    nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 4*t-1 by linarith)]

end Erdos552

#print axioms Erdos552.tilted_joint_gap
#print axioms Erdos552.tilted_joint_error
#print axioms Erdos552.tilted_joint_budget
#print axioms Erdos552.tilted_joint_middle
#print axioms Erdos552.tilted_joint_low_high
