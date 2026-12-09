import Mathlib

namespace Erdos552

/-- Concurrency-weighted charging, including missing full-plane witnesses. -/
theorem projective_weighted_additions (e l b h lam : ℝ)
    (he : 0 ≤ e) (hl : 0 ≤ l) (hle : l ≤ e) (hb : 0 ≤ b)
    (hh : 1 ≤ h) (hlam : 0 ≤ lam)
    (hpack : e^2 ≤ b*((2*lam+1)*e+(h-1)*lam*l)) :
    l ≤ b*((h+1)*lam+1) := by
  have hcoef : 0 ≤ (h-1)*lam := mul_nonneg (by linarith) hlam
  have hsum : 0 ≤ (h+1)*lam+1 := by
    have hmul : 0 ≤ (h+1)*lam := mul_nonneg (by linarith) hlam
    linarith
  rcases eq_or_lt_of_le he with hzero | hpos
  · have hnon : 0 ≤ b*((h+1)*lam+1) := mul_nonneg hb hsum
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hle hcoef
    have h2 : (2*lam+1)*e+(h-1)*lam*l ≤ ((h+1)*lam+1)*e := by
      nlinarith only [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 hb
    have h4 : e*e ≤ (b*((h+1)*lam+1))*e := by
      calc
        e*e = e^2 := by ring
        _ ≤ b*((2*lam+1)*e+(h-1)*lam*l) := hpack
        _ ≤ b*(((h+1)*lam+1)*e) := h3
        _ = (b*((h+1)*lam+1))*e := by ring
    have h5 : e ≤ b*((h+1)*lam+1) := by
      by_contra! hbad
      exact (not_lt_of_ge h4) (mul_lt_mul_of_pos_right hbad hpos)
    exact hle.trans h5

/-- A linear partial-repair bound follows by restoring heavy loop vertices. -/
theorem projective_repaired_loop_budget (l j b h lam : ℝ)
    (hj : j ≤ b) (hl : l ≤ b*((h+1)*lam+1)) :
    l+j ≤ b*((h+1)*lam+2) := by
  nlinarith only [hl, hj]

/-- Combine the weighted packing and the heavy-set variance budget. -/
theorem projective_linear_edit_endgame (m b k h lam t : ℝ)
    (hk : 0 ≤ k) (hh : 1 ≤ h) (hlam : 0 ≤ lam)
    (hpack : m ≤ b*((h+1)*lam+2)) (hspec : b*k ≤ 32*t) :
    m*k ≤ 32*((h+1)*lam+2)*t := by
  have hB : 0 ≤ (h+1)*lam+2 := by
    have hmul : 0 ≤ (h+1)*lam := mul_nonneg (by linarith) hlam
    linarith
  calc
    m*k ≤ (b*((h+1)*lam+2))*k := mul_le_mul_of_nonneg_right hpack hk
    _ = (b*k)*((h+1)*lam+2) := by ring
    _ ≤ (32*t)*((h+1)*lam+2) := mul_le_mul_of_nonneg_right hspec hB
    _ = 32*((h+1)*lam+2)*t := by ring

end Erdos552

#print axioms Erdos552.projective_weighted_additions
#print axioms Erdos552.projective_repaired_loop_budget
#print axioms Erdos552.projective_linear_edit_endgame
