import Mathlib

namespace Erdos77SparseCore

theorem positive_excess_projection
    (g s b a D tau C A V : ℝ)
    (hg : 0 < g) (hs : 0 ≤ s) (hb : 0 ≤ b) (hbg : b ≤ g)
    (ha : 0 ≤ a) (hClo : s * a ≤ C) (hChi : C ≤ s * D)
    (hV : V ≤ s * D + tau * s * (s - 1) - C^2 / g)
    (hproj : (A - b*C/g)^2 ≤ (b*(g-b)/g)*V)
    (hexcess : b*(s*D)/g ≤ A) :
    (A - b*(s*D)/g)^2 ≤
      (b*(g-b)/g)*(s*D + tau*s*(s-1) - (s*a)^2/g) := by
  have hsa : 0 ≤ s*a := mul_nonneg hs ha
  have hsum : 0 ≤ C+s*a := by linarith
  have hsq : (s*a)^2 ≤ C^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hClo) hsum]
  have hV' : V ≤ s*D + tau*s*(s-1) - (s*a)^2/g := by
    linarith [div_le_div_of_nonneg_right hsq hg.le]
  have hcent : b*C/g ≤ b*(s*D)/g :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hChi hb) hg.le
  have hsum' : 0 ≤ (A-b*C/g)+(A-b*(s*D)/g) := by linarith
  have hsq' : (A-b*(s*D)/g)^2 ≤ (A-b*C/g)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcent) hsum']
  exact hsq'.trans (hproj.trans (mul_le_mul_of_nonneg_left hV'
    (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hbg)) hg.le)))

theorem exterior_clique_transfer
    (n m a D T X Y : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (hXlo : m * max 0 (a-m+1) ≤ X)
    (hXhi : X ≤ m*(D-m+1))
    (hY : Y ≤ m*(m-1)*(T-m+2))
    (hcs : X^2 ≤ (n-m)*(X+Y)) :
    m*(max 0 (a-m+1))^2 ≤
      (n-m)*(D-m+1+(m-1)*(T-m+2)) := by
  have hlo : 0 ≤ m*max 0 (a-m+1) :=
    mul_nonneg hm.le (le_max_left 0 (a-m+1))
  have hsum : 0 ≤ X + m*max 0 (a-m+1) := by linarith
  have hsq : (m*max 0 (a-m+1))^2 ≤ X^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hXlo) hsum]
  have hchain : m*(m*(max 0 (a-m+1))^2) ≤
      m*((n-m)*(D-m+1+(m-1)*(T-m+2))) := calc
    _ = (m*max 0 (a-m+1))^2 := by ring
    _ ≤ X^2 := hsq
    _ ≤ (n-m)*(X+Y) := hcs
    _ ≤ (n-m)*(m*(D-m+1)+m*(m-1)*(T-m+2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hXhi hY) (sub_nonneg.mpr hmn)
    _ = _ := by ring
  by_contra! h
  have hp := mul_pos hm (sub_pos.mpr h)
  nlinarith only [hp, hchain]

#print axioms positive_excess_projection
#print axioms exterior_clique_transfer

end Erdos77SparseCore
