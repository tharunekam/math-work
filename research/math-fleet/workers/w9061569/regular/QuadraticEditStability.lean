import Mathlib

namespace Erdos552

/-- Charge all added pairs to deleted incidences; scalar elimination of the excess additions. -/
theorem affine_all_additions_eliminate (e l b M : ℝ)
    (hl : 0 ≤ l) (he : l ≤ e) (hb : 0 ≤ b) (hM : 0 < M)
    (hcap : l ≤ 2 * M) (hpack : e^2 ≤ b * (3*e-2*l+M)) :
    l^2 ≤ b*(l+M) := by
  have hdiff : 0 ≤ e-l := sub_nonneg.mpr he
  have hsum : 0 ≤ l+M := by linarith
  have htwo : 0 ≤ 2*M-l := sub_nonneg.mpr hcap
  have hz : 0 < 3*e-2*l+M := by linarith
  have hpos : 0 ≤ (e-l)*(l*(2*M-l)+(e-l)*(l+M)) :=
    mul_nonneg hdiff (add_nonneg (mul_nonneg hl htwo) (mul_nonneg hdiff hsum))
  have hidentity : l^2*(3*e-2*l+M) ≤ (l+M)*e^2 := by nlinarith only [hpos]
  apply (mul_le_mul_right hz).mp
  calc
    l^2*(3*e-2*l+M) ≤ (l+M)*e^2 := hidentity
    _ ≤ (l+M)*(b*(3*e-2*l+M)) := mul_le_mul_of_nonneg_left hpack hsum
    _ = b*(l+M)*(3*e-2*l+M) := by ring

/-- Restore the repaired loops that lie in the heavy set. -/
theorem affine_repaired_loop_budget (l j b M : ℝ)
    (hl : 0 ≤ l) (hj : 0 ≤ j) (hb : 0 ≤ b) (hjb : j ≤ b)
    (hpack : l^2 ≤ b*(l+M)) :
    (l+j)^2 ≤ b*(3*(l+j)+M) := by
  have h1 := mul_le_mul_of_nonneg_left hjb l
  have h2 := mul_le_mul_of_nonneg_left hjb j
  have h3 := mul_nonneg hb hj
  nlinarith only [hpack, h1, h2, h3]

/-- The spectral heavy-set budget turns the packing bound into a quadratic edit bound. -/
theorem affine_quadratic_edit_endgame (m b k h t : ℝ)
    (hb : 0 ≤ b) (hm : m ≤ k) (hh : 0 ≤ h)
    (hpack : m^2 ≤ b*(3*m+k*h)) (hspectral : b*k ≤ 32*t) :
    m^2 ≤ 32*(h+3)*t := by
  have h1 : 3*m+k*h ≤ k*(h+3) := by nlinarith only [hm]
  have h2 : 0 ≤ h+3 := by linarith
  calc
    m^2 ≤ b*(3*m+k*h) := hpack
    _ ≤ b*(k*(h+3)) := mul_le_mul_of_nonneg_left h1 hb
    _ = (b*k)*(h+3) := by ring
    _ ≤ (32*t)*(h+3) := mul_le_mul_of_nonneg_right hspectral h2
    _ = 32*(h+3)*t := by ring

end Erdos552

#print axioms Erdos552.affine_all_additions_eliminate
#print axioms Erdos552.affine_repaired_loop_budget
#print axioms Erdos552.affine_quadratic_edit_endgame
