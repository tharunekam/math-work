import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RamseyWalshPartition

/-- The four-part branch after merging pairs of total mass at most s. -/
theorem four_part_moment (s S m : ℝ) (lo : 2/5 ≤ s) (hi : s ≤ 1/2)
    (hS : S ≤ m) (hm : m ≤ 1-3*s/2) : S ≤ 2*s-5*s^2/2 := by
  have h := mul_nonneg (show 0 ≤ 5*s-2 by linarith) (show 0 ≤ 1-s by linarith)
  nlinarith

/-- The three-part case in which no pair is at the upper deficiency cap. -/
theorem three_part_moment (s x y z : ℝ) (lo : 2/5 ≤ s) (hi : s ≤ 1/2)
    (sum : x+y+z=1) (xy : y ≤ x) (yz : z ≤ y) (range : x-z ≤ s) :
    x^2+y^2+z^2 ≤ 2*s-2*s^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr yz)
  have h₂ := mul_nonneg (sub_nonneg.mpr range) (show 0 ≤ s+(x-z) by linarith)
  have h₃ := mul_nonneg (show 0 ≤ 4*s-1 by linarith) (show 0 ≤ 1-2*s by linarith)
  have h₄ : (x+y+z)^2=1 := by rw [sum]; norm_num
  nlinarith

/-- Both lower-end pairs use the upper deficiency cap. -/
theorem two_capped_losses (s x y z : ℝ) (lo : 2/5 ≤ s) (sum : x+y+z=1)
    (hz : 0 ≤ z) :
    (x+y-s)^2+4*z*(x-s)+4*z*(y-s) ≤ (1-s)^2 := by
  have h := mul_nonpos_of_nonneg_of_nonpos hz (show 2-6*s-3*z ≤ 0 by linarith)
  rw [show x+y=1-z by linarith]
  have hx : x = 1-y-z := by linarith
  rw [hx] at *
  nlinarith

/-- Only the first/last pair needs the cap. -/
theorem one_capped_loss (s x y z : ℝ) (lo : 2/5 ≤ s) (sum : x+y+z=1)
    (hz : 0 ≤ z) (hu : 0 ≤ y+z-s) (hu' : y+z-s ≤ 2*z) (hz' : z ≤ 1-2*s) :
    (x+y-s)^2+4*z*(x-s)+(y+z-s)^2 ≤ (1-s)^2 := by
  have a := mul_nonpos_of_nonneg_of_nonpos hz (show 2-6*s+z ≤ 0 by linarith)
  have b := mul_nonpos_of_nonneg_of_nonpos hu (show (y+z-s)-4*z ≤ 0 by linarith)
  rw [show x = 1-y-z by linarith]
  nlinarith

/-- Exact algebraic margin needed by the first moment; equality at the root
of s²+2s=1 is the boundary of this inequality. -/
theorem exponent_gap (s : ℝ) :
    s < 1/2-(1-s)^2/4 ↔ s^2+2*s<1 := by
  constructor <;> intro h <;> nlinarith

end RamseyWalshPartition

#print axioms RamseyWalshPartition.four_part_moment
#print axioms RamseyWalshPartition.three_part_moment
#print axioms RamseyWalshPartition.two_capped_losses
#print axioms RamseyWalshPartition.one_capped_loss
#print axioms RamseyWalshPartition.exponent_gap
