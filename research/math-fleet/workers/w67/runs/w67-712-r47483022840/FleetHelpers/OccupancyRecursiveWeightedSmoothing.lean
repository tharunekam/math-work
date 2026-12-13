import Mathlib

namespace FleetHelpers.OccupancyRecursiveWeightedSmoothing

theorem secant_cross (A B D z₁ z₂ h₁ m : ℝ) :
    (A+B*z₂)*(D+h₁)-(A+B*z₁)*(D+h₁+(z₂-z₁)*m) =
      (z₂-z₁)*(B*D-A*m+B*(h₁-z₁*m)) := by
  ring

theorem secant_strict (A B D z₁ z₂ h₁ m : ℝ)
    (hz : z₁ < z₂) (hB : 0 ≤ B) (hcore : A*m < B*D)
    (hh : z₁*m ≤ h₁) :
    (A+B*z₁)*(D+h₁+(z₂-z₁)*m) < (A+B*z₂)*(D+h₁) := by
  have hp : 0 < z₂-z₁ := sub_pos.mpr hz
  have hq : 0 ≤ B*(h₁-z₁*m) := mul_nonneg hB (sub_nonneg.mpr hh)
  have hs : 0 < B*D-A*m+B*(h₁-z₁*m) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hcore) hq
  have ht := mul_pos hp hs
  rw [← secant_cross] at ht
  exact sub_pos.mp ht

theorem core_factor (r s t u B : ℝ) :
    B*u*(r*s*t+r*(r-1)/2*t^2) -
      B*u*t*(t+r*s)/(r-1) =
    B*u*t*((r*(r-2)*s)+(r*(r-1)^2/2-1)*t)/(r-1) ∨ r = 1 := by
  by_cases hr : r = 1
  · exact Or.inr hr
  · left
    have hn : r-1 ≠ 0 := sub_ne_zero.mpr hr
    field_simp [hn]
    <;> ring

end FleetHelpers.OccupancyRecursiveWeightedSmoothing
