import Mathlib

namespace FleetHelpers.ThreeMarkDiagonal

theorem seven_weight_identity (x₁ x₂ x₃ y₁ y₂ y₃ z s d a i : ℝ)
    (hs : s = x₁ + x₂ + x₃) (hd : d = y₁ + y₂ + y₃)
    (ha : a = s + d + z) (hi : i = s + 2*d + 3*z) :
    168 * (x₁^2+x₂^2+x₃^2+y₁^2+y₂^2+y₃^2+z^2) =
      24*a^2 + (12*a-7*i)^2 + 7*(s-2*d+3*z)^2 +
      56*((x₁-x₂)^2+(x₁-x₃)^2+(x₂-x₃)^2+
           (y₁-y₂)^2+(y₁-y₃)^2+(y₂-y₃)^2) := by
  subst a
  subst i
  subst s
  subst d
  ring

theorem seven_weight_lower (x₁ x₂ x₃ y₁ y₂ y₃ z s d a i : ℝ)
    (hs : s = x₁ + x₂ + x₃) (hd : d = y₁ + y₂ + y₃)
    (ha : a = s + d + z) (hi : i = s + 2*d + 3*z) :
    24*a^2 + (12*a-7*i)^2 ≤ 168 * (x₁^2+x₂^2+x₃^2+y₁^2+y₂^2+y₃^2+z^2) := by
  have he := seven_weight_identity x₁ x₂ x₃ y₁ y₂ y₃ z s d a i hs hd ha hi
  nlinarith only [he, sq_nonneg (s-2*d+3*z), sq_nonneg (x₁-x₂),
    sq_nonneg (x₁-x₃), sq_nonneg (x₂-x₃), sq_nonneg (y₁-y₂),
    sq_nonneg (y₁-y₃), sq_nonneg (y₂-y₃)]

theorem positive_part_lower (a b : ℝ) (hab : a ≤ b) : (max a 0)^2 ≤ b^2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (ha.trans hab) ha)]
  · rw [max_eq_right (le_of_not_ge ha)]
    simpa using sq_nonneg b

end FleetHelpers.ThreeMarkDiagonal
