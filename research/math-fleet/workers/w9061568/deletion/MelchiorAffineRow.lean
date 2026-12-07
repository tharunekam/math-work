import MelchiorScaling

namespace MelchiorAffineRow
open Lean Grind MelchiorScaling

/-! An affine line has a nonzero normal vector. The equation of that line
forces the usual affine determinant of any three of its points to vanish. -/
theorem det_zero_of_line [Field K] (a b c x₀ y₀ x₁ y₁ x₂ y₂ : K)
    (proper : a ≠ 0 ∨ b ≠ 0)
    (h₀ : a*x₀ + b*y₀ = c) (h₁ : a*x₁ + b*y₁ = c)
    (h₂ : a*x₂ + b*y₂ = c) :
    affineDet x₀ y₀ x₁ y₁ x₂ y₂ = 0 := by
  unfold affineDet
  have hΔ₁ : a*(x₁-x₀) + b*(y₁-y₀) = 0 := by grind
  have hΔ₂ : a*(x₂-x₀) + b*(y₂-y₀) = 0 := by grind
  cases proper with
  | inl ha =>
    have hi := Field.inv_mul_cancel ha
    have g₁ := congrArg (fun z : K => z*(y₂-y₀)) hΔ₁
    have g₂ := congrArg (fun z : K => z*(y₁-y₀)) hΔ₂
    have hdet : a*((x₁-x₀)*(y₂-y₀) - (x₂-x₀)*(y₁-y₀)) = 0 := by grind
    have hh := congrArg (fun z : K => a⁻¹*z) hdet
    grind
  | inr hb =>
    have hi := Field.inv_mul_cancel hb
    have g₁ := congrArg (fun z : K => z*(x₂-x₀)) hΔ₁
    have g₂ := congrArg (fun z : K => z*(x₁-x₀)) hΔ₂
    have hdet : b*((x₁-x₀)*(y₂-y₀) - (x₂-x₀)*(y₁-y₀)) = 0 := by grind
    have hh := congrArg (fun z : K => b⁻¹*z) hdet
    grind

end MelchiorAffineRow
