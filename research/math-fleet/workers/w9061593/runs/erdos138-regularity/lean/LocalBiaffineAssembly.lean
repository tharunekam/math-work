import CubicInverseCore

namespace E138Regularity.Higher

/-- Two original column evaluations give the row on every retained site
where its difference from the common horizontal anchor is affine. -/
theorem original_row_two_anchor_interpolation {K : Type*} [Field K]
    (F g slope intercept : K → K) (x z z₁ z₂ : K)
    (distinct : z₂ ≠ z₁)
    (atSite : F z - g z = intercept x + slope x * z)
    (atFirst : F z₁ - g z₁ = intercept x + slope x * z₁)
    (atSecond : F z₂ - g z₂ = intercept x + slope x * z₂) :
    F z = g z + ((z₂ - z) * (F z₁ - g z₁) +
      (z - z₁) * (F z₂ - g z₂)) / (z₂ - z₁) := by
  rw [atFirst, atSecond]
  have identity : ((z₂ - z) * (intercept x + slope x * z₁) +
      (z - z₁) * (intercept x + slope x * z₂)) / (z₂ - z₁) =
      intercept x + slope x * z := by
    apply (div_eq_iff (sub_ne_zero.mpr distinct)).mpr
    ring
  rw [identity]
  linear_combination atSite

/-- The reconstructed model uses one bilinear polynomial at all original
marked inputs of the final box, including a non-product set of marks. -/
theorem local_biaffine_from_anchor_sections {K : Type*} [Field K]
    (D : K → K → Prop) (F : K → K → K)
    (z₁ z₂ g₀ g₁ u₀ u₁ v₀ v₁ : K)
    (atMarks : ∀ x z, D x z → F x z = (g₀ + g₁ * z) +
      ((z₂ - z) * (u₀ + u₁ * x) + (z - z₁) * (v₀ + v₁ * x)) / (z₂ - z₁)) :
    ∃ c₀₀ c₁₀ c₀₁ c₁₁ : K, ∀ x z, D x z →
      F x z = c₀₀ + c₁₀ * x + c₀₁ * z + c₁₁ * x * z := by
  refine ⟨g₀ + (z₂ * u₀ - z₁ * v₀) / (z₂ - z₁),
    (z₂ * u₁ - z₁ * v₁) / (z₂ - z₁),
    g₁ + (v₀ - u₀) / (z₂ - z₁), (v₁ - u₁) / (z₂ - z₁), ?_⟩
  intro x z hz
  rw [atMarks x z hz]
  ring

end E138Regularity.Higher
