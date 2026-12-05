import Mathlib.Tactic

/-! Quantitative propagation of row error when inserting a full padding digit
between the two coordinates of a prime-field additive mask. -/

namespace Erdos66Padding

/-- Each pair in the row without an outer carry loses one padding choice
if its original low coordinates carried. The adjacent row gains the choice. -/
theorem carry_weight_bounds (a b r₀ r₁ c₀ c₁ μ δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : |r₀ - μ| ≤ δ) (h₁ : |r₁ - μ| ≤ δ)
    (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ r₀) (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ r₁) :
    |(a*r₀ + b*r₁ - c₀ + c₁) - (a+b)*μ| ≤ (a+b)*δ + μ + δ := by
  obtain ⟨hl₀, hu₀⟩ := abs_le.mp h₀
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp h₁
  obtain ⟨hc₀l, hc₀u⟩ := hc₀
  obtain ⟨hc₁l, hc₁u⟩ := hc₁
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl₀ ha, mul_le_mul_of_nonneg_left hl₁ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hu₀ ha, mul_le_mul_of_nonneg_left hu₁ hb]

end Erdos66Padding

#print axioms Erdos66Padding.carry_weight_bounds
