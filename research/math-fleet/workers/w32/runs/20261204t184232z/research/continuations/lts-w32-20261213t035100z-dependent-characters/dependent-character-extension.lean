import Mathlib

namespace Fleet661.DependentCharacters

/-- A rank-two minor of a difference of two rank-one outer products. -/
theorem outer_sub_minor {R : Type*} [CommRing R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) :
    (x₁*y₁-u₁*v₁)*(x₂*y₂-u₂*v₂) -
      (x₁*y₂-u₁*v₂)*(x₂*y₁-u₂*v₁) =
      -((x₁*u₂-x₂*u₁)*(y₁*v₂-y₂*v₁)) := by
  ring

/-- Independent pairs on both sides give a nonzero minor. -/
theorem outer_sub_minor_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R)
    (hx : x₁*u₂-x₂*u₁ ≠ 0) (hy : y₁*v₂-y₂*v₁ ≠ 0) :
    (x₁*y₁-u₁*v₁)*(x₂*y₂-u₂*v₂) -
      (x₁*y₂-u₁*v₂)*(x₂*y₁-u₂*v₁) ≠ 0 := by
  rw [outer_sub_minor]
  exact neg_ne_zero.mpr (mul_ne_zero hx hy)

/-- At an extreme signed coefficient, the midpoint equation locks both words. -/
theorem signed_extreme_midpoint (a b c : ℤ)
    (ha : a = 1 ∨ a = -1)
    (hb₁ : -1 ≤ b) (hb₂ : b ≤ 1)
    (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1)
    (h : b+c = 2*a) : b = a ∧ c = a := by
  rcases ha with ha | ha <;> omega

/-- The nonconstant local ratio at (1-X) versus X. -/
theorem local_ratio_not_constant (c : ℚ) :
    ¬ (∀ t : ℚ, 5-2*t = c*(2-t)) := by
  intro h
  have h0 := h 0
  have h1 := h 1
  norm_num at h0 h1
  linarith

end Fleet661.DependentCharacters

#print axioms Fleet661.DependentCharacters.outer_sub_minor
#print axioms Fleet661.DependentCharacters.outer_sub_minor_ne_zero
#print axioms Fleet661.DependentCharacters.signed_extreme_midpoint
#print axioms Fleet661.DependentCharacters.local_ratio_not_constant
