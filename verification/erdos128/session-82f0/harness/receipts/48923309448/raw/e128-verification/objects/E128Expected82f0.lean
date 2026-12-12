import E128Session82f0.Compact.FastResidualTiny

/- Independent generic checker contract. No concrete Leaf3 or full donor
certificate is imported. The toy oracle is not a valid half mixture. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact

theorem exact_type (r : ℕ) (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (h : FastResidual.checkLeafFast s g d = true) : CheckLeaf s g d := by
  exact FastResidual.checkLeafFast_sound s g d h

/-- The new list computation is bound to the original integer coefficients,
including all product, square and half terms and all three scale factors. -/
theorem residual_exact_type (r : ℕ) (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (i j : Fin 13) :
    FastResidual.entry (FastResidual.compute s g d) i.val j.val =
      3200 * (d.den : ℤ) -
        25 * (∑ t, ((d.products t).weight : ℤ) *
          symProd (facet s (d.products t).left) (facet s (d.products t).right) i j) -
        40000 * (∑ t, ((d.squares t).weight : ℤ) *
          symProd (d.squares t).normal (d.squares t).normal i j) -
        40000 * (∑ t, ((d.halves t).weight : ℤ) * energy2 g (d.halves t).half i j) := by
  exact FastResidual.compute_entry s g d i j

theorem tiny_exact_type : ∀ i j : Fin 13,
    FastResidual.entry
      (FastResidual.compute FastResidual.toySystem FastResidual.toyGraph FastResidual.toyLeaf)
      i.val j.val =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -36800
      else if i = 2 ∧ j = 2 then -76800 else 3200 := by
  exact FastResidual.tiny_residual_oracle

end E128Expected82f0
