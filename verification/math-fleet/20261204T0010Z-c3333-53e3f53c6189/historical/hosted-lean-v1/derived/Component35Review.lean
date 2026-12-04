import Mathlib

/-!
A generic geometric implication for the retained small-component cuts.

This module supplies no catalog completeness, packing-to-CNF map, concrete
component validation, or full-target theorem. The component closure and the
catalog membership hypotheses remain explicit. It is prepared for a genuine
Lean run; no kernel acceptance is asserted by its source alone.
-/

namespace Packing35.ComponentReview

variable {α : Type*} [DecidableEq α]

/-- A closed region smaller than one tile cannot meet any tile of the packing. -/
theorem uncovered_of_closed_small
    (region : Finset α) (packing : Finset (Finset α)) (tileSize : ℕ)
    (sizes : ∀ tile ∈ packing, tile.card = tileSize)
    (small : region.card < tileSize)
    (closed : ∀ tile ∈ packing, ∀ cell ∈ region, cell ∈ tile → tile ⊆ region) :
    ∀ cell ∈ region, ∀ tile ∈ packing, cell ∉ tile := by
  intro cell hc tile ht hct
  have bound := Finset.card_le_card (closed tile ht cell hc hct)
  rw [sizes tile ht] at bound
  exact (Nat.not_le_of_lt small) bound

/-- The cells of such a region must all appear in the hole set. -/
theorem subset_holes_of_closed_small
    (region holes : Finset α) (packing : Finset (Finset α)) (tileSize : ℕ)
    (sizes : ∀ tile ∈ packing, tile.card = tileSize)
    (small : region.card < tileSize)
    (closed : ∀ tile ∈ packing, ∀ cell ∈ region, cell ∈ tile → tile ⊆ region)
    (covered_or_hole : ∀ cell ∈ region, cell ∈ holes ∨ ∃ tile ∈ packing, cell ∈ tile) :
    region ⊆ holes := by
  intro cell hc
  rcases covered_or_hole cell hc with hole | ⟨tile, ht, hct⟩
  · exact hole
  · exact False.elim
      (uncovered_of_closed_small region packing tileSize sizes small closed cell hc tile ht hct)

/-- A catalog which excludes that hole set yields a contradiction. -/
theorem impossible_of_catalog_separator
    (region holes : Finset α) (packing : Finset (Finset α)) (catalog : Finset (Finset α))
    (sizes : ∀ tile ∈ packing, tile.card = 5)
    (small : region.card < 5)
    (closed : ∀ tile ∈ packing, ∀ cell ∈ region, cell ∈ tile → tile ⊆ region)
    (covered_or_hole : ∀ cell ∈ region, cell ∈ holes ∨ ∃ tile ∈ packing, cell ∈ tile)
    (catalog_membership : holes ∈ catalog)
    (separator : ∀ pattern ∈ catalog, ¬ region ⊆ pattern) : False := by
  apply separator holes catalog_membership
  exact subset_holes_of_closed_small region holes packing 5 sizes small closed covered_or_hole

#print axioms uncovered_of_closed_small
#print axioms subset_holes_of_closed_small
#print axioms impossible_of_catalog_separator

end Packing35.ComponentReview
