import FleetHelpers.PhysicalSingletonCount

/-! Reciprocal pool alignment with arbitrary singleton tails.
These abstract cardinal comparisons are a step toward the exact
physical count in aligned-pools-tails.md. Official compilation pending. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset

variable {Q : Type*} [DecidableEq Q]

/-- The aligned two-pool blocking pattern is no larger than the crossed
pattern, including a common third-source label set. -/
theorem reciprocal_pool_uncrossing (A B C : Finset Q) :
    (A ∪ B).card + C.card ≤ (A ∪ C).card + (B ∪ C).card := by
  have hu : A ∪ B ⊆ (A ∪ C) ∪ (B ∪ C) := by
    intro x hx
    rcases mem_union.mp hx with ha | hb
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ha)))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hb)))
  have hi : C ⊆ (A ∪ C) ∩ (B ∪ C) := by
    intro x hx
    exact mem_inter.mpr ⟨mem_union.mpr (Or.inr hx), mem_union.mpr (Or.inr hx)⟩
  have h₁ := card_le_card hu
  have h₂ := card_le_card hi
  have h₃ := card_union_add_card_inter (A ∪ C) (B ∪ C)
  omega

omit [DecidableEq Q] in
/-- A common available-type roster can be enlarged without losing
any fixed-size singleton-tail choice. -/
theorem tail_choices_mono (S T : Finset Q) (h : S ⊆ T) (b : ℕ) :
    (S.powersetCard b).card ≤ (T.powersetCard b).card := by
  apply card_le_card
  intro U hU
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hU
  exact mem_powersetCard.mpr ⟨hsub.trans h, hc⟩

end FleetHelpers.PhysicalMultiplicityLink
