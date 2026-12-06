import Mathlib

namespace FleetHelpers.FiveCoverPGNineDefect

/-- Transfer the nine-defect joint cap obstruction to the old-extra budget.
The finite geometric exclusion and the preceding budget are explicit premises. -/
theorem nine_budget {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total + 9 = 52 + extras.card + links.card)
    (hsmall : total ≤ 69)
    (hprevious : extras.card ≤ 15)
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))
    (hjoint : links.card ≤ 11 → extras.card ≤ 15 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))) :
    extras.card ≤ 14 := by
  by_contra hn
  have hl : links.card ≤ 11 := by omega
  exact hjoint hl hprevious hcover

end FleetHelpers.FiveCoverPGNineDefect
