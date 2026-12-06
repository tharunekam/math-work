import Mathlib

/-! A certificate for residual old-five-set exclusions in the PG defect search.
A packing of rows with pairwise disjoint admissible-triple supports forces
at least one distinct extra per row. No computational completeness assumption. -/
namespace FleetHelpers.FiveCoverPGRowPacking

open Finset

theorem packing_lower {α : Type*} [DecidableEq α]
    (rows extras : Finset (Finset α))
    (hcover : ∀ q ∈ rows, ∃ t ∈ extras, t ⊆ q)
    (hpack : ∀ q ∈ rows, ∀ q' ∈ rows, ∀ t ∈ extras,
      t ⊆ q → t ⊆ q' → q = q') :
    rows.card ≤ extras.card := by
  classical
  let f : Finset α → Finset α := fun q =>
    if h : q ∈ rows then Classical.choose (hcover q h) else ∅
  have hf (q : Finset α) (hq : q ∈ rows) :
      f q ∈ extras ∧ f q ⊆ q := by
    simpa [f, hq] using Classical.choose_spec (hcover q hq)
  apply Finset.card_le_card_of_injOn f
  · intro q hq
    exact (hf q hq).1
  · intro q hq q' hq' heq
    exact hpack q hq q' hq' (f q) (hf q hq).1
      (hf q hq).2 (heq.symm ▸ (hf q' hq').2)

/-- An old-row packing of size thirteen excludes a 69-triple cover
with exactly six missing PG triples, using the previously established
cap-incidence inequality. -/
theorem seventy_of_six_defect_packing {α : Type*} [DecidableEq α]
    (rows extras links : Finset (Finset α)) (total : ℕ)
    (hcount : total = 46 + extras.card + links.card)
    (hcap : 234 ≤ 18 * links.card + 4 * extras.card)
    (hcover : ∀ q ∈ rows, ∃ t ∈ extras, t ⊆ q)
    (hpack : ∀ q ∈ rows, ∀ q' ∈ rows, ∀ t ∈ extras,
      t ⊆ q → t ⊆ q' → q = q')
    (hlarge : 13 ≤ rows.card) : 70 ≤ total := by
  have hp := packing_lower rows extras hcover hpack
  omega

end FleetHelpers.FiveCoverPGRowPacking
