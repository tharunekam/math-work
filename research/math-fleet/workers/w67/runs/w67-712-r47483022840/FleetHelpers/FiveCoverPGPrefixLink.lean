import Mathlib

/-! Replacing old extras outside a terminal five-set cover prefix by
link pairs. No saturation hypothesis and no computational claim. -/
namespace FleetHelpers.FiveCoverPGPrefixLink

open Finset

theorem six_defect_budget {e p total : ℕ}
    (hcount : total = 46 + e + p) (hs : total ≤ 69)
    (hcap : 234 ≤ 18 * p + 4 * e) :
    e ≤ 12 ∧ e + p ≤ 23 := by
  omega

/-- The old triples in T already cover the old five-sets. This lemma
transfers the new-point rows to a link of no larger combined cost. -/
theorem replace_extras {α : Type*} [DecidableEq α]
    (rows T E P : Finset (Finset α))
    (pick : Finset α → Finset α) (hsub : T ⊆ E)
    (hp : ∀ p ∈ P, p.card = 2)
    (he : ∀ e ∈ E, (pick e).card = 2 ∧ pick e ⊆ e)
    (hrows : ∀ q ∈ rows, (∃ p ∈ P, p ⊆ q) ∨ (∃ e ∈ E, e ⊆ q)) :
    ∃ Q : Finset (Finset α), (∀ p ∈ Q, p.card = 2) ∧
      (∀ q ∈ rows, (∀ t ∈ T, ¬ t ⊆ q) → ∃ p ∈ Q, p ⊆ q) ∧
      Q.card + T.card ≤ P.card + E.card := by
  let Q := P ∪ (E \ T).image pick
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro p hm
    change p ∈ P ∪ (E \ T).image pick at hm
    rcases Finset.mem_union.mp hm with hP | hI
    · exact hp p hP
    · obtain ⟨e, hem, heq⟩ := Finset.mem_image.mp hI
      have hex : e ∈ E := (Finset.mem_sdiff.mp hem).1
      exact heq ▸ (he e hex).1
  · intro q hq hmiss
    rcases hrows q hq with h | h
    · obtain ⟨p, hm, hi⟩ := h
      exact ⟨p, Finset.mem_union.mpr (Or.inl hm), hi⟩
    · obtain ⟨e, hm, hi⟩ := h
      have hn : e ∉ T := fun ht => hmiss e ht hi
      exact ⟨pick e, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨e, Finset.mem_sdiff.mpr ⟨hm, hn⟩, rfl⟩)), (he e hm).2.trans hi⟩
  · change (P ∪ (E \ T).image pick).card + T.card ≤ P.card + E.card
    have hu := Finset.card_union_le P ((E \ T).image pick)
    have hi : ((E \ T).image pick).card ≤ (E \ T).card := Finset.card_image_le
    have hd := Finset.card_sdiff_of_subset hsub
    have ht := Finset.card_le_card hsub
    omega

/-- Finite prefix exclusion, conditional on the exact enumeration and
residual link lower bound. The prefix need not exhaust the extras. -/
theorem seventy_of_prefix_exclusion {α : Type*} [DecidableEq α]
    (rows E P : Finset (Finset α)) (total : ℕ)
    (pick : Finset α → Finset α)
    (hcount : total = 46 + E.card + P.card)
    (hcap : 234 ≤ 18 * P.card + 4 * E.card)
    (hp : ∀ p ∈ P, p.card = 2)
    (he : ∀ e ∈ E, (pick e).card = 2 ∧ pick e ⊆ e)
    (hrows : ∀ q ∈ rows, (∃ p ∈ P, p ⊆ q) ∨ (∃ e ∈ E, e ⊆ q))
    (hprefix : E.card ≤ 12 → ∃ T : Finset (Finset α), T ⊆ E ∧
      (∀ Q : Finset (Finset α), (∀ p ∈ Q, p.card = 2) →
        (∀ q ∈ rows, (∀ t ∈ T, ¬ t ⊆ q) → ∃ p ∈ Q, p ⊆ q) →
        24 ≤ Q.card + T.card)) :
    70 ≤ total := by
  by_contra h
  have hs : total ≤ 69 := by omega
  obtain ⟨hb, hc⟩ := six_defect_budget hcount hs hcap
  obtain ⟨T, hsub, hlow⟩ := hprefix hb
  obtain ⟨Q, hQ, hhit, hsize⟩ := replace_extras rows T E P pick hsub hp he hrows
  have hl := hlow Q hQ hhit
  omega

end FleetHelpers.FiveCoverPGPrefixLink
