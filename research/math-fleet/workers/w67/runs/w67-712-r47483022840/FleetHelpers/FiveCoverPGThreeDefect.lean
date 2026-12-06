import Mathlib

/-! Three-defect PG(2,3) obstruction. The residual finite enumeration and
cap transversal lower bound are explicit hypotheses, not imported axioms. -/
namespace FleetHelpers.FiveCoverPGThreeDefect

open Finset

theorem extra_budget {e p total : ℕ}
    (hcount : total = 49 + e + p)
    (hsmall : total ≤ 69)
    (hcover : 234 ≤ 18*p + 4*e) : e ≤ 9 := by
  omega

/-- Compression of a subfamily of old extras extends to compression of
the whole family: give each unused extra an arbitrary contained pair. -/
theorem extend_compression {α : Type*} [DecidableEq α]
    (extras sub pairs : Finset (Finset α))
    (pick : Finset α → Finset α) (saving : ℕ)
    (hsub : sub ⊆ extras)
    (hsize : pairs.card + saving ≤ sub.card)
    (hp : ∀ p ∈ pairs, p.card = 2)
    (hhit : ∀ e ∈ sub, ∃ p ∈ pairs, p ⊆ e)
    (hpick : ∀ e ∈ extras, (pick e).card = 2 ∧ pick e ⊆ e) :
    ∃ S : Finset (Finset α),
      (∀ p ∈ S, p.card = 2) ∧
      (∀ e ∈ extras, ∃ p ∈ S, p ⊆ e) ∧
      S.card + saving ≤ extras.card := by
  let S := pairs ∪ (extras \ sub).image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p h
    change p ∈ pairs ∪ (extras \ sub).image pick at h
    rcases Finset.mem_union.mp h with h | h
    · exact hp p h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hpick e (Finset.mem_sdiff.mp he).1).1
  · intro e he
    by_cases h : e ∈ sub
    · obtain ⟨p, hp', hs⟩ := hhit e h
      exact ⟨p, Finset.mem_union.mpr (Or.inl hp'), hs⟩
    · refine ⟨pick e, Finset.mem_union.mpr (Or.inr ?_), (hpick e he).2⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, h⟩, rfl⟩
  · have h1 := Finset.card_union_le pairs ((extras \ sub).image pick)
    have h2 : ((extras \ sub).image pick).card ≤ (extras \ sub).card :=
      Finset.card_image_le
    have h3 := Finset.card_sdiff_of_subset hsub
    have h4 := Finset.card_le_card hsub
    change (pairs ∪ (extras \ sub).image pick).card + saving ≤ extras.card
    omega

/-- A compressed old-extra family, together with link pairs, hits every
original cap. The two numerical bounds are independent finite obligations. -/
theorem seventy_of_three_defects {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total = 49 + extras.card + links.card)
    (hcover : 234 ≤ 18*links.card + 4*extras.card)
    (hl : ∀ p ∈ links, p.card = 2)
    (hhit : ∀ q ∈ caps, (∃ p ∈ links, p ⊆ q) ∨ (∃ e ∈ extras, e ⊆ q))
    (hcompress : extras.card ≤ 9 → ∃ S : Finset (Finset α),
      (∀ p ∈ S, p.card = 2) ∧
      (∀ e ∈ extras, ∃ p ∈ S, p ⊆ e) ∧
      S.card + 3 ≤ extras.card)
    (lower : ∀ S : Finset (Finset α), (∀ p ∈ S, p.card = 2) →
      (∀ q ∈ caps, ∃ p ∈ S, p ⊆ q) → 18 ≤ S.card) :
    70 ≤ total := by
  by_contra h
  have hs : total ≤ 69 := by omega
  have he := extra_budget hcount hs hcover
  obtain ⟨S, hp, hsub, hsize⟩ := hcompress he
  have hbound : 18 ≤ (links ∪ S).card := by
    apply lower
    · intro p hmem
      rcases Finset.mem_union.mp hmem with hmem | hmem
      · exact hl p hmem
      · exact hp p hmem
    · intro q hq
      rcases hhit q hq with hq' | hq'
      · obtain ⟨p, hm, hinc⟩ := hq'
        exact ⟨p, Finset.mem_union.mpr (Or.inl hm), hinc⟩
      · obtain ⟨e, hm, hinc⟩ := hq'
        obtain ⟨p, hm', hinc'⟩ := hsub e hm
        exact ⟨p, Finset.mem_union.mpr (Or.inr hm'), hinc'.trans hinc⟩
  have hu := Finset.card_union_le links S
  omega

end FleetHelpers.FiveCoverPGThreeDefect
