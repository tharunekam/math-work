import Mathlib

/-! Uniform arithmetic transfer for PG defect counts. The geometric cap
incidences, finite compression and transversal minimum are hypotheses. -/
namespace FleetHelpers.FiveCoverPGDefectGeneral

open Finset

theorem extra_budget {d e p total : ℕ}
    (hcount : total + d = 52 + e + p)
    (hsmall : total ≤ 69)
    (hcover : 234 ≤ 18*p + 4*e) :
    14*e ≤ 72 + 18*d := by
  omega

theorem four_defect_budget {e p total : ℕ}
    (hcount : total = 48 + e + p)
    (hsmall : total ≤ 69)
    (hcover : 234 ≤ 18*p + 4*e) : e ≤ 10 := by
  omega

/-- Any defect count is excluded when old extras can be compressed to
pairs with a saving of at least that defect count. -/
theorem seventy_of_compression {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (d total : ℕ)
    (hcount : total + d = 52 + extras.card + links.card)
    (hcover : 234 ≤ 18*links.card + 4*extras.card)
    (hl : ∀ p ∈ links, p.card = 2)
    (hhit : ∀ q ∈ caps, (∃ p ∈ links, p ⊆ q) ∨ (∃ e ∈ extras, e ⊆ q))
    (hcompress : 14*extras.card ≤ 72 + 18*d → ∃ S : Finset (Finset α),
      (∀ p ∈ S, p.card = 2) ∧
      (∀ e ∈ extras, ∃ p ∈ S, p ⊆ e) ∧
      S.card + d ≤ extras.card)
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

end FleetHelpers.FiveCoverPGDefectGeneral
