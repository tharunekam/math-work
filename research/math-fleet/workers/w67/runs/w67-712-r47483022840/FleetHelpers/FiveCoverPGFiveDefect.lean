import Mathlib

/-! Conditional arithmetic and saturated residual-link transfer for five
missing PG triples. The native enumeration and cap geometry remain hypotheses. -/
namespace FleetHelpers.FiveCoverPGFiveDefect

open Finset

theorem budget {e p total : ℕ} (hcount : total = 47 + e + p)
    (hs : total ≤ 69) (hcap : 234 ≤ 18 * p + 4 * e) :
    e ≤ 11 ∧ e + p ≤ 22 := by
  omega

theorem saturated_prefix {α : Type*} [DecidableEq α]
    (E T : Finset α) (hsub : T ⊆ E) (ht : T.card = 11)
    (he : E.card ≤ 11) : T = E := by
  apply Finset.eq_of_subset_of_card_le hsub
  omega

/-- The residual rows in the second branch are four-sets containing no
retained old triple. The first branch compresses extras to six pairs. -/
theorem seventy_of_saturated_cases {α : Type*} [DecidableEq α]
    (caps rows links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total = 47 + extras.card + links.card)
    (hcap : 234 ≤ 18 * links.card + 4 * extras.card)
    (hp : ∀ p ∈ links, p.card = 2)
    (hcapHit : ∀ q ∈ caps, (∃ p ∈ links, p ⊆ q) ∨
      (∃ e ∈ extras, e ⊆ q))
    (hrowHit : ∀ q ∈ rows, (∃ p ∈ links, p ⊆ q) ∨
      (∃ e ∈ extras, e ⊆ q))
    (lower : ∀ S : Finset (Finset α), (∀ p ∈ S, p.card = 2) →
      (∀ q ∈ caps, ∃ p ∈ S, p ⊆ q) → 18 ≤ S.card)
    (hcases : extras.card ≤ 11 → ∃ T : Finset (Finset α),
      T ⊆ extras ∧ T.card = 11 ∧
      ((∃ S : Finset (Finset α), (∀ p ∈ S, p.card = 2) ∧
          (∀ e ∈ T, ∃ p ∈ S, p ⊆ e) ∧ S.card ≤ 6) ∨
        (∀ P : Finset (Finset α), (∀ p ∈ P, p.card = 2) →
          (∀ q ∈ rows, (∀ e ∈ T, ¬ e ⊆ q) →
            ∃ p ∈ P, p ⊆ q) → 12 ≤ P.card))) :
    70 ≤ total := by
  by_contra h
  have hs : total ≤ 69 := by omega
  obtain ⟨he, hb⟩ := budget hcount hs hcap
  obtain ⟨T, hsub, ht, hc⟩ := hcases he
  have hEq := saturated_prefix extras T hsub ht he
  subst T
  rcases hc with hc | hc
  · obtain ⟨S, hpair, hcompress, hsize⟩ := hc
    have hbound : 18 ≤ (links ∪ S).card := by
      apply lower
      · intro p hmem
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hp p hmem
        · exact hpair p hmem
      · intro q hq
        rcases hcapHit q hq with hq' | hq'
        · obtain ⟨p, hm, hi⟩ := hq'
          exact ⟨p, Finset.mem_union.mpr (Or.inl hm), hi⟩
        · obtain ⟨e, hm, hi⟩ := hq'
          obtain ⟨p, hm', hi'⟩ := hcompress e hm
          exact ⟨p, Finset.mem_union.mpr (Or.inr hm'), hi'.trans hi⟩
    have hu := Finset.card_union_le links S
    omega
  · have hbound : 12 ≤ links.card := by
      apply hc links hp
      intro q hq hmiss
      rcases hrowHit q hq with hq' | hq'
      · exact hq'
      · obtain ⟨e, hm, hi⟩ := hq'
        exact False.elim (hmiss e hm hi)
    omega

end FleetHelpers.FiveCoverPGFiveDefect
