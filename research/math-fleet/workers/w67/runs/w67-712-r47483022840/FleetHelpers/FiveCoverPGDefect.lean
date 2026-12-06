import Mathlib

/-! Arithmetic and overlap identities for the one-defect PG(2,3)
obstruction. The finite 12-pair search and residual row partition
are independent obligations, not assumed to be Lean-verified. -/
namespace FleetHelpers.FiveCoverPGDefect

open Finset

theorem overlap_increment {α : Type*} [DecidableEq α]
    (u e : Finset α) {n loss : ℕ}
    (h : loss + u.card = n) :
    loss + (u ∩ e).card + (u ∪ e).card = n + e.card := by
  have hcard := Finset.card_union_add_card_inter u e
  omega

theorem overlap_monotone {α : Type*} [DecidableEq α]
    (u v e : Finset α) (h : u ⊆ v) :
    (u ∩ e).card ≤ (v ∩ e).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hu, he⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h hu, he⟩

theorem twelve_pairs_of_small_cover {e p u total : ℕ}
    (hcount : total = 51 + e + p)
    (hsmall : total ≤ 69)
    (he : 6 ≤ e)
    (hcover : 234 ≤ u + 4*e)
    (hunion : u ≤ 18*p) :
    e = 6 ∧ p = 12 ∧ 210 ≤ u := by
  omega

theorem seventy_of_defect {e p u total : ℕ}
    (hcount : total = 51 + e + p)
    (he : 6 ≤ e)
    (hcover : 234 ≤ u + 4*e)
    (hunion : u ≤ 18*p)
    (hstrict : p = 12 → u ≤ 209) :
    70 ≤ total := by
  by_contra h
  have hs : total ≤ 69 := by omega
  obtain ⟨_, hp, hu⟩ :=
    twelve_pairs_of_small_cover hcount hs he hcover hunion
  have hh := hstrict hp
  omega


/-- Replacing all extras that contain a common pair by that single pair
reduces the cost of a pair transversal. -/
theorem compressed_lower {α : Type*} [DecidableEq α]
    (caps pairs extras common : Finset (Finset α))
    (s : Finset α) (pick : Finset α → Finset α)
    (hp : ∀ p ∈ pairs, p.card = 2)
    (hs : s.card = 2)
    (hsub : common ⊆ extras)
    (hc : ∀ e ∈ common, s ⊆ e)
    (he : ∀ e ∈ extras, (pick e).card = 2 ∧ pick e ⊆ e)
    (hcov : ∀ q ∈ caps, (∃ p ∈ pairs, p ⊆ q) ∨ (∃ e ∈ extras, e ⊆ q))
    (lower : ∀ S : Finset (Finset α), (∀ p ∈ S, p.card = 2) →
      (∀ q ∈ caps, ∃ p ∈ S, p ⊆ q) → 18 ≤ S.card) :
    18 + common.card ≤ pairs.card + extras.card + 1 := by
  let S := insert s (pairs ∪ (extras \ common).image pick)
  have hS : ∀ p ∈ S, p.card = 2 := by
    intro p h
    change p ∈ insert s (pairs ∪ (extras \ common).image pick) at h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hs
    rcases Finset.mem_union.mp h with hp' | he'
    · exact hp p hp'
    · obtain ⟨e, hem, heq⟩ := Finset.mem_image.mp he'
      have hex : e ∈ extras := (Finset.mem_sdiff.mp hem).1
      exact heq ▸ (he e hex).1
  have hhit : ∀ q ∈ caps, ∃ p ∈ S, p ⊆ q := by
    intro q hq
    rcases hcov q hq with h | h
    · obtain ⟨p, hp', hsub'⟩ := h
      exact ⟨p, Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hp'))), hsub'⟩
    · obtain ⟨e, he', hsub'⟩ := h
      by_cases hm : e ∈ common
      · exact ⟨s, Finset.mem_insert_self _ _, (hc e hm).trans hsub'⟩
      · exact ⟨pick e, Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he', hm⟩, rfl⟩)))),
          (he e he').2.trans hsub'⟩
  have h1 := lower S hS hhit
  have h2 : S.card ≤ (pairs ∪ (extras \ common).image pick).card + 1 :=
    Finset.card_insert_le _ _
  have h3 := Finset.card_union_le pairs ((extras \ common).image pick)
  have h4 : ((extras \ common).image pick).card ≤ (extras \ common).card :=
    Finset.card_image_le
  have h5 := Finset.card_sdiff_of_subset hsub
  have h6 := Finset.card_le_card hsub
  omega

theorem seventy_of_two_defects {e p common total : ℕ}
    (hcount : total = 50 + e + p)
    (hcover : 234 ≤ 18*p + 4*e)
    (hcommon : 12 ≤ e + common)
    (hcompress : 18 + common ≤ p + e + 1) :
    70 ≤ total := by
  omega

end FleetHelpers.FiveCoverPGDefect
