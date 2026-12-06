import Mathlib

/-! Transfer the finite cap-union bound for ten link pairs into stronger
old-triple budgets. The explicit PG cap incidence and ten-pair bound
are hypotheses, not asserted by the transfer. -/
namespace FleetHelpers.FiveCoverPGPairOverlap

open Finset

def capHits {α : Type*} [DecidableEq α]
    (caps fam : Finset (Finset α)) : Finset (Finset α) :=
  fam.biUnion (fun t => caps.filter (fun q => t ⊆ q))

theorem hits_card_le {α : Type*} [DecidableEq α]
    (caps fam : Finset (Finset α)) (b : ℕ)
    (h : ∀ t ∈ fam, (caps.filter (fun q => t ⊆ q)).card ≤ b) :
    (capHits caps fam).card ≤ fam.card * b := by
  classical
  unfold capHits
  calc
    _ ≤ ∑ t ∈ fam, (caps.filter (fun q => t ⊆ q)).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ fam, b := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

theorem cover_union_bound {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α))
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)) :
    caps.card ≤ (capHits caps links).card + (capHits caps extras).card := by
  classical
  have hs : caps ⊆ capHits caps links ∪ capHits caps extras := by
    intro q hq
    rcases hcover q hq with hp | ht
    · obtain ⟨p, hmem, hsub⟩ := hp
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_biUnion.mpr ⟨p, hmem, Finset.mem_filter.mpr ⟨hq, hsub⟩⟩
    · obtain ⟨t, hmem, hsub⟩ := ht
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_biUnion.mpr ⟨t, hmem, Finset.mem_filter.mpr ⟨hq, hsub⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

/-- For seven, eight or nine defects the old extra budget is at most
13, 14 or 15 respectively. The sharper union bound is a finite
geometric premise; the previous incidence count alone is weaker. -/
theorem extra_budget_seven_to_nine {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (d total : ℕ)
    (hd₁ : 7 ≤ d) (hd₂ : d ≤ 9)
    (hcount : total + d = 52 + extras.card + links.card)
    (hsmall : total ≤ 69)
    (hc : caps.card = 234)
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))
    (hpair : ∀ p ∈ links, (caps.filter (fun q => p ⊆ q)).card ≤ 18)
    (hextra : ∀ t ∈ extras, (caps.filter (fun q => t ⊆ q)).card ≤ 4)
    (hten : links.card ≤ 10 → (capHits caps links).card ≤ 169) :
    extras.card ≤ d + 6 := by
  have hu := cover_union_bound caps links extras hcover
  have hp := hits_card_le caps links 18 hpair
  have he := hits_card_le caps extras 4 hextra
  by_contra hn
  have hle : links.card ≤ 10 := by omega
  have hmax : extras.card ≤ 16 := by omega
  have hsharper := hten hle
  omega

end FleetHelpers.FiveCoverPGPairOverlap
