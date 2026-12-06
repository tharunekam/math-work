import Mathlib

/-! A cap transversal may replace every additional covering triple
by a pair contained in that triple. Thus the cap transversal lower
bound also bounds the combined cost of additional old triples and
new-point link pairs. Independent of the projective plane enumeration. -/
namespace FleetHelpers.FiveCoverMixedCap

open Finset

theorem mixed_lower {α : Type*} [DecidableEq α]
    (caps pairs extras : Finset (Finset α)) (pick : Finset α → Finset α)
    (b : Nat)
    (hp : ∀ p ∈ pairs, p.card = 2)
    (he : ∀ e ∈ extras, (pick e).card = 2 ∧ pick e ⊆ e)
    (hc : ∀ q ∈ caps, (∃ p ∈ pairs, p ⊆ q) ∨ (∃ e ∈ extras, e ⊆ q))
    (lower : ∀ S : Finset (Finset α), (∀ p ∈ S, p.card = 2) →
      (∀ q ∈ caps, ∃ p ∈ S, p ⊆ q) → b ≤ S.card) :
    b ≤ pairs.card + extras.card := by
  let S := pairs ∪ extras.image pick
  have hS : ∀ p ∈ S, p.card = 2 := by
    intro p h
    change p ∈ pairs ∪ extras.image pick at h
    rcases Finset.mem_union.mp h with hp' | he'
    · exact hp p hp'
    · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he'
      exact (he e he').1
  have hcov : ∀ q ∈ caps, ∃ p ∈ S, p ⊆ q := by
    intro q hq
    rcases hc q hq with h | h
    · obtain ⟨p, hp', hsub⟩ := h
      exact ⟨p, Finset.mem_union.mpr (Or.inl hp'), hsub⟩
    · obtain ⟨e, he', hsub⟩ := h
      exact ⟨pick e, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e, he', rfl⟩)),
        (he e he').2.trans hsub⟩
  have h1 := lower S hS hcov
  have h2 : S.card ≤ pairs.card + (extras.image pick).card := Finset.card_union_le _ _
  have h3 : (extras.image pick).card ≤ extras.card := Finset.card_image_le
  omega

/-- Specialization to a fixed 52-triple core and its 18-pair bound.
The finite transversal lower bound is deliberately an explicit premise. -/
theorem seventy_of_mixed {p e total : Nat}
    (h : 18 ≤ p + e) (hcount : total = 52 + e + p) : 70 ≤ total := by
  omega

end FleetHelpers.FiveCoverMixedCap
