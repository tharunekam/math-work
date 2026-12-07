import Mathlib

/-! Soundness of global and pivot-local dominated-mask pruning in the
finite PG five-cover searches. The native geometry and finite exclusion
rosters are deliberately not claimed by these general lemmas. -/
namespace FleetHelpers.FiveCoverPGDominance

/-- Replace each chosen option by a covering superset in a retained option
family. Duplicate images can only reduce the number of chosen options. -/
theorem replace_dominated {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (options retained S : Finset β)
    (hit : β → Finset α) (b : ℕ)
    (hdom : ∀ t ∈ options, ∃ u ∈ retained,
      ∀ q ∈ rows, q ∈ hit t → q ∈ hit u)
    (hS : S ⊆ options) (hb : S.card ≤ b)
    (hc : ∀ q ∈ rows, ∃ t ∈ S, q ∈ hit t) :
    ∃ T : Finset β, T ⊆ retained ∧ T.card ≤ b ∧
      ∀ q ∈ rows, ∃ u ∈ T, q ∈ hit u := by
  classical
  let f : β → β := fun t =>
    if h : t ∈ options then Classical.choose (hdom t h) else t
  have hf (t : β) (ht : t ∈ options) :
      f t ∈ retained ∧ ∀ q ∈ rows, q ∈ hit t → q ∈ hit (f t) := by
    simpa [f, ht] using Classical.choose_spec (hdom t ht)
  refine ⟨S.image f, ?_, Finset.card_image_le.trans hb, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact (hf t (hS ht)).1
  · intro q hq
    obtain ⟨t, ht, hhit⟩ := hc q hq
    exact ⟨f t, Finset.mem_image.mpr ⟨t, ht, rfl⟩,
      (hf t (hS ht)).2 q hq hhit⟩

/-- At a pivot row, branch on a retained superset of a chosen covering
option. The remaining cover loses one option, even if the retained
branch option was not itself in the original solution. -/
theorem pivot_dominated {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (branch S : Finset β) (hit : β → Finset α)
    (r : α) (b : ℕ) (hr : r ∈ rows) (hb : S.card ≤ b + 1)
    (hc : ∀ q ∈ rows, ∃ t ∈ S, q ∈ hit t)
    (hdom : ∀ t ∈ S, r ∈ hit t → ∃ u ∈ branch,
      ∀ q ∈ rows, q ∈ hit t → q ∈ hit u) :
    ∃ u ∈ branch, r ∈ hit u ∧
      ∃ T : Finset β, T ⊆ S ∧ T.card ≤ b ∧
        ∀ q ∈ rows, q ∉ hit u → ∃ t ∈ T, q ∈ hit t := by
  obtain ⟨t, ht, hrt⟩ := hc r hr
  obtain ⟨u, hu, hsub⟩ := hdom t ht hrt
  refine ⟨u, hu, hsub r hr hrt, S.erase t, Finset.erase_subset _ _, ?_, ?_⟩
  · have he := Finset.card_erase_of_mem ht
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  · intro q hq hn
    obtain ⟨v, hv, hvq⟩ := hc q hq
    have hne : v ≠ t := by
      intro heq
      subst v
      exact hn (hsub q hq hvq)
    exact ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, hvq⟩

end FleetHelpers.FiveCoverPGDominance
