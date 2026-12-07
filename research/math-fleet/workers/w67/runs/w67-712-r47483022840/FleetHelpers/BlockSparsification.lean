import Mathlib

namespace FleetHelpers.BlockSparsification

theorem capped_outgoing_subset {α β : Type*} [DecidableEq α] [Fintype β]
    (N : β → Finset α) (k : ℕ) :
    ∃ S : Finset α, S.card ≤ Fintype.card β * k ∧
      ∀ b, min k ((N b) ∩ S).card = min k (N b).card := by
  classical
  have hex (b : β) : ∃ T ⊆ N b, T.card = min k (N b).card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose T hsub hcard using hex
  let S := Finset.univ.biUnion T
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ ∑ b : β, (T b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : β, k := Finset.sum_le_sum fun b _ => (hcard b).le.trans (min_le_left _ _)
      _ = Fintype.card β * k := by simp
  · intro b
    have hlow : T b ⊆ (N b) ∩ S := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hsub b hx,
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hx⟩⟩
    have hupper : (N b) ∩ S ⊆ N b := Finset.inter_subset_left
    apply le_antisymm (min_le_min_left k (Finset.card_le_card hupper))
    apply le_min (min_le_left _ _)
    rw [← hcard b]
    exact Finset.card_le_card hlow

theorem mass_from_card {α : Type*} (T : Finset α) (p : α → ℝ) (s t : ℝ)
    (k : ℕ) (hs : 0 ≤ s) (hcard : k ≤ T.card)
    (hfloor : ∀ x ∈ T, s ≤ p x) (ht : t ≤ (k : ℝ) * s) :
    t ≤ ∑ x ∈ T, p x := by
  calc
    t ≤ (k : ℝ) * s := ht
    _ ≤ (T.card : ℝ) * s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hs
    _ = ∑ _x ∈ T, s := by simp
    _ ≤ ∑ x ∈ T, p x := Finset.sum_le_sum hfloor

theorem capped_mass_subset {α β : Type*} [DecidableEq α] [Fintype β]
    (N : β → Finset α) (k : ℕ) (p : α → ℝ) (s t : ℝ)
    (hs : 0 ≤ s) (hfloor : ∀ x, s ≤ p x) (ht : t ≤ (k : ℝ) * s) :
    ∃ S : Finset α, S.card ≤ Fintype.card β * k ∧
      ∀ b, min t (∑ x ∈ (N b) ∩ S, p x) = min t (∑ x ∈ N b, p x) := by
  obtain ⟨S, hS, hcap⟩ := capped_outgoing_subset N k
  refine ⟨S, hS, ?_⟩
  intro b
  have hh := hcap b
  by_cases h : (N b).card ≤ k
  · rw [min_eq_right h] at hh
    have h' : (N b).card ≤ ((N b) ∩ S).card :=
      hh.symm.le.trans (min_le_right _ _)
    rw [Finset.eq_of_subset_of_card_le Finset.inter_subset_left h']
  · have hk : k ≤ (N b).card := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left hk] at hh
    have hr : k ≤ ((N b) ∩ S).card := hh.symm.le.trans (min_le_right _ _)
    rw [min_eq_left (mass_from_card _ p s t k hs hr (fun x _ => hfloor x) ht),
      min_eq_left (mass_from_card _ p s t k hs hk (fun x _ => hfloor x) ht)]

end FleetHelpers.BlockSparsification
