import Mathlib

namespace OMA.CoinCube489584

/-- Choose one uniform cube for each rich negative offset. Its top and its
labels recover the magnitude of the offset as `sum(labels) - top`. -/
theorem exists_uniform_cubes_of_rich_offsets (offsets : Finset ℕ) (partners : ℕ → Finset ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hrich : ∀ b ∈ offsets, k ≤ (partners b).card)
    (hpositive : ∀ b ∈ offsets, ∀ s ∈ partners b, b < s) :
    ∃ C : Finset (ℕ × Finset ℕ), C.card = offsets.card ∧
      ∀ c ∈ C, let b := (∑ a ∈ c.2, a)-c.1
        b ∈ offsets ∧ c.2 ⊆ partners b ∧ c.2.card = k ∧ c.1 = (∑ a ∈ c.2, a)-b := by
  classical
  have hchoose (b : ↥offsets) : ∃ A ⊆ partners b, A.card = k :=
    Finset.exists_subset_card_eq (hrich b b.property)
  choose chosen hsub hcard using hchoose
  let encode (b : ↥offsets) : ℕ × Finset ℕ := ((∑ a ∈ chosen b, a)-(b : ℕ), chosen b)
  let debit (c : ℕ × Finset ℕ) : ℕ := (∑ a ∈ c.2, a)-c.1
  have hdecode (b : ↥offsets) : debit (encode b) = (b : ℕ) := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (chosen b).card by rw [hcard b]; omega)
    have hlt := hpositive b b.property a (hsub b ha)
    have he := Finset.sum_erase_add (chosen b) (fun x : ℕ => x) ha
    change (∑ a ∈ chosen b, a) - ((∑ a ∈ chosen b, a)-(b : ℕ)) = (b : ℕ)
    omega
  have hinj : Set.InjOn encode ↑offsets.attach := by
    intro b _ b' _ h
    apply Subtype.ext
    exact (hdecode b).symm.trans ((congrArg debit h).trans (hdecode b'))
  refine ⟨offsets.attach.image encode, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  · intro c hc
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
    change debit (encode b) ∈ offsets ∧ chosen b ⊆ partners (debit (encode b)) ∧
      (chosen b).card = k ∧ (encode b).1 = (∑ a ∈ chosen b, a)-debit (encode b)
    rw [hdecode b]
    exact ⟨b.property,hsub b,hcard b,rfl⟩

end OMA.CoinCube489584

#check OMA.CoinCube489584.exists_uniform_cubes_of_rich_offsets
#print axioms OMA.CoinCube489584.exists_uniform_cubes_of_rich_offsets
