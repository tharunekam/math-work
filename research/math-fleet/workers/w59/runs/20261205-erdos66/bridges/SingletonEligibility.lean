import WitnessRows

/-! Bound every admissible repair by adjoining all individually legal insertions. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates

/-- For each candidate, test every ceiling after adding it alone to the base. -/
def singletonEnvelope (base pool rows : Finset ℕ) (upper : ℕ → ℕ) : Finset ℕ :=
  base ∪ pool.filter fun x => ∀ n ∈ rows,
    ((insert x base).filter fun a => a ≤ n ∧ n-a ∈ insert x base).card ≤ upper n

private theorem monotone_row {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    sumRep A n ≤ sumRep B n := by
  classical
  simp only [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hs,ha,hb⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hs,h ha,h hb⟩

/-- Any extension with the specified upper bounds lies inside the envelope. -/
theorem subset_singletonEnvelope {base pool rows : Finset ℕ} {upper : ℕ → ℕ} {A : Set ℕ}
    (keeps : (base : Set ℕ) ⊆ A) (allowed : A ⊆ ((base ∪ pool : Finset ℕ) : Set ℕ))
    (ceilings : ∀ n ∈ rows, sumRep A n ≤ upper n) :
    A ⊆ (singletonEnvelope base pool rows upper : Set ℕ) := by
  intro x hx
  have hxpool : x ∈ base ∪ pool := allowed hx
  unfold singletonEnvelope
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hxpool with old | candidate
  · exact Or.inl old
  · refine Or.inr (Finset.mem_filter.mpr ⟨candidate, ?_⟩)
    intro n hn
    have included : ((insert x base : Finset ℕ) : Set ℕ) ⊆ A := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y
        exact hx
      · exact keeps h
    rw [← sumRep_finset_row]
    exact (monotone_row included n).trans (ceilings n hn)

/-- A row below its floor even in the maximal envelope precludes a completion. -/
theorem no_completion_of_singletonEnvelope_deficit (base pool rows : Finset ℕ)
    (lower upper : ℕ → ℕ) {n : ℕ} (hn : n ∈ rows)
    (deficit : sumRep (singletonEnvelope base pool rows upper : Set ℕ) n < lower n) :
    ¬ ∃ A : Set ℕ, (base : Set ℕ) ⊆ A ∧ A ⊆ ((base ∪ pool : Finset ℕ) : Set ℕ) ∧
      ∀ m ∈ rows, lower m ≤ sumRep A m ∧ sumRep A m ≤ upper m := by
  rintro ⟨A,keeps,allowed,bounds⟩
  have sub : A ⊆ (singletonEnvelope base pool rows upper : Set ℕ) :=
    subset_singletonEnvelope keeps allowed (fun m hm => (bounds m hm).2)
  exact (not_lt_of_ge ((bounds n hn).1.trans (monotone_row sub n))) deficit

end Erdos66Certificates

#print axioms Erdos66Certificates.subset_singletonEnvelope
#print axioms Erdos66Certificates.no_completion_of_singletonEnvelope_deficit
