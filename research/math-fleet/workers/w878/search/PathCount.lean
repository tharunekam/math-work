import Mathlib

namespace Cage70.LeafPath

/-- After n permutation steps, each disallowing at most d possible states,
some initial state avoids all disallowed states. The permutations may be
prefix compositions of successive endpoint flips in a degree-two graph. -/
theorem exists_avoiding {α : Type} [Fintype α] (n d : Nat)
    (f : Fin n → Equiv.Perm α) (bad : Fin n → Finset α)
    (small : ∀ i, (bad i).card ≤ d) (room : n*d < Fintype.card α) :
    ∃ x : α, ∀ i : Fin n, f i x ∉ bad i := by
  classical
  let blocked (i : Fin n) := (bad i).map (f i).symm.toEmbedding
  let covered := Finset.univ.biUnion blocked
  have hcap : covered.card ≤ n*d := by
    calc
      covered.card ≤ ∑ i, (blocked i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum (fun i _ => by simpa [blocked] using small i)
      _ = n*d := by simp
  by_contra hnone
  push_neg at hnone
  have hsub : (Finset.univ : Finset α) ⊆ covered := by
    intro x _
    obtain ⟨i,hi⟩ := hnone x
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.mem_map.mpr ⟨f i x, hi, by simp⟩
  have htotal := Finset.card_le_card hsub
  simp only [Finset.card_univ] at htotal
  omega

end Cage70.LeafPath
#print axioms Cage70.LeafPath.exists_avoiding
