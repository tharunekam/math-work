import Mathlib

open scoped BigOperators

namespace Erdos77CliqueDRC

theorem survivor_above_average {ι : Type*} (S : Finset ι)
    (size bad : ι → ℝ) (L U z : ℝ)
    (hL : L ≤ ∑ i ∈ S, size i)
    (hU : (∑ i ∈ S, bad i) ≤ U)
    (hgap : (S.card : ℝ) * z < L - U) :
    ∃ i ∈ S, z < size i - bad i := by
  by_contra! h
  have hs : (∑ i ∈ S, (size i - bad i)) ≤ ∑ _i ∈ S, z :=
    Finset.sum_le_sum (fun i hi => h i hi)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem delete_bad_sets {V : Type*} [DecidableEq V] (A : Finset V)
    (B : Finset (Finset V)) (hB : ∀ Q ∈ B, Q.Nonempty) :
    ∃ A' : Finset V, A' ⊆ A ∧ A.card ≤ A'.card + B.card ∧
      ∀ Q ∈ B, ¬ Q ⊆ A' := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨A, Finset.Subset.refl A, by simp, by simp⟩
  | @insert Q B hQB ih =>
      obtain ⟨A', hA', hcard, havoid⟩ :=
        ih (fun P hP => hB P (Finset.mem_insert_of_mem hP))
      obtain ⟨v, hv⟩ := hB Q (Finset.mem_insert_self Q B)
      refine ⟨A'.erase v, (Finset.erase_subset v A').trans hA', ?_, ?_⟩
      · have hc : A'.card ≤ (A'.erase v).card + 1 := by
          by_cases he : v ∈ A'
          · have hh := Finset.card_erase_of_mem he
            omega
          · rw [Finset.erase_eq_of_notMem he]
            omega
        rw [Finset.card_insert_of_notMem hQB]
        omega
      · intro P hP hsub
        rcases Finset.mem_insert.mp hP with he | he
        · subst P
          have hh := hsub hv
          simp at hh
        · exact havoid P he (hsub.trans (Finset.erase_subset v A'))

#print axioms survivor_above_average
#print axioms delete_bad_sets

end Erdos77CliqueDRC
