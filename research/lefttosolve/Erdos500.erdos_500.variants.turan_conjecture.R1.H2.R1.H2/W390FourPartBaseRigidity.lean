import W390FourPartRepair

/-! Positive class sizes force a minimum-weight base edit to be a single cheapest face. -/

namespace W390FourPart

open W390Representatives W390WeightedTransversals W390WeightedBlowup

/-- This assertion uses only the exact weighted cost. Both the input and the
candidate may be arbitrary uniform four-vertex graphs. -/
theorem eq_toggle_of_minimum_weight {V : Type*} [Fintype V] (c : V → Fin 4)
    (pos : ∀ i, 0 < Fintype.card (Fiber c i)) (m : Fin 4)
    (largest : ∀ j, Fintype.card (Fiber c j) ≤ Fintype.card (Fiber c m))
    (A B : Finset (Finset (Fin 4))) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3)
    (price : weightedCost c A B = weight c (face m)) :
    ∃ i, (∀ j, Fintype.card (Fiber c j) ≤ Fintype.card (Fiber c i)) ∧ B = toggle A i := by
  let D := edits A B
  have positive (t : Finset (Fin 4)) : 0 < weight c t := by
    exact Finset.prod_pos (fun j _ => pos j)
  have sumPrice : (∑ t ∈ D, weight c t) = weight c (face m) := price
  have occupied : D.Nonempty := by
    rcases D.eq_empty_or_nonempty with empty | nonempty
    · have zero : weight c (face m) = 0 := by simpa [empty] using sumPrice.symm
      exact (Nat.ne_of_gt (positive (face m)) zero).elim
    · exact nonempty
  obtain ⟨e, he⟩ := occupied
  have uniform : e ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    rcases Finset.mem_union.mp he with h | h
    · exact hA (Finset.mem_sdiff.mp h).1
    · exact hB (Finset.mem_sdiff.mp h).1
  rw [all_faces] at uniform
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp uniform
  have least := min_face_weight c m (pos m) largest i
  have only : D = {face i} := by
    ext t
    rw [Finset.mem_singleton]
    constructor
    · intro ht
      by_contra ne
      have subset : ({t, face i} : Finset (Finset (Fin 4))) ⊆ D :=
        Finset.insert_subset ht (Finset.singleton_subset_iff.mpr he)
      have two : weight c t + weight c (face i) ≤ weight c (face m) := by
        calc
          _ = ∑ f ∈ ({t, face i} : Finset (Finset (Fin 4))), weight c f := by simp [ne]
          _ ≤ ∑ f ∈ D, weight c f := Finset.sum_le_sum_of_subset subset
          _ = _ := sumPrice
      have pt := positive t
      omega
    · rintro rfl
      exact he
  have tie : weight c (face i) = weight c (face m) := by
    simpa only [only, Finset.sum_singleton] using sumPrice
  have tieSize : Fintype.card (Fiber c i) = Fintype.card (Fiber c m) := by
    apply Nat.le_antisymm (largest i)
    by_contra! less
    have strict := Nat.mul_lt_mul_of_pos_left less (positive (face m))
    have eq := (face_weight_mul c i).trans (face_weight_mul c m).symm
    rw [tie] at eq
    omega
  refine ⟨i, fun j => (largest j).trans_eq tieSize.symm, ?_⟩
  have diff : edits A B = edits A (toggle A i) := only.trans (edits_toggle A i).symm
  ext t
  have equiv : t ∈ edits A B ↔ t ∈ edits A (toggle A i) := by rw [diff]
  simp only [edits, Finset.mem_union, Finset.mem_sdiff] at equiv
  tauto

end W390FourPart
