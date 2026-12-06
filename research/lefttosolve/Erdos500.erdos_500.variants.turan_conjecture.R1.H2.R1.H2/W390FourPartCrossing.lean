import W390FourPart

/-! Crossing edits in equality cases of the weighted transversal lower bound. -/

open W390Clone W390Representatives W390WeightedTransversals

namespace W390WeightedBlowup

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- If a clean repair attains the transversal lower bound, every edit crosses distinct
classes. All edges of the repaired graph consequently cross distinct classes as well. -/
theorem crossing_of_exact_lower (c : V → I) (pos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A : Finset (Finset I)) (H : Finset (Finset V))
    (hA : A ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (clean : CleanOn H Finset.univ) (L : ℕ)
    (lower : ∀ B : Finset (Finset I), B ⊆ Finset.univ.powersetCard 3 →
      CleanOn B Finset.univ → L ≤ weightedCost c A B)
    (exactCost : W390.editCost (pull c A) H = L) :
    crossing c (edits (pull c A) H) = edits (pull c A) H ∧ crossing c H = H := by
  classical
  let D := edits (pull c A) H
  have dcard : D.card = L := (edits_card (pull c A) H).trans exactCost
  have count : L ≤ (crossing c D).card := by
    apply lower_of_every_transversal c D L pos
    intro r
    change L ≤ weightedSlice c (edits (pull c A) H) r
    rw [weightedSlice_edits c A H hA hH]
    exact lower _ (pull_uniform (value r) H)
      (pull_clean (value r) H hH Finset.univ (fun _ => Finset.mem_univ _) clean)
  have onlyCrossing : crossing c D = D := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (dcard.le.trans count)
  refine ⟨onlyCrossing, Finset.filter_eq_self.mpr ?_⟩
  intro e he
  by_cases old : e ∈ pull c A
  · obtain ⟨size, image⟩ := (mem_pull c A e).mp old
    exact Finset.card_image_iff.mp (((Finset.mem_powersetCard.mp (hA image)).2).trans size.symm)
  · have changed : e ∈ D := Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨he, old⟩))
    rw [← onlyCrossing] at changed
    exact (Finset.mem_filter.mp changed).2

end W390WeightedBlowup

namespace W390FourPart

open W390WeightedBlowup

/-- Equality in the four-class distance bound rules out every within-class edit. -/
theorem crossing_of_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → Fin 4) (pos : ∀ i, 0 < Fintype.card (Fiber c i)) (m : Fin 4)
    (largest : ∀ i, Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m))
    (A : Finset (Finset (Fin 4))) (H : Finset (Finset V)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hH : H ⊆ Finset.univ.powersetCard 3) (bad : A.card = 1 ∨ A.card = 4)
    (clean : CleanOn H Finset.univ) (exactCost : W390.editCost (pull c A) H = weight c (face m)) :
    crossing c (edits (pull c A) H) = edits (pull c A) H ∧ crossing c H = H :=
  crossing_of_exact_lower c pos A H hA hH clean _
    (fun B hB hc => weighted_lower c m (pos m) largest A B hA hB bad hc) exactCost

end W390FourPart
