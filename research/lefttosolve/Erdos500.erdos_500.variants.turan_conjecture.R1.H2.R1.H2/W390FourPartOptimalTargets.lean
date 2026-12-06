import W390FourPartBaseRigidity
import W390FourPartCrossing
import W390FourPartRigidity

/-! All optimal clean targets of a four-class blowup, including ties and zero-cost cases. -/

namespace W390FourPart

open W390Clone W390Representatives W390WeightedTransversals W390WeightedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With occupied classes and a one-edge or four-edge base, exactly the toggles
opposite a largest class attain the minimum cost among all clean uniform targets. -/
theorem optimal_target_iff (c : V → Fin 4) (pos : ∀ i, 0 < Fintype.card (Fiber c i))
    (m : Fin 4) (largest : ∀ j, Fintype.card (Fiber c j) ≤ Fintype.card (Fiber c m))
    (A : Finset (Finset (Fin 4))) (H : Finset (Finset V))
    (hA : A ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (bad : A.card = 1 ∨ A.card = 4) :
    (CleanOn H Finset.univ ∧ W390.editCost (pull c A) H = weight c (face m)) ↔
      ∃ i, (∀ j, Fintype.card (Fiber c j) ≤ Fintype.card (Fiber c i)) ∧
        H = pull c (toggle A i) := by
  classical
  constructor
  · rintro ⟨clean, cost⟩
    have cross := (crossing_of_optimal c pos m largest A H hA hH bad clean cost).2
    obtain ⟨B, hB, eq⟩ := W390FourPartRigidity.template_exists c H hH
      (Finset.filter_eq_self.mp cross) clean
    have price : weightedCost c A B = weight c (face m) := by
      calc
        _ = (edits (pull c A) (pull c B)).card := (blowup_edits c pos A B hA hB).symm
        _ = (edits (pull c A) H).card := by rw [eq]
        _ = _ := (edits_card _ _).trans cost
    obtain ⟨i, maximum, shape⟩ := eq_toggle_of_minimum_weight c pos m largest A B hA hB price
    exact ⟨i, maximum, eq.symm.trans (congrArg (pull c) shape)⟩
  · rintro ⟨i, maximum, rfl⟩
    obtain ⟨clean, cost⟩ := toggle_attained c pos A hA bad i
    have tie : weight c (face i) = weight c (face m) := Nat.le_antisymm
      (min_face_weight c i (pos i) maximum m) (min_face_weight c m (pos m) largest i)
    exact ⟨clean, (edits_card _ _).symm.trans (cost.trans tie)⟩

/-- If a class is empty or the base has zero, two or three edges, the original
blowup is the unique clean target of minimum cost. This includes the empty host. -/
theorem zero_cost_target_iff (c : V → Fin 4) (A : Finset (Finset (Fin 4)))
    (H : Finset (Finset V)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (easy : (∃ i, ∀ x, c x ≠ i) ∨ (A.card ≠ 1 ∧ A.card ≠ 4)) :
    (CleanOn H Finset.univ ∧ W390.editCost (pull c A) H = 0) ↔ H = pull c A := by
  constructor
  · rintro ⟨_, cost⟩
    have empty : edits (pull c A) H = ∅ := Finset.card_eq_zero.mp ((edits_card _ _).trans cost)
    ext e
    have absent : e ∉ edits (pull c A) H := by
      rw [empty]
      exact Finset.notMem_empty e
    simp only [edits, Finset.mem_union, Finset.mem_sdiff] at absent
    tauto
  · rintro rfl
    refine ⟨?_, by simp [W390.editCost]⟩
    rcases easy with ⟨i, missing⟩ | good
    · exact clean_of_missing_class c i missing A hA
    · exact pull_clean c A hA Finset.univ (fun _ => Finset.mem_univ _) ((clean_iff_card A).mpr good)

end W390FourPart
