import W390BlowupCounts
import W390WeightedBlowup
import W390Removal

/-! Exact lower edit costs for blowups of arbitrary four-vertex triple systems. -/

namespace W390FourPart

open W390Clone W390Representatives W390WeightedTransversals W390WeightedBlowup

/-- The face opposite a chosen vertex. The four such faces are all possible base edges. -/
def face (i : Fin 4) : Finset (Fin 4) := Finset.univ.erase i

theorem face_card (i : Fin 4) : (face i).card = 3 := by
  exact (Finset.card_erase_of_mem (Finset.mem_univ i)).trans
    (by decide : (Finset.univ : Finset (Fin 4)).card - 1 = 3)

theorem all_faces :
    (Finset.univ : Finset (Fin 4)).powersetCard 3 = Finset.univ.image face := by
  decide +kernel

private theorem induce_univ (A : Finset (Finset (Fin 4))) :
    A.hypergraphInduce Finset.univ = A := by
  ext e
  simp [Finset.hypergraphInduce]

private theorem univ_of_four {S : Finset (Fin 4)} (hS : S.card = 4) :
    S = Finset.univ := by
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hS])

theorem clean_iff_card (A : Finset (Finset (Fin 4))) :
    CleanOn A Finset.univ ↔ A.card ≠ 1 ∧ A.card ≠ 4 := by
  constructor
  · intro h
    simpa only [induce_univ] using h Finset.univ (Finset.Subset.rfl) (by decide)
  · intro h S _ hS
    obtain rfl := univ_of_four hS
    simpa only [induce_univ] using h

theorem singleFour_eq (A : Finset (Finset (Fin 4))) :
    W390.singleFour A = if A.card = 1 then {Finset.univ} else ∅ := by
  ext S
  rw [W390.mem_singleFour]
  by_cases h : A.card = 1
  · rw [if_pos h, Finset.mem_singleton]
    constructor
    · exact fun hs => univ_of_four hs.1
    · rintro rfl
      exact ⟨by decide, (congrArg Finset.card (induce_univ A)).trans h⟩
  · rw [if_neg h]
    constructor
    · rintro ⟨hc, he⟩
      obtain rfl := univ_of_four hc
      exact (h ((congrArg Finset.card (induce_univ A)).symm.trans he)).elim
    · intro hn
      exact (Finset.notMem_empty S hn).elim

variable {V : Type*} [Fintype V]

theorem face_weight_mul (c : V → Fin 4) (i : Fin 4) :
    weight c (face i) * Fintype.card (Fiber c i) = weight c Finset.univ := by
  exact Finset.prod_erase_mul Finset.univ (fun j => Fintype.card (Fiber c j)) (Finset.mem_univ i)

theorem face_weight_eq_div (c : V → Fin 4) (i : Fin 4) (hi : 0 < Fintype.card (Fiber c i)) :
    weight c (face i) = weight c Finset.univ / Fintype.card (Fiber c i) := by
  rw [← face_weight_mul c i, Nat.mul_div_cancel _ hi]

/-- The face opposite a largest class is a cheapest face to edit. -/
theorem min_face_weight (c : V → Fin 4) (m : Fin 4) (hm : 0 < Fintype.card (Fiber c m))
    (largest : ∀ i, Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m)) (i : Fin 4) :
    weight c (face m) ≤ weight c (face i) := by
  by_contra! smaller
  have strict := Nat.mul_lt_mul_of_pos_right smaller hm
  rw [face_weight_mul c m, ← face_weight_mul c i] at strict
  exact (not_lt_of_ge (Nat.mul_le_mul_left (weight c (face i)) (largest i))) strict

/-- In a bad four-vertex template every clean uniform target changes at least one face. -/
theorem weighted_lower (c : V → Fin 4) (m : Fin 4) (hm : 0 < Fintype.card (Fiber c m))
    (largest : ∀ i, Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m))
    (A B : Finset (Finset (Fin 4))) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hB : B ⊆ Finset.univ.powersetCard 3) (bad : A.card = 1 ∨ A.card = 4)
    (clean : CleanOn B Finset.univ) : weight c (face m) ≤ weightedCost c A B := by
  have distinct : A ≠ B := by
    intro equal
    have ok := (clean_iff_card B).mp clean
    rw [← equal] at ok
    exact bad.elim ok.1 ok.2
  have difference : (edits A B).Nonempty := by
    by_contra absent
    apply distinct
    ext e
    constructor
    · intro ha
      by_contra hb
      exact absent ⟨e, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hb⟩))⟩
    · intro hb
      by_contra ha
      exact absent ⟨e, Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hb,ha⟩))⟩
  obtain ⟨e, he⟩ := difference
  have face_mem : e ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    rcases Finset.mem_union.mp he with h | h
    · exact hA (Finset.mem_sdiff.mp h).1
    · exact hB (Finset.mem_sdiff.mp h).1
  rw [all_faces] at face_mem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp face_mem
  calc
    weight c (face m) ≤ weight c (face i) := min_face_weight c m hm largest i
    _ = ∑ e ∈ ({face i} : Finset (Finset (Fin 4))), weight c e := by simp
    _ ≤ weightedCost c A B := Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr he)

variable [DecidableEq V]

/-- Lower edit cost against any clean uniform target, including targets that split color classes. -/
theorem lower (c : V → Fin 4) (pos : ∀ i, 0 < Fintype.card (Fiber c i)) (m : Fin 4)
    (largest : ∀ i, Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m))
    (A : Finset (Finset (Fin 4))) (G : Finset (Finset V)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (hG : G ⊆ Finset.univ.powersetCard 3) (bad : A.card = 1 ∨ A.card = 4)
    (clean : CleanOn G Finset.univ) : weight c (face m) ≤ W390.editCost (pull c A) G := by
  change _ ≤ (pull c A \ G).card + (G \ pull c A).card
  rw [← edits_card]
  exact clean_repair_lower c pos A G hA hG clean _
    (fun B hB hc => weighted_lower c m (pos m) largest A B hA hB bad hc)

/-- The obstruction count is the product of the four class sizes for the one-edge base. -/
theorem bad_count (c : V → Fin 4) (pos : ∀ i, 0 < Fintype.card (Fiber c i))
    (A : Finset (Finset (Fin 4))) (hA : A ⊆ Finset.univ.powersetCard 3) :
    (W390.singleFour (pull c A)).card = if A.card = 1 then weight c Finset.univ else 0 := by
  by_cases h : A.card = 1
  · rw [if_pos h]
    exact W390BlowupCounts.unique_single_count c pos A hA Finset.univ (by simp [singleFour_eq, h])
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hs
    have projected := ((W390BlowupCounts.mem_single_pull c A hA S).mp hs).2
    simpa [singleFour_eq, h] using projected

end W390FourPart
