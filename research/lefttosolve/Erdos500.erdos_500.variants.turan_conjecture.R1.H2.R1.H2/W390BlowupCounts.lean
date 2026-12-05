import W390WeightedTransversals
import W390SixVertexObstruction
import W390PullClean

/-! Exact forbidden-four-set counts under cloning. -/

namespace W390BlowupCounts

open W390Representatives W390WeightedTransversals W390Clone

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

private theorem injective_of_forbidden (c : V → I) (A : Finset (Finset I))
    (hA : A ⊆ Finset.univ.powersetCard 3) (S : Finset V) (h₄ : S.card = 4)
    (bad : ((pull c A).hypergraphInduce S).card = 1 ∨
      ((pull c A).hypergraphInduce S).card = 4) : Set.InjOn c (↑S : Set V) := by
  by_contra not_injective
  have collision : ∃ x ∈ S, ∃ y ∈ S, c x = c y ∧ x ≠ y := by
    by_contra! absent
    exact not_injective (fun x hx y hy h => absent x hx y hy h)
  obtain ⟨x, hx, y, hy, eq, ne⟩ := collision
  rcases induced_card_of_collision c A hA S h₄ hx hy ne eq with hz | ht <;> omega

theorem mem_single_pull (c : V → I) (A : Finset (Finset I))
    (hA : A ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    S ∈ W390.singleFour (pull c A) ↔
      Set.InjOn c (↑S : Set V) ∧ S.image c ∈ W390.singleFour A := by
  constructor
  · intro hs
    obtain ⟨h₄, h₁⟩ := W390.mem_singleFour.mp hs
    have hi := injective_of_forbidden c A hA S h₄ (Or.inl h₁)
    rw [induced_card_of_injOn c A hA S hi] at h₁
    exact ⟨hi, W390.mem_singleFour.mpr ⟨(Finset.card_image_of_injOn hi).trans h₄, h₁⟩⟩
  · rintro ⟨hi, hs⟩
    obtain ⟨h₄, h₁⟩ := W390.mem_singleFour.mp hs
    exact W390.mem_singleFour.mpr ⟨(Finset.card_image_of_injOn hi).symm.trans h₄,
      (induced_card_of_injOn c A hA S hi).trans h₁⟩

private theorem induced_faces {U : Type*} [Fintype U] [DecidableEq U]
    (G : Finset (Finset U)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (S : Finset U) : G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨hg, sub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨sub, (Finset.mem_powersetCard.mp (hG hg)).2⟩

/-- Tetrahedron-freeness alone is preserved by arbitrary pullback. -/
theorem free_pull (c : V → I) (A : Finset (Finset I))
    (hA : A ⊆ Finset.univ.powersetCard 3) (hf : ¬ A.ContainsCompleteHypergraph 3 4) :
    ¬ (pull c A).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, h₄, hall⟩
  have eq : (pull c A).hypergraphInduce S = S.powersetCard 3 := by
    apply Finset.Subset.antisymm (induced_faces _ (pull_uniform c A) S)
    intro e he
    exact Finset.mem_filter.mpr ⟨hall he, (Finset.mem_powersetCard.mp he).1⟩
  have four : ((pull c A).hypergraphInduce S).card = 4 := by
    simpa only [eq, Finset.card_powersetCard, h₄] using (show (4 : ℕ).choose 3 = 4 by decide)
  have hi := injective_of_forbidden c A hA S h₄ (Or.inr four)
  have target_card := (Finset.card_image_of_injOn hi).trans h₄
  rw [induced_card_of_injOn c A hA S hi] at four
  have eq' : A.hypergraphInduce (S.image c) = (S.image c).powersetCard 3 := by
    apply Finset.eq_of_subset_of_card_le (induced_faces A hA _)
    simpa only [Finset.card_powersetCard, target_card, four] using
      (show (4 : ℕ).choose 3 ≤ 4 by decide)
  apply hf
  refine ⟨S.image c, target_card, ?_⟩
  intro e he
  have hm : e ∈ A.hypergraphInduce (S.image c) := eq'.symm ▸ he
  exact (Finset.mem_filter.mp hm).1

/-- When the unique single-edge four-set downstairs is T, the number upstairs
is the product of the sizes of its four vertex classes. -/
theorem unique_single_count (c : V → I) (positive : ∀ i, 0 < Fintype.card (Fiber c i))
    (A : Finset (Finset I)) (hA : A ⊆ Finset.univ.powersetCard 3)
    (T : Finset I) (unique : W390.singleFour A = {T}) :
    (W390.singleFour (pull c A)).card = weight c T := by
  classical
  let D := W390.singleFour (pull c A)
  have ht : T ∈ W390.singleFour A := unique.symm ▸ Finset.mem_singleton_self _
  have projection {e : Finset V} (he : e ∈ D) : e.image c = T := by
    have hp := ((mem_single_pull c A hA e).mp he).2
    rwa [unique, Finset.mem_singleton] at hp
  have cross : crossing c D = D := by
    apply Finset.filter_eq_self.mpr
    exact fun e he => ((mem_single_pull c A hA e).mp he).1
  have per (r : Choice c) : weightedSlice c D r = weight c T := by
    let lift := T.image (value r)
    have inv : Function.LeftInverse c (value r) := fun i => (r i).property
    have map_lift : lift.image c = T := by
      change (T.image (value r)).image c = T
      rw [Finset.image_image]
      have eq : (fun i => c (value r i)) = id := funext inv
      simp only [eq, Finset.image_id]
    have lift_inj : Set.InjOn c (↑lift : Set V) := by
      intro x hx y hy h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact congrArg (value r) ((inv i).symm.trans (h.trans (inv j)))
    have inD : lift ∈ D := (mem_single_pull c A hA _).mpr ⟨lift_inj, map_lift.symm ▸ ht⟩
    have chosen : r ∈ containing c lift :=
      (mem_containing c lift r).mpr (Finset.image_subset_image (f := value r) (Finset.subset_univ T))
    have only_hit (e : Finset V) (he : e ∈ D) (hr : r ∈ containing c e) : e = lift := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hxT : c x ∈ T := projection he ▸ Finset.mem_image_of_mem c hx
        exact Finset.mem_image.mpr ⟨c x, hxT,
          (mem_selected r x).mp ((mem_containing c e r).mp hr hx)⟩
      · calc
          lift.card ≤ T.card := Finset.card_image_le
          _ = e.card := (W390.mem_singleFour.mp ht).1.trans (W390.mem_singleFour.mp he).1.symm
    unfold weightedSlice
    calc
      _ = (if r ∈ containing c lift then weight c (lift.image c) else 0) := by
        apply Finset.sum_eq_single lift
        · intro e he ne
          rw [if_neg (fun hr => ne (only_hit e he hr))]
        · intro absent
          exact (absent inD).elim
      _ = _ := by rw [if_pos chosen, map_lift]
  apply Nat.eq_of_mul_eq_mul_right (card_choice_pos c positive)
  calc
    D.card * Fintype.card (Choice c) = ∑ r : Choice c, weightedSlice c D r := by
      rw [sum_weightedSlice, cross]
    _ = ∑ _r : Choice c, weight c T := Finset.sum_congr rfl (fun r _ => per r)
    _ = weight c T * Fintype.card (Choice c) := by simp [mul_comm]

open W390SixVertexObstruction

/-- The unequal witness blowup is tetrahedron-free and has exactly q⁴
single-edge four-sets when each inner class has size q. -/
theorem witness_bad_count (c : V → Vertex) (pos : ∀ i, 0 < Fintype.card (Fiber c i))
    (q : ℕ) (sizes : ∀ i ∈ exceptional, Fintype.card (Fiber c i) = q) :
    ¬ (pull c witness).ContainsCompleteHypergraph 3 4 ∧
      (W390.singleFour (pull c witness)).card = q^4 := by
  refine ⟨free_pull c witness witness_uniform witness_free, ?_⟩
  rw [unique_single_count c pos witness witness_uniform exceptional witness_singleFour]
  have card : exceptional.card = 4 := by decide +kernel
  calc
    weight c exceptional = ∏ _i ∈ exceptional, q := Finset.prod_congr rfl sizes
    _ = _ := by simp [card]

end W390BlowupCounts
