import W390PullInjective

/-! A signed quartet statistic decomposes exactly over the seven six-vertex deletions. -/

namespace W390WeightedQuartets

open scoped BigOperators

def onSet {V : Type*} [DecidableEq V] (w : ℕ → ℤ) (G : Finset (Finset V)) (U : Finset V) : ℤ :=
  ∑ Q ∈ U.powersetCard 4, w (G.hypergraphInduce Q).card

def all {V : Type*} [Fintype V] [DecidableEq V] (w : ℕ → ℤ) (G : Finset (Finset V)) : ℤ :=
  onSet w G Finset.univ

/-- Passing to an injectively labeled subgraph preserves every selected quartet and its weight. -/
theorem onSet_pull {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (w : ℕ → ℤ) (G : Finset (Finset I)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : V ↪ I) (U : Finset V) :
    onSet w (W390Clone.pull f G) U = onSet w G (U.image f) := by
  classical
  unfold onSet
  rw [← Finset.map_eq_image f U, Finset.powersetCard_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro Q _
  change w (((W390Clone.pull f G).hypergraphInduce Q).card) =
    w ((G.hypergraphInduce (Q.map f)).card)
  rw [Finset.map_eq_image f Q, W390Clone.induced_card_of_injOn f G hG Q f.injective.injOn]

/-- Every quartet is contained in exactly three of the seven six-subsets. -/
theorem sum_deletions (w : ℕ → ℤ) (G : Finset (Finset (Fin 7))) :
    (∑ U ∈ (Finset.univ : Finset (Fin 7)).powersetCard 6, onSet w G U) = 3 * all w G := by
  classical
  let A := (Finset.univ : Finset (Fin 7)).powersetCard 6
  let B := (Finset.univ : Finset (Fin 7)).powersetCard 4
  let g (Q : Finset (Fin 7)) := w (G.hypergraphInduce Q).card
  have cut (U : Finset (Fin 7)) : U.powersetCard 4 = B.filter (· ⊆ U) := by
    ext Q
    simp [B, Finset.mem_powersetCard, and_comm]
  have inside (U : Finset (Fin 7)) :
      onSet w G U = ∑ Q ∈ B, if Q ⊆ U then g Q else 0 := by
    unfold onSet
    rw [cut, Finset.sum_filter]
  have mult (Q : Finset (Fin 7)) (hQ : Q ∈ B) : (A.filter (Q ⊆ ·)).card = 3 := by
    have q4 := (Finset.mem_powersetCard.mp hQ).2
    have h := Finset.card_filter_powersetCard_subset Q Finset.univ 6 (Finset.subset_univ _)
      (show Q.card ≤ 6 by omega)
    simpa only [A, Finset.card_univ, Fintype.card_fin, q4,
      show ((7 - 4 : ℕ).choose (6 - 4)) = 3 by decide] using h
  calc
    _ = ∑ U ∈ A, ∑ Q ∈ B, if Q ⊆ U then g Q else 0 :=
      Finset.sum_congr rfl fun U _ => inside U
    _ = ∑ Q ∈ B, ∑ U ∈ A, if Q ⊆ U then g Q else 0 := Finset.sum_comm
    _ = ∑ Q ∈ B, 3 * g Q := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [← Finset.sum_filter]
      simp [mult Q hQ]
    _ = _ := by
      change (∑ Q ∈ B, (3 : ℤ) * g Q) = 3 * ∑ Q ∈ B, g Q
      rw [Finset.mul_sum]

/-- A strictly negative seven-vertex value has a strictly negative six-vertex chart. -/
theorem negative_chart (w : ℕ → ℤ) (G : Finset (Finset (Fin 7)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hneg : all w G < 0) :
    ∃ f : Fin 6 ↪ Fin 7, all w (W390Clone.pull f G) < 0 := by
  classical
  let A := (Finset.univ : Finset (Fin 7)).powersetCard 6
  obtain ⟨U, hU, hbad⟩ : ∃ U ∈ A, onSet w G U < 0 := by
    by_contra! h
    have hnon : 0 ≤ ∑ U ∈ A, onSet w G U := Finset.sum_nonneg h
    rw [show (∑ U ∈ A, onSet w G U) = 3 * all w G from sum_deletions w G] at hnon
    omega
  let e : ↥U ≃ Fin 6 := Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using (Finset.mem_powersetCard.mp hU).2)
  let j : Fin 6 ↪ Fin 7 := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have image : Finset.univ.image j = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (e.symm i).property
    · intro hv
      refine Finset.mem_image.mpr ⟨e ⟨v,hv⟩, Finset.mem_univ _, ?_⟩
      change (e.symm (e ⟨v,hv⟩)).val = v
      simp only [e.symm_apply_apply]
  refine ⟨j, ?_⟩
  change onSet w (W390Clone.pull j G) Finset.univ < 0
  rw [onSet_pull w G hG j Finset.univ, image]
  exact hbad

end W390WeightedQuartets
