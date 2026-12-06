import RamseyRobustLocalRankLocks

namespace Erdos165.MixedLabelRankPools

open Erdos165.SignedPartialSplitting
open Erdos165.CrossAugmentedSplitting
open Erdos165.RobustLocalRankLocks

variable {V : Type*} [DecidableEq V]

/-- A local independent set can use mixed labels. If every remaining
split vertex can use one common label without meeting the local set,
the deletion cost bounds its size. The pool Z may include the
label-dependent incompatible vertices in addition to the closed pool. -/
theorem mixed_local_capacity (E : V → V → Prop) (W X Y Z : Finset V)
    (c : V → V → Bool) (i : Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (D : Finset (V × Bool))
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z)
    (hD : D ⊆ splitVertices W X Y)
    (hDi : Independent (augRel E X c) D)
    (hDZ : ∀ p ∈ D, p.1 ∈ Z)
    (hclose : ∀ p ∈ D, ∀ v ∈ W, E p.1 v → v ∈ Z)
    (hcompat : ∀ p ∈ D, ∀ v ∈ W \\ Z, v ∈ X →
      ¬ augRel E X c p (v,i))
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hsafe : RankLE (augRel E X c) (splitVertices W X Y) a) :
    D.card ≤ r := by
  classical
  obtain ⟨I,hI,hi,hcard⟩ :=
    antineighborhood_witness E W Z a r cost hc hZ hr hsmall
  let f : V → V × Bool := fun v => (v, if v ∈ X then i else false)
  let J := I.image f
  have hJ : J ⊆ splitVertices W X Y := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hv)
    have hvY : v ∈ W \\ Y := Finset.mem_sdiff.mpr
      ⟨hvW,fun h => hvZ (hY h)⟩
    change (v, if v ∈ X then i else false) ∈ splitVertices W X Y
    by_cases hvX : v ∈ X
    · rw [if_pos hvX]
      cases i
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨v,hvY,rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hvX,rfl⟩))
    · rw [if_neg hvX]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨v,hvY,rfl⟩))
  have hJi : Independent (augRel E X c) J := by
    intro p hp q hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    change ¬ augRel E X c (u, if u ∈ X then i else false)
      (v, if v ∈ X then i else false)
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · simp [augRel,huX,hvX]
    · simp only [augRel,huX,hvX,if_true,if_false]
      exact fun h => hi u hu v hv h.1
    · simp only [augRel,huX,hvX,if_true,if_false]
      exact fun h => hi v hv u hu h.1
    · simp only [augRel,huX,hvX,if_true,if_false]
      exact hi u hu v hv
  have hcross : ∀ p ∈ D, ∀ q ∈ J, ¬ augRel E X c p q := by
    intro p hp q hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hv)
    change ¬ augRel E X c p (v, if v ∈ X then i else false)
    by_cases hvX : v ∈ X
    · rw [if_pos hvX]
      exact hcompat p hp v (hI hv) hvX
    · rw [if_neg hvX]
      have hn : ¬ E p.1 v := fun he => hvZ (hclose p hp v hvW he)
      by_cases hpX : p.1 ∈ X
      · simp only [augRel,hpX,hvX,if_true,if_false]
        exact fun h => hn h.1
      · simp only [augRel,hpX,hvX,if_true,if_false]
        exact hn
  have hd : Disjoint D J := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpD hpJ
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hpJ
    have hvZ := (Finset.mem_sdiff.mp (hI hv)).2
    apply hvZ
    have he' : v = p.1 := congrArg Prod.fst he
    rw [he']
    exact hDZ p hpD
  have hU : D ∪ J ⊆ splitVertices W X Y := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hD hp
    · exact hJ hp
  have hUi : Independent (augRel E X c) (D ∪ J) := by
    intro p hp q hq he
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hq with hq | hq
      · exact hDi p hp q hq he
      · exact hcross p hp q hq he
    · rcases Finset.mem_union.mp hq with hq | hq
      · exact hcross q hq p hp (aug_symm E X c hE _ _ he)
      · exact hJi p hp q hq he
  have hJcard : J.card = I.card := by
    unfold J
    exact Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h)
  have hbound := hsafe (D ∪ J) hU hUi
  rw [Finset.card_union_of_disjoint hd,hJcard] at hbound
  omega

/-- No incompatible split vertex remains if the deletion pool contains
the whole split set. In this case mixed-label improvements need no
extra compatibility hypothesis. -/
theorem mixed_capacity_all_split_in_pool (E : V → V → Prop)
    (W X Y Z : Finset V) (c : V → V → Bool) (a r : ℕ)
    (cost : ℕ → ℕ) (D : Finset (V × Bool))
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z) (hX : X ⊆ Z)
    (hD : D ⊆ splitVertices W X Y)
    (hDi : Independent (augRel E X c) D)
    (hDZ : ∀ p ∈ D, p.1 ∈ Z)
    (hclose : ∀ p ∈ D, ∀ v ∈ W, E p.1 v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hsafe : RankLE (augRel E X c) (splitVertices W X Y) a) :
    D.card ≤ r := by
  apply mixed_local_capacity E W X Y Z c false a r cost D hE hc hZ hY
    hD hDi hDZ hclose _ hr hsmall hsafe
  intro p hp v hv hvX
  exact False.elim ((Finset.mem_sdiff.mp hv).2 (hX hvX))

end Erdos165.MixedLabelRankPools

#print axioms Erdos165.MixedLabelRankPools.mixed_local_capacity
#print axioms Erdos165.MixedLabelRankPools.mixed_capacity_all_split_in_pool
