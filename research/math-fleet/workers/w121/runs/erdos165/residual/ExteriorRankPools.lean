import RamseyRobustLocalRankLocks

namespace Erdos165.ExteriorRankPools

open Erdos165.SignedPartialSplitting
open Erdos165.CrossAugmentedSplitting
open Erdos165.RobustLocalRankLocks

variable {V : Type*} [DecidableEq V]

/-- An exterior monochromatic independent pool can be joined to any
independent set anticomplete to it off the split set. -/
theorem mono_pool_lift (E : V → V → Prop) (W X Y I T : Finset V)
    (c : V → Bool) (j : Bool) (hE : TriangleFree E)
    (hI : I ⊆ W \\ Y) (hT : T ⊆ W \\ Y)
    (hi : Independent E I) (ht : Independent E T)
    (hto : ∀ u ∈ T, u ∉ X)
    (hmono : ∀ u ∈ T, c u = j)
    (hdis : Disjoint I T)
    (hanti : ∀ u ∈ T, ∀ v ∈ I, v ∉ X → ¬ E u v) :
    ∃ A ⊆ splitVertices W X Y,
      Independent (augRel E X (fun _ u => c u)) A ∧
      A.card = I.card + T.card := by
  classical
  let J := I ∪ T
  have hJ : J ⊆ W \\ Y := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hI hu
    · exact hT hu
  have hJo : Independent E (J \\ X) := by
    intro u hu v hv he
    obtain ⟨huJ,huX⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvJ,hvX⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp huJ with huI | huT
    · rcases Finset.mem_union.mp hvJ with hvI | hvT
      · exact hi u huI v hvI he
      · exact hanti v hvT u huI huX (hE.symm _ _ he)
    · rcases Finset.mem_union.mp hvJ with hvI | hvT
      · exact hanti u huT v hvI hvX he
      · exact ht u huT v hvT he
  have hcompat : Compatible E X c J (!j) := by
    intro x hx hxX u hu huX he
    have hxI : x ∈ I := by
      rcases Finset.mem_union.mp hx with hxI | hxT
      · exact hxI
      · exact False.elim (hto x hxT hxX)
    rcases Finset.mem_union.mp hu with huI | huT
    · exact False.elim (hi x hxI u huI he)
    · rw [hmono u huT]
      cases j <;> decide
  obtain ⟨A,hA,hAi,hcard⟩ := global_lift E X c W Y J (!j) hJ hJo hcompat
  refine ⟨A,hA,hAi,?_⟩
  rw [hcard]
  unfold J
  exact Finset.card_union_of_disjoint hdis

theorem mono_pool_capacity (E : V → V → Prop) (W X Y I T : Finset V)
    (c : V → Bool) (j : Bool) (a : ℕ) (hE : TriangleFree E)
    (hI : I ⊆ W \\ Y) (hT : T ⊆ W \\ Y)
    (hi : Independent E I) (ht : Independent E T)
    (hto : ∀ u ∈ T, u ∉ X)
    (hmono : ∀ u ∈ T, c u = j)
    (hdis : Disjoint I T)
    (hanti : ∀ u ∈ T, ∀ v ∈ I, v ∉ X → ¬ E u v)
    (hsafe : RankLE (augRel E X (fun _ u => c u)) (splitVertices W X Y) a) :
    I.card + T.card ≤ a := by
  obtain ⟨A,hA,hAi,hcard⟩ :=
    mono_pool_lift E W X Y I T c j hE hI hT hi ht hto hmono hdis hanti
  have hb := hsafe A hA hAi
  omega

/-- A deletion-cost bound for an entire exterior pool, not just
individual critical edges. The set Z covers the puncture, the pool,
and its exterior neighbors; the monochromatic T may be any subset. -/
theorem exterior_pool_cost (E : V → V → Prop) (W X Y K Z T : Finset V)
    (c : V → Bool) (j : Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hcost : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z) (hKZ : K ⊆ Z)
    (hK : K ⊆ W \\ Y) (hKo : ∀ u ∈ K, u ∉ X)
    (hT : T ⊆ K) (ht : Independent E T)
    (hmono : ∀ u ∈ T, c u = j)
    (hclose : ∀ u ∈ K, ∀ v ∈ W, v ∉ X → E u v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hsafe : RankLE (augRel E X (fun _ u => c u)) (splitVertices W X Y) a) :
    T.card ≤ r := by
  classical
  obtain ⟨I,hI,hi,hcard⟩ :=
    antineighborhood_witness E W Z a r cost hcost hZ hr hsmall
  have hIY : I ⊆ W \\ Y := by
    intro v hv
    obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hv)
    exact Finset.mem_sdiff.mpr ⟨hvW,fun hvY => hvZ (hY hvY)⟩
  have hdis : Disjoint I T := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvI hvT
    exact (Finset.mem_sdiff.mp (hI hvI)).2 (hKZ (hT hvT))
  have hanti : ∀ u ∈ T, ∀ v ∈ I, v ∉ X → ¬ E u v := by
    intro u hu v hv hvX he
    obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hv)
    exact hvZ (hclose u (hT hu) v hvW hvX he)
  have hb := mono_pool_capacity E W X Y I T c j a hE hIY
    (fun _ hv => hK (hT hv)) hi ht (fun u hu => hKo u (hT hu))
    hmono hdis hanti hsafe
  omega

/-- If the pool has a monochromatic independent (r+1)-set under
every coloring then the deletion threshold excludes all coordinated
signings. No claim of such a pool for Ramsey-extremal graphs is made. -/
theorem vertex_ramsey_pool_unsafe (E : V → V → Prop) (W X Y K Z : Finset V)
    (c : V → Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hcost : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z) (hKZ : K ⊆ Z)
    (hK : K ⊆ W \\ Y) (hKo : ∀ u ∈ K, u ∉ X)
    (hclose : ∀ u ∈ K, ∀ v ∈ W, v ∉ X → E u v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hpool : ∃ T ⊆ K, Independent E T ∧ r < T.card ∧
      ∃ j : Bool, ∀ u ∈ T, c u = j) :
    ¬ RankLE (augRel E X (fun _ u => c u)) (splitVertices W X Y) a := by
  intro hsafe
  obtain ⟨T,hT,ht,hlarge,j,hmono⟩ := hpool
  have hb := exterior_pool_cost E W X Y K Z T c j a r cost hE hcost
    hZ hY hKZ hK hKo hT ht hmono hclose hr hsmall hsafe
  omega

end Erdos165.ExteriorRankPools

#print axioms Erdos165.ExteriorRankPools.mono_pool_lift
#print axioms Erdos165.ExteriorRankPools.mono_pool_capacity
#print axioms Erdos165.ExteriorRankPools.exterior_pool_cost
#print axioms Erdos165.ExteriorRankPools.vertex_ramsey_pool_unsafe
