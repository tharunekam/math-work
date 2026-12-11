import FiniteRowIndependentFamilies
import FinitelyEnumeratedColoring
import HajnalBoundedFreeSet
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-! # Independent finite rows on a full subfamily -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Finite unions of the local edge lists give a finite orientation of the
crossing graph when each individual row is finite. -/
theorem finite_row_edge_lists {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ T : I → Finset I, ∀ i j, (dependentRowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let T (i : I) := Finset.univ.biUnion (fun v : V i => (F ⟨i,v⟩).image Sigma.fst)
  have hit {i j : I} {x : V i} {y : V j} (edge : (⟨j,y⟩ : Sigma V) ∈ F ⟨i,x⟩) : j ∈ T i :=
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨⟨j,y⟩,edge,rfl⟩⟩
  refine ⟨T,?_⟩
  rintro i j ⟨_,x,y,edge⟩
  exact (cover _ _ edge).imp hit hit

/-- A finite-valued set mapping on any uncountable well-order has a free
subset of full cardinality, including at singular cardinals of cofinality ω. -/
theorem full_free_set_finite_map {O : Type} [LinearOrder O] [WellFoundedLT O]
    (unc : ℵ₀ < #O) (F : O → Finset O) :
    ∃ A : Set O, #A = #O ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  by_cases big : Order.succ ℵ₀ < #O
  · obtain ⟨A,size,free⟩ := hajnal_free_set_bounded ℵ₀ (#O) le_rfl big le_rfl
      (fun x => (F x : Set O)) (fun x => (Cardinal.lt_aleph0_iff_set_finite.mpr (F x).finite_toSet).le)
    exact ⟨A,le_antisymm (Cardinal.mk_set_le A) size,free⟩
  · have eq : #O = Order.succ ℵ₀ := le_antisymm (le_of_not_gt big) (Order.succ_le_of_lt unc)
    have minimum (P : O → Prop) (h : ∃ x, P x) :
        ∃ x, P x ∧ ∀ y, P y → ¬ y < x := wellFounded_lt.has_min {x | P x} h
    obtain ⟨c,proper⟩ := color_finitely_enumerated_map (fun x y : O => x < y)
      wellFounded_lt lt_trichotomy minimum (fun x => (F x).toList)
    have small : #(ℕ × List ℕ) < (#O).ord.cof := by
      rw [eq,(Cardinal.isRegular_succ (c := ℵ₀) le_rfl).cof_ord]
      exact Cardinal.mk_le_aleph0.trans_lt (Order.lt_succ ℵ₀)
    obtain ⟨_,A,_,size,same⟩ := Cardinal.infinite_pigeonhole_set
      (fun x : (Set.univ : Set O) => c x.val) (#O) (by simp) unc.le small
    refine ⟨A,le_antisymm (Cardinal.mk_set_le A) size,?_⟩
    intro x hx y hy ne hit
    exact proper x y ne (Finset.mem_toList.mpr hit) ((same hx).trans (same hy).symm)

/-- Every uncountable prescribed family of finite rows has an independent
subfamily of the full cardinality of the prescribed family. -/
theorem full_independent_finite_rows {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) (J : Set I) (unc : ℵ₀ < #J) :
    ∃ A : Set I, A ⊆ J ∧ #A = #J ∧ (dependentRowInteraction G).IsIndepSet A := by
  classical
  obtain ⟨T,cover⟩ := finite_row_edge_lists G rayless
  let O := (#J).ord.ToType
  have sz : #O = #J := by simp [O]
  let e : O ≃ J := (Cardinal.eq.mp sz).some
  let q : O ↪ I := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let F (x : O) : Finset O := ((T (q x)).preimage q q.injective.injOn)
  obtain ⟨S,full,free⟩ := full_free_set_finite_map (unc.trans_eq sz.symm) F
  refine ⟨q '' S,?_,(Cardinal.mk_image_eq q.injective).trans (full.trans sz),?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne edge
    have xy : x ≠ y := fun h => ne (congrArg q h)
    rcases cover _ _ edge with hit | hit
    · exact free x hx y hy xy (Finset.mem_preimage.mpr hit)
    · exact free y hy x hx xy.symm (Finset.mem_preimage.mpr hit)

/-- For positive finite row sizes, forcing a full-cardinality independent
family is equivalent to having at most one row or infinitely many of one size. -/
theorem finite_rows_force_full_independence_iff {I : Type} (a : I → ℕ) :
    (∀ G : SimpleGraph (Σ i, Fin (a i + 1)), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    #I ≤ 1 ∨ ∃ k : ℕ, {i | a i = k}.Infinite := by
  classical
  constructor
  · intro force
    by_cases few : ∃ k : ℕ, {i | a i = k}.Infinite
    · exact Or.inr few
    left
    have finite (k : ℕ) : {i | a i = k}.Finite := by
      by_contra infinite
      exact few ⟨k,infinite⟩
    obtain ⟨G,ray,cross⟩ := (all_finite_row_graphs_iff a).mpr finite ⊤
    obtain ⟨S,full,ind⟩ := force G ray
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    exact ind hi hj ne (by rw [cross]; exact ne)
  · rintro (tiny | many) G ray
    · have sub : (Set.univ : Set I).Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp
        (by simpa using tiny)
      exact ⟨Set.univ,by simp,fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · by_cases unc : ℵ₀ < #I
      · obtain ⟨S,_,full,ind⟩ := full_independent_finite_rows G ray Set.univ (by simpa using unc)
        exact ⟨S,by simpa using full,ind⟩
      · obtain ⟨S,inf,ind⟩ := (finite_rows_force_infinite_independence_iff a).mpr many G ray
        have large : ℵ₀ ≤ #S := le_of_not_gt (fun small => inf (Cardinal.lt_aleph0_iff_set_finite.mp small))
        exact ⟨S,le_antisymm (Cardinal.mk_set_le S) ((le_of_not_gt unc).trans large),ind⟩

end OrdinalRay

#print axioms OrdinalRay.finite_row_edge_lists
#print axioms OrdinalRay.full_free_set_finite_map
#print axioms OrdinalRay.full_independent_finite_rows
#print axioms OrdinalRay.finite_rows_force_full_independence_iff
