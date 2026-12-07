import FiniteCardinalReservoirs
import SeparatedFiniteImages

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- An edge of a rayless graph belongs to a finite list at one of its endpoints.
This proof pastes finite lists over components. Restoring a vertex adds one name
to each previously constructed list. -/
theorem finite_edge_lists_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ F : V → Finset V, ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y := by
  classical
  let P (S : Set V) := ∃ F : V → Finset V,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → y ∈ F x ∨ x ∈ F y
  have components : ClosedUnderComponents G P := by
    intro S good
    choose F cover using good
    let H := G.induce S
    let f (x : V) := if hx : x ∈ S then F (H.connectedComponentMk ⟨x,hx⟩) x else ∅
    refine ⟨f,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have same := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show H.Adj a b from edge)
    have ax : x ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    have fx : f x = F (H.connectedComponentMk a) x := by simp [f,hx,a]
    have fy : f y = F (H.connectedComponentMk b) y := by simp [f,hy,b]
    rw [fx,fy,← same]
    exact cover (H.connectedComponentMk a) x ax y by' edge
  have restore (S : Set V) (v : V) (ih : P (S \ {v})) : P S := by
    obtain ⟨F,cover⟩ := ih
    refine ⟨fun x => insert v (F x),?_⟩
    intro x hx y hy edge
    by_cases xv : x = v
    · exact Or.inr (by simp [xv])
    by_cases yv : y = v
    · exact Or.inl (by simp [yv])
    exact (cover x ⟨hx,xv⟩ y ⟨hy,yv⟩ edge).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  obtain ⟨F,cover⟩ := rayless_component_induction G rayless P components restore Set.univ
  exact ⟨F,fun x y => cover x trivial y trivial⟩

/-- Two reservoirs may have different infinite target sizes. When the cardinal
of the smaller row is below the larger target's cofinality, a single independent
set retains the full size of the small row and the requested size of the large one. -/
theorem independent_mixed_pair_of_cofinality_gap {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (A B : Set V) (κ : Cardinal) (inf : ℵ₀ ≤ #A) (gap : #A < κ.ord.cof) (large : κ ≤ #B) :
    ∃ S : Set V, G.IsIndepSet S ∧ #A ≤ #(S ∩ A : Set V) ∧ κ ≤ #(S ∩ B : Set V) := by
  have one (T : Set V) (c : Cardinal) (infinite : ℵ₀ ≤ c) (plenty : c ≤ #T) :
      ∃ X : Set V, X ⊆ T ∧ G.IsIndepSet X ∧ c ≤ #X := by
    obtain ⟨S,ind,hit⟩ := independently_hit_finite_reservoirs_in_full_cardinality infinite G rayless
      (fun _ : Unit => T) (fun _ => plenty)
    exact ⟨S ∩ T,fun _ h => h.2,ind.mono (fun _ h => h.1),hit ()⟩
  obtain ⟨A',subA,ia,ca⟩ := one A (#A) inf le_rfl
  obtain ⟨B',subB,ib,cb⟩ := one B κ (inf.trans (gap.le.trans (Ordinal.cof_ord_le κ))) large
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  obtain ⟨C,D,sc,sd,cc,cd,apart⟩ := cross_free_rows_of_cofinality_gap A' B' κ (inf.trans ca)
    ((Cardinal.mk_le_mk_of_subset subA).trans_lt gap) cb F
  refine ⟨C ∪ D,(isIndepSet_iff G).mpr ?_,(ca.trans cc).trans (Cardinal.mk_le_mk_of_subset ?_),
    cd.trans (Cardinal.mk_le_mk_of_subset ?_)⟩
  · intro x hx y hy ne edge
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (isIndepSet_iff G).mp ia (sc hx) (sc hy) ne edge
    · exact (cover x y edge).elim (apart x hx y hy).2.1 (apart x hx y hy).2.2
    · exact (cover y x edge.symm).elim (apart y hy x hx).2.1 (apart y hy x hx).2.2
    · exact (isIndepSet_iff G).mp ib (sd hx) (sd hy) ne edge
  · exact fun _ h => ⟨Or.inl h,subA (sc h)⟩
  · exact fun _ h => ⟨Or.inr h,subB (sd h)⟩

end OrdinalRay

#print axioms OrdinalRay.finite_edge_lists_of_rayless
#print axioms OrdinalRay.independent_mixed_pair_of_cofinality_gap
