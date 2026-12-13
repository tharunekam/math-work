import RaylessEdgeLists
import FiniteCardinalReservoirs
import SeparatedFiniteImages

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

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

#print axioms OrdinalRay.independent_mixed_pair_of_cofinality_gap
