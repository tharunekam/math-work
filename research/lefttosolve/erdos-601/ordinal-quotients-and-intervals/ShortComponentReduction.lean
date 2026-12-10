import RaylessComponentInduction
import DisjointChromaticObstructions
import LocallyCountableOrdinals

/-! # Reduction to components of smaller order type -/

namespace OrdinalRay

open Erdos601 Ordinal Set SimpleGraph

/-- Every rayless graph of infinite principal order type has a full
suborder on which all connected components have smaller order type. -/
theorem full_suborder_with_short_components {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (infinite : ω ≤ ω ^ η) (size : typeLT V = ω ^ η) :
    ∃ S : Set V, typeLT S = ω ^ η ∧ ∀ k : (G.induce S).ConnectedComponent,
      typeLT k.supp < ω ^ η := by
  classical
  by_contra missing
  let P (S : Set V) := typeLT S < ω ^ η
  have comp : ClosedUnderComponents G P := by
    intro S all
    apply lt_of_le_of_ne ((Ordinal.type_set_le S).trans_eq size)
    intro eq
    apply missing
    refine ⟨S,eq,fun k => ?_⟩
    have h : typeLT ((Subtype.val : S → V) '' k.supp) < ω ^ η := all k
    rwa [OMA.Erdos601EHM.typeLT_image_strictMono (show StrictMono (Subtype.val : S → V) from fun _ _ h => h)] at h
  have add (S : Set V) (v : V) (short : P (S \ {v})) : P S := by
    have tiny := (OMA.Erdos601EHM.typeLT_finite_lt_omega0 (Set.finite_singleton v)).trans_le infinite
    apply (OMA.Erdos601EHM.typeLT_mono_subset (s := S) (t := (S \ {v}) ∪ {v}) ?_).trans_lt
      (OMA.Erdos601EHM.omega0_opow_union_lt η short tiny)
    intro x hx
    by_cases e : x = v
    · exact Or.inr e
    · exact Or.inl ⟨hx,e⟩
  have less : typeLT (Set.univ : Set V) < ω ^ η := rayless_component_induction G rayless P comp add Set.univ
  exact less.ne (OMA.Erdos601EHM.typeLT_univ.trans size)

/-- At every infinite principal ordinal the unrestricted Erdős 601
relation is equivalent to its restriction to graphs with no connected
component of full order type. -/
theorem principal_partition_iff_short_components (η : Ordinal.{0}) (infinite : ω ≤ ω ^ η) :
    HasPathOrIndepSetOfType (ω ^ η) ↔
      ∀ (V : Type) [LinearOrder V] [WellFoundedLT V], typeLT V = ω ^ η →
        ∀ G : SimpleGraph V, (∀ k : G.ConnectedComponent, typeLT k.supp < ω ^ η) →
          HasRay G ∨ ω ^ η ∈ independentSpectrum G := by
  constructor
  · intro good V _ _ size G _
    exact OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good G
  · intro all G
    by_cases ray : HasRay G
    · exact Or.inl ray
    · obtain ⟨S,size,short⟩ := full_suborder_with_short_components G ray η infinite (Ordinal.type_toType _)
      rcases all S size (G.induce S) short with unbounded | copy
      · exact ((rayless_comap G ray Subtype.val Subtype.val_injective) unbounded).elim
      · exact Or.inr (spectrum_comap_subset G (Subtype.val : S → _) (fun _ _ h => h) copy)

/-- The full carrier of the reduction still has full order type after
discarding *any finite family* of its connected components. -/
theorem full_suborder_survives_finite_component_deletions {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (infinite : ω ≤ ω ^ η) (size : typeLT V = ω ^ η) :
    ∃ S : Set V, typeLT S = ω ^ η ∧ ∀ K : Finset (G.induce S).ConnectedComponent,
      typeLT (((Set.univ : Set S) \ (⋃ k ∈ K, k.supp)) : Set S) = ω ^ η := by
  obtain ⟨S,full,short⟩ := full_suborder_with_short_components G rayless η infinite size
  refine ⟨S,full,fun K => ?_⟩
  exact OMA.Erdos601EHM.typeLT_sdiff_of_lt_omega0_opow (OMA.Erdos601EHM.typeLT_univ.trans full)
    (OMA.Erdos601EHM.omega0_opow_biUnion_finset_lt (F := K) (A := fun k => k.supp) (fun k _ => short k))

end OrdinalRay

#print axioms OrdinalRay.full_suborder_with_short_components
#print axioms OrdinalRay.principal_partition_iff_short_components
#print axioms OrdinalRay.full_suborder_survives_finite_component_deletions
