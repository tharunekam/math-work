import ShortComponentReduction
import RegularCardinalDegreeCore

/-! # Large components of smaller order type -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph Set
open scoped Cardinal

/-- On a fixed full suborder composed of short components, the regular
degree estimate survives deletion of an arbitrary finite component family. -/
theorem large_components_carry_full_on_fixed_suborder {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (η : Ordinal.{0}) (tail : HasPathOrIndepSetOfType ((ω ^ η) % κ.ord))
    (absent : ω ^ η ∉ independentSpectrum G) (S : Set V) (full : typeLT S = ω ^ η)
    (short : ∀ k : (G.induce S).ConnectedComponent, typeLT k.supp < ω ^ η)
    (F : Finset (G.induce S).ConnectedComponent) :
    typeLT ({v : S | (G.induce S).connectedComponentMk v ∉ F ∧
      κ ≤ #(((G.induce S).connectedComponentMk v).supp)} : Set S) = ω ^ η := by
  classical
  let H := G.induce S
  let U : Set S := Set.univ \ (⋃ k ∈ F, k.supp)
  have huge : typeLT U = ω ^ η := OMA.Erdos601EHM.typeLT_sdiff_of_lt_omega0_opow
    (OMA.Erdos601EHM.typeLT_univ.trans full)
    (OMA.Erdos601EHM.omega0_opow_biUnion_finset_lt (F := F) (A := fun k => k.supp) (fun k _ => short k))
  have noH : ¬ HasRay H := rayless_comap G rayless Subtype.val Subtype.val_injective
  have missH : ω ^ η ∉ independentSpectrum H := fun h => absent
    (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) h)
  let hi : Set U := {v | κ ≤ #((H.induce U).neighborSet v)}
  have fullHi : typeLT hi = ω ^ η := regular_large_degree_vertices_full reg η tail (H.induce U)
    (rayless_comap H noH Subtype.val Subtype.val_injective) huge
    (fun h => missH (spectrum_comap_subset H (Subtype.val : U → S) (fun _ _ h => h) h))
  let target : Set S := {v | H.connectedComponentMk v ∉ F ∧ κ ≤ #((H.connectedComponentMk v).supp)}
  have sub : (Subtype.val : U → S) '' hi ⊆ target := by
    rintro _ ⟨x,hx,rfl⟩
    let k := H.connectedComponentMk x.val
    have member : x.val ∈ k.supp := rfl
    have avoids : k ∉ F := fun hk =>
      x.property.2 (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,member⟩⟩)
    let e : (H.induce U).neighborSet x ↪ k.supp :=
      ⟨fun y => ⟨y.val.val,k.mem_supp_of_adj_mem_supp member (show H.Adj x.val y.val.val from y.property)⟩,
        fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v : k.supp => v.val) eq))⟩
    exact ⟨avoids,(show κ ≤ #((H.induce U).neighborSet x) from hx).trans (Cardinal.mk_le_of_injective e.injective)⟩
  change typeLT target = ω ^ η
  apply le_antisymm ((Ordinal.type_set_le target).trans_eq full)
  have lower := OMA.Erdos601EHM.typeLT_mono_subset sub
  rwa [OMA.Erdos601EHM.typeLT_image_strictMono (show StrictMono (Subtype.val : U → S) from fun _ _ h => h),fullHi] at lower

/-- In a principal counterexample, a full suborder splits into short
connected components. Outside any prescribed finite family, the components
of cardinality at least κ still carry the entire order type whenever κ is
regular and the κ-remainder is positive. -/
theorem short_components_of_large_cardinality_carry_full_type {V : Type} [LinearOrder V]
    [WellFoundedLT V] (G : SimpleGraph V) (rayless : ¬ HasRay G)
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (η : Ordinal.{0}) (inf : ω ≤ ω ^ η)
    (tail : HasPathOrIndepSetOfType ((ω ^ η) % κ.ord)) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) :
    ∃ S : Set V, typeLT S = ω ^ η ∧ (∀ k : (G.induce S).ConnectedComponent, typeLT k.supp < ω ^ η) ∧
      ∀ F : Finset (G.induce S).ConnectedComponent,
        typeLT ({v : S | (G.induce S).connectedComponentMk v ∉ F ∧
          κ ≤ #(((G.induce S).connectedComponentMk v).supp)} : Set S) = ω ^ η := by
  classical
  obtain ⟨S,full,short⟩ := full_suborder_with_short_components G rayless η inf size
  refine ⟨S,full,short,fun F => ?_⟩
  exact large_components_carry_full_on_fixed_suborder G rayless reg η tail absent S full short F

end OrdinalRay

#print axioms OrdinalRay.large_components_carry_full_on_fixed_suborder
#print axioms OrdinalRay.short_components_of_large_cardinality_carry_full_type
