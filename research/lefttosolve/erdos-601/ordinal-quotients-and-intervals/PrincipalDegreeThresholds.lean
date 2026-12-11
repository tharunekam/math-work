import LargeShortComponents
import DegreeThresholds

/-! # Degree thresholds for principal ordinal targets -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph Erdos601 Set
open scoped Cardinal

/-- Every nonzero ordinal at most an additively principal ordinal divides
it on the left: a nonzero remainder would display it as a sum of two
strictly smaller ordinals. -/
theorem mod_eq_zero_of_le_add_principal {α β : Ordinal.{0}}
    (principal : Ordinal.IsPrincipal (· + ·) α) (pos : 0 < β) (below : β ≤ α) : α % β = 0 := by
  by_contra ne
  have split : β * (α / β) + α % β = α := Ordinal.div_add_mod _ _
  have front : β * (α / β) < α := (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr ne)).trans_eq split
  have back := (Ordinal.mod_lt α pos.ne').trans_le below
  exact (principal front back).ne split

/-- The remainder hypothesis vanishes at every cardinal no larger than
the carrier of an infinite principal ordinal. -/
theorem principal_positive_cardinal_remainder (η : Ordinal.{0}) {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (below : κ ≤ (ω ^ η).card) :
    HasPathOrIndepSetOfType ((ω ^ η) % κ.ord) := by
  have pos : 0 < κ.ord := Ordinal.omega0_pos.trans_le
    (by simpa only [← Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr infinite)
  rw [mod_eq_zero_of_le_add_principal (Ordinal.isPrincipal_add_omega0_opow η) pos (Cardinal.ord_le.mpr below)]
  exact at_empty_ordinal

/-- At *every* regular degree threshold up to the size of the carrier,
all finite internal-degree pruning stages have full order type. -/
theorem principal_degree_layers_at_every_regular_threshold {V : Type} [LinearOrder V]
    [WellFoundedLT V] (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (size : typeLT V = ω ^ η) (absent : ω ^ η ∉ independentSpectrum G)
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (below : κ ≤ (ω ^ η).card) (n : ℕ) :
    typeLT (cardinalDegreeLayers κ G n) = ω ^ η :=
  cardinalDegreeLayers_full reg η (principal_positive_cardinal_remainder η reg.aleph0_le below)
    G rayless size absent n

/-- A rayless principal counterexample of infinite size has full degree
supremum, including at singular carrier cardinalities. At a singular
cardinal the supremum need not be attained by this argument. -/
theorem principal_counterexample_degree_supremum {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (infinite : ℵ₀ ≤ (ω ^ η).card) (absent : ω ^ η ∉ independentSpectrum G) :
    (⨆ x : V, #(G.neighborSet x)) = (ω ^ η).card := by
  classical
  have cardV : #V = (ω ^ η).card := by
    simpa only [Ordinal.card_type] using congrArg Ordinal.card size
  have upper : ∀ x : V, #(G.neighborSet x) ≤ (ω ^ η).card := fun x =>
    (Cardinal.mk_subtype_le _).trans_eq cardV
  apply le_antisymm (ciSup_le' upper)
  by_contra! small
  have bounded : BddAbove (Set.range (fun x : V => #(G.neighborSet x))) := by
    refine ⟨(ω ^ η).card,?_⟩
    rintro _ ⟨x,rfl⟩
    exact upper x
  have closed := smallNeighborhoodUnions_of_uniform infinite small G
    (fun x => le_ciSup bounded x)
  have good := (small_neighborhood_partition_iff_remainder infinite (ω ^ η)).mpr
    (principal_positive_cardinal_remainder η infinite le_rfl)
  exact (small_neighborhood_partition_on_model size good G closed).elim rayless absent

/-- A single full suborder witnesses all regular thresholds at once.
After deleting any finite family of its short components, those remaining
whose size is at least the chosen threshold still carry the full type. -/
theorem principal_counterexample_component_cardinalities {V : Type} [LinearOrder V]
    [WellFoundedLT V] (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (inf : ω ≤ ω ^ η) (size : typeLT V = ω ^ η) (absent : ω ^ η ∉ independentSpectrum G) :
    ∃ S : Set V, typeLT S = ω ^ η ∧ (∀ k : (G.induce S).ConnectedComponent, typeLT k.supp < ω ^ η) ∧
      ∀ κ : Cardinal.{0}, κ.IsRegular → κ ≤ (ω ^ η).card →
        ∀ F : Finset (G.induce S).ConnectedComponent,
          typeLT ({v : S | (G.induce S).connectedComponentMk v ∉ F ∧
            κ ≤ #(((G.induce S).connectedComponentMk v).supp)} : Set S) = ω ^ η := by
  classical
  obtain ⟨S,full,short⟩ := full_suborder_with_short_components G rayless η inf size
  refine ⟨S,full,short,fun κ reg below F => ?_⟩
  apply large_components_carry_full_on_fixed_suborder G rayless reg η
    (principal_positive_cardinal_remainder η reg.aleph0_le below) absent S full short F

end OrdinalRay

#print axioms OrdinalRay.mod_eq_zero_of_le_add_principal
#print axioms OrdinalRay.principal_positive_cardinal_remainder
#print axioms OrdinalRay.principal_degree_layers_at_every_regular_threshold
#print axioms OrdinalRay.principal_counterexample_degree_supremum
#print axioms OrdinalRay.principal_counterexample_component_cardinalities
