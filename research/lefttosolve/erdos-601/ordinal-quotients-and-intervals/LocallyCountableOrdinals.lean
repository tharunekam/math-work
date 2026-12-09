import LocallyCountableOrdinalBlocks
import UncountablePartCriterion

/-! # Partition properties of locally countable graphs -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph

/-- Local countability pulls back along an injective vertex map. -/
theorem locally_countable_comap {X Y : Type} (G : SimpleGraph Y)
    (degree : ∀ y, (G.neighborSet y).Countable) (f : X → Y) (inj : Function.Injective f)
    (x : X) : ((G.comap f).neighborSet x).Countable :=
  (degree (f x)).preimage inj

/-- A ray in the pullback along an injection maps to a ray in the graph. -/
theorem rayless_comap {X Y : Type} (G : SimpleGraph Y) (noRay : ¬ HasRay G)
    (f : X → Y) (inj : Function.Injective f) : ¬ HasRay (G.comap f) := by
  rintro ⟨g, gi, edges⟩
  exact noRay ⟨f ∘ g, inj.comp gi, edges⟩

/-- A countable positive tail can follow an arbitrary sum of ω₁ blocks
in a locally countable rayless graph. The union of the neighborhoods of all
tail vertices excludes only countably many candidates from the prefix. -/
theorem locally_countable_blocks_with_tail {I V Y : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder V] [WellFoundedLT V] [LinearOrder Y] [WellFoundedLT Y] [Countable Y]
    (size : typeLT V = ω_ 1) (good : HasPathOrIndepSetOfType (typeLT Y))
    (G : SimpleGraph ((I ×ₗ V) ⊕ₗ Y)) (degree : ∀ x, (G.neighborSet x).Countable)
    (noRay : ¬ HasRay G) : typeLT ((I ×ₗ V) ⊕ₗ Y) ∈ independentSpectrum G := by
  let l : (I ×ₗ V) → ((I ×ₗ V) ⊕ₗ Y) := fun x => toLex (Sum.inl x)
  let r : Y → ((I ×ₗ V) ⊕ₗ Y) := fun y => toLex (Sum.inr y)
  have lm : StrictMono l := fun _ _ h => Sum.Lex.inl h
  have rm : StrictMono r := fun _ _ h => Sum.Lex.inr h
  let F := l ⁻¹' (⋃ y : Y, G.neighborSet (r y))
  have tiny : F.Countable := (Set.countable_iUnion (fun y => degree (r y))).preimage lm.injective
  obtain ⟨A, freeA, avoid, fullA⟩ := full_spectrum_omega_one_rows_avoiding size (G.comap l)
    (locally_countable_comap G degree l lm.injective) F tiny
  obtain ⟨B, freeB, fullB⟩ := positive_mem_independentSpectrum (G.comap r)
    (rayless_comap G noRay r rm.injective) le_rfl good
  have before : ∀ x ∈ l '' A, ∀ y ∈ r '' B, x < y := by
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
    exact Sum.Lex.sep a b
  refine ⟨l '' A ∪ r '' B, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩) ne edge
    · exact freeA ha hb (fun eq => ne (congrArg l eq)) edge
    · exact Set.disjoint_left.mp avoid ha (Set.mem_iUnion.mpr ⟨b,edge.symm⟩)
    · exact Set.disjoint_left.mp avoid hb (Set.mem_iUnion.mpr ⟨a,edge⟩)
    · exact freeB ha hb (fun eq => ne (congrArg r eq)) edge
  · rw [OMA.Erdos601EHM.typeLT_union_le_add before, OMA.Erdos601EHM.typeLT_image_strictMono lm,
      OMA.Erdos601EHM.typeLT_image_strictMono rm, fullA, fullB, OMA.Erdos601EHM.typeLT_sumLex]

/-- For locally countable graphs on any ordinal, a positive countable remainder suffices. -/
theorem locally_countable_partition_of_remainder (α : Ordinal.{0})
    (tail : HasPathOrIndepSetOfType (α % ω_ 1))
    (G : SimpleGraph α.ToType) (degree : ∀ x, (G.neighborSet x).Countable) :
    HasRay G ∨ ∃ S : Set α.ToType, G.IsIndepSet S ∧ typeLT S = α := by
  classical
  by_cases noRay : HasRay G
  · exact Or.inl noRay
  right
  let γ := α / ω_ 1
  let δ := α % ω_ 1
  have split : ω_ 1 * γ + δ = α := Ordinal.div_add_mod _ _
  have small : δ < ω_ 1 := Ordinal.mod_lt _ (Ordinal.omega_pos 1).ne'
  let _ : Countable δ.ToType := OMA.Erdos601EHM.countable_toType_of_lt_omega1 small
  let X := (γ.ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) ⊕ₗ δ.ToType
  have size : typeLT X = α := by
    change typeLT ((γ.ToType ×ₗ (ω_ 1 : Ordinal.{0}).ToType) ⊕ₗ δ.ToType) = α
    simpa only [OMA.Erdos601EHM.typeLT_sumLex, OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType] using split
  obtain ⟨e⟩ := OMA.Erdos601EHM.exists_orderIso_toType size
  have model : typeLT X ∈ independentSpectrum (G.comap e) :=
    locally_countable_blocks_with_tail (Ordinal.type_toType _) (by simpa only [Ordinal.type_toType] using tail)
      (G.comap e) (locally_countable_comap G degree e e.injective) (rayless_comap G noRay e e.injective)
  have actual := spectrum_comap_subset G e e.strictMono model
  obtain ⟨S, free, full⟩ := actual
  exact ⟨S, free, full.trans size⟩

/-- On every limit ordinal, every locally countable graph has a ray or
an independent set of the full order type. The ordinal has no cardinality
restriction. -/
theorem locally_countable_partition_at_limit (α : Ordinal.{0}) (lim : Order.IsSuccLimit α)
    (G : SimpleGraph α.ToType) (degree : ∀ x, (G.neighborSet x).Countable) :
    HasRay G ∨ ∃ S : Set α.ToType, G.IsIndepSet S ∧ typeLT S = α := by
  apply locally_countable_partition_of_remainder α _ G degree
  let γ := α / ω_ 1
  let δ := α % ω_ 1
  have split : ω_ 1 * γ + δ = α := Ordinal.div_add_mod _ _
  have small : δ < ω_ 1 := Ordinal.mod_lt _ (Ordinal.omega_pos 1).ne'
  change HasPathOrIndepSetOfType δ
  by_cases zero : δ = 0
  · rw [zero]
    exact at_empty_ordinal
  · have sumLimit : Order.IsSuccLimit (ω_ 1 * γ + δ) := split.symm ▸ lim
    have limδ := (Ordinal.isSuccLimit_add_iff.mp sumLimit).resolve_right (fun both => zero both.1)
    exact OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit _ small limδ

end OrdinalRay

#print axioms OrdinalRay.locally_countable_comap
#print axioms OrdinalRay.rayless_comap
#print axioms OrdinalRay.locally_countable_blocks_with_tail
#print axioms OrdinalRay.locally_countable_partition_at_limit
#print axioms OrdinalRay.locally_countable_partition_of_remainder
