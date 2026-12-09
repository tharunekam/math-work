import LocallyCountableOrdinals
import OrdinalClassificationReduction

/-! # The locally countable ordinal partition relation -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph

/-- The registered partition alternative restricted to graphs in which
each vertex has at most countably many neighbors. -/
def LocallyCountablePartition (α : Ordinal.{0}) : Prop :=
  ∀ G : SimpleGraph α.ToType, (∀ x, (G.neighborSet x).Countable) →
    HasRay G ∨ α ∈ independentSpectrum G

theorem locally_countable_partition_on_model {X : Type} [LinearOrder X] [WellFoundedLT X]
    {α : Ordinal.{0}} (size : typeLT X = α) (good : LocallyCountablePartition α)
    (G : SimpleGraph X) (degree : ∀ x, (G.neighborSet x).Countable) :
    HasRay G ∨ α ∈ independentSpectrum G := by
  obtain ⟨e⟩ := OMA.Erdos601EHM.exists_orderIso_toType size
  rcases good (G.comap e.symm) (locally_countable_comap G degree e.symm e.symm.injective) with ray | free
  · exact Or.inl (by
      obtain ⟨g, inj, edges⟩ := ray
      exact ⟨e.symm ∘ g, e.symm.injective.comp inj, edges⟩)
  · exact Or.inr (spectrum_comap_subset G e.symm e.symm.strictMono free)

/-- Positivity for locally countable graphs on α+β forces unrestricted
positivity at the final block β whenever β is countable. -/
theorem countable_tail_of_locally_countable_sum (α β : Ordinal.{0}) [Countable β.ToType]
    (good : LocallyCountablePartition (α + β)) : HasPathOrIndepSetOfType β := by
  intro G
  let X := α.ToType ⊕ₗ β.ToType
  let l : α.ToType → X := fun x => toLex (Sum.inl x)
  let r : β.ToType ↪ X := ⟨fun y => toLex (Sum.inr y), fun _ _ e => Sum.inr.inj e⟩
  have size : typeLT X = α + β := by
    rw [OMA.Erdos601EHM.typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  have degree (x : X) : ((G.map r).neighborSet x).Countable := by
    apply (Set.countable_range r).mono
    intro y edge
    obtain ⟨_, b, _, _, eq⟩ := (SimpleGraph.map_adj r G x y).mp edge
    exact ⟨b,eq⟩
  rcases locally_countable_partition_on_model size good (G.map r) degree with ray | ⟨S, free, full⟩
  · exact Or.inl ((hasRay_map_embedding_iff G r).mp ray)
  · let A := l ⁻¹' S
    let B := r ⁻¹' S
    have split : typeLT S = typeLT A + typeLT B := lex_sum_subset_type S
    have boundA : typeLT A ≤ α := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have boundB : typeLT B ≤ β := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have eq : typeLT B = β := by
      apply le_antisymm boundB (le_of_not_gt fun less => ?_)
      exact ((split.trans_lt ((add_le_add_left boundA _).trans_lt (add_lt_add_right less _))).ne full)
    refine Or.inr ⟨B, (isIndepSet_iff G).mpr ?_, eq⟩
    intro a ha b hb ne edge
    exact free ha hb (r.injective.ne ne) ((SimpleGraph.map_adj_apply (f := r)).mpr edge)

/-- The locally countable partition relation on *every* ordinal depends
exactly on the unrestricted relation on its remainder modulo ω₁. -/
theorem locally_countable_partition_iff_remainder (α : Ordinal.{0}) :
    LocallyCountablePartition α ↔ HasPathOrIndepSetOfType (α % ω_ 1) := by
  constructor
  · intro good
    have small := Ordinal.mod_lt α (Ordinal.omega_pos 1).ne'
    let _ : Countable (α % ω_ 1).ToType := OMA.Erdos601EHM.countable_toType_of_lt_omega1 small
    apply countable_tail_of_locally_countable_sum (ω_ 1 * (α / ω_ 1)) _
    simpa only [Ordinal.div_add_mod] using good
  · exact fun good G degree => locally_countable_partition_of_remainder α good G degree

/-- Full classification for locally countable graphs. This includes all
limit ordinals and the immediate successors of multiples of ω₁. -/
theorem locally_countable_partition_criterion (α : Ordinal.{0}) :
    LocallyCountablePartition α ↔
    α % ω_ 1 = 0 ∨ α % ω_ 1 = 1 ∨ Order.IsSuccLimit (α % ω_ 1) :=
  (locally_countable_partition_iff_remainder α).trans
    (countable_ordinal_criterion _ (Ordinal.mod_lt _ (Ordinal.omega_pos 1).ne'))

end OrdinalRay

#print axioms OrdinalRay.LocallyCountablePartition
#print axioms OrdinalRay.locally_countable_partition_on_model
#print axioms OrdinalRay.countable_tail_of_locally_countable_sum
#print axioms OrdinalRay.locally_countable_partition_iff_remainder
#print axioms OrdinalRay.locally_countable_partition_criterion
