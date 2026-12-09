import ShortTailGraphReflection

/-! # The partition property on final segments -/

namespace OrdinalRay

open Ordinal Erdos601 Set SimpleGraph

/-- Every final segment of a positive ordinal is positive. Placing any
graph in the right block and adjoining isolated vertices on the left
preserves it as the right section of a full independent set. -/
theorem at_right_of_at_add (α β : Ordinal.{0}) (good : HasPathOrIndepSetOfType (α + β)) :
    HasPathOrIndepSetOfType β := by
  intro G
  let X := α.ToType ⊕ₗ β.ToType
  let l : α.ToType → X := fun x => toLex (Sum.inl x)
  let r : β.ToType ↪ X := ⟨fun y => toLex (Sum.inr y), fun _ _ e => Sum.inr.inj e⟩
  have size : typeLT X = α + β := by
    rw [OMA.Erdos601EHM.typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  rcases OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good (G.map r) with
    path | ⟨S, independent, full⟩
  · exact Or.inl ((hasRay_map_embedding_iff G r).mp path)
  · let A := l ⁻¹' S
    let B := r ⁻¹' S
    have pieces : typeLT S = typeLT A + typeLT B := lex_sum_subset_type S
    have smallA : typeLT A ≤ α := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have smallB : typeLT B ≤ β := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have back : β ≤ typeLT B := by
      apply le_of_not_gt
      intro erased
      have less : typeLT S < α + β := pieces.trans_lt
        ((add_le_add_left smallA _).trans_lt (add_lt_add_right erased _))
      exact less.ne full
    refine Or.inr ⟨B, (isIndepSet_iff G).mpr ?_, le_antisymm smallB back⟩
    intro x hx y hy ne edge
    exact (isIndepSet_iff _).mp independent hx hy (r.injective.ne ne)
      ((SimpleGraph.map_adj_apply (f := r)).mpr edge)

/-- A negative middle block propagates across both an arbitrary prefix and
a tail shorter than its principal scale, for every nonzero or zero index. -/
theorem not_at_prefix_and_short_tail {κ γ δ : Ordinal.{0}}
    (closed : Ordinal.IsPrincipal (· + ·) κ) (short : δ < κ)
    (negative : ¬ HasPathOrIndepSetOfType (κ * γ)) (prefixOrder : Ordinal.{0}) :
    ¬ HasPathOrIndepSetOfType (prefixOrder + κ * γ + δ) := by
  rw [add_assoc]
  exact fun good => negative (at_multiple_of_at_add_short closed short
    (at_right_of_at_add prefixOrder _ good))

end OrdinalRay

#print axioms OrdinalRay.at_right_of_at_add
#print axioms OrdinalRay.not_at_prefix_and_short_tail
