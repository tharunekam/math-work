import LexSumSubsetType
import RayMapEmbedding
import ShortOrdinalTail

/-! Reflection of ordinal graph partition relations across short right summands. -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph

/-- If a short right tail cannot turn a proper prefix of α into α, positivity
at α+β forces positivity at α. Extend each graph by isolated right vertices. -/
theorem at_left_of_at_add {α β : Ordinal.{0}}
    (short : ∀ a < α, a + β < α) (good : HasPathOrIndepSetOfType (α + β)) :
    HasPathOrIndepSetOfType α := by
  intro G
  let X := α.ToType ⊕ₗ β.ToType
  let l : α.ToType ↪ X := ⟨fun x => toLex (Sum.inl x), fun _ _ e => Sum.inl.inj e⟩
  let r : β.ToType → X := fun y => toLex (Sum.inr y)
  have size : typeLT X = α + β := by
    rw [OMA.Erdos601EHM.typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  rcases OMA.Erdos601EHM.hasPathOrIndep_of_orderIso size good (G.map l) with
    path | ⟨S, independent, full⟩
  · exact Or.inl ((hasRay_map_embedding_iff G l).mp path)
  · let A := l ⁻¹' S
    let B := r ⁻¹' S
    have pieces : typeLT S = typeLT A + typeLT B := lex_sum_subset_type S
    have smallB : typeLT B ≤ β := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have within : typeLT A ≤ α := (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
    have reaches : α ≤ typeLT A + β := calc
      α ≤ α + β := le_self_add
      _ = typeLT A + typeLT B := full.symm.trans pieces
      _ ≤ typeLT A + β := add_le_add_right smallB _
    refine Or.inr ⟨A, (isIndepSet_iff G).mpr ?_, le_antisymm within
      (le_of_not_gt fun h => (short _ h).not_ge reaches)⟩
    intro x hx y hy ne edge
    exact (isIndepSet_iff _).mp independent hx hy (l.injective.ne ne)
      ((SimpleGraph.map_adj_apply (f := l)).mpr edge)

/-- For every additively principal κ, appending any β<κ cannot repair a
negative instance at a multiple of κ. -/
theorem at_multiple_of_at_add_short {κ γ β : Ordinal.{0}}
    (closed : Ordinal.IsPrincipal (· + ·) κ) (small : β < κ)
    (good : HasPathOrIndepSetOfType (κ * γ + β)) :
    HasPathOrIndepSetOfType (κ * γ) :=
  at_left_of_at_add (fun _ h => small_tail_below_multiple closed h small) good

end OrdinalRay

#print axioms OrdinalRay.at_left_of_at_add
#print axioms OrdinalRay.at_multiple_of_at_add_short
