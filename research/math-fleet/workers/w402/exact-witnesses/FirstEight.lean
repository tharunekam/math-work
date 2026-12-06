import RequiredLengths

namespace Erdos64.SmallWitness

open SimpleGraph

private def list8 : Nat → List Nat
  | 0 => [1, 7]
  | 1 => [0, 2, 3]
  | 2 => [1, 3, 6]
  | 3 => [1, 2, 4]
  | 4 => [3, 5]
  | 5 => [4, 6, 7]
  | 6 => [2, 5, 7]
  | 7 => [0, 5, 6]
  | _ => []

private theorem valid8 : validGraph list8 8 = true := by decide +kernel

/-- Two matching edges of a triangular prism each receive a subdivision vertex. -/
def firstEight : SimpleGraph (Fin 8) := graphOfList list8 8 valid8

instance : DecidableRel firstEight.Adj := graphOfListDecidable _ _ valid8

theorem firstEight_degrees (v : Fin 8) :
    firstEight.degree v = if v = 0 ∨ v = 4 then 2 else 3 := by
  have counts : ∀ i : Fin 8, (list8 i.val).length = if i = 0 ∨ i = 4 then 2 else 3 := by
    decide +kernel
  simpa only [firstEight, degree_graphOfList] using counts v

theorem firstEight_no_four : ¬ cycleGraph 4 ⊑ firstEight := by
  intro copy
  have test : search list8 8 3 = false := by decide +kernel
  have accepted := (search_iff list8 8 3).mpr (route_of_copy4 _ _ valid8 copy)
  exact (by decide : false ≠ true) (test.symm.trans accepted)

theorem firstEight_has_eight : cycleGraph 8 ⊑ firstEight := by
  have sends : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → firstEight.Adj i j := by
    decide +kernel
  exact ⟨⟨⟨id, fun {i j} => sends i j⟩, fun {_ _} e => e⟩⟩

/-- Order eight is attained, and a smaller graph cannot contain such a cycle. -/
theorem first_order_for_eight :
    (∀ (W : Type) [Fintype W] (G : SimpleGraph W), cycleGraph 8 ⊑ G → 8 ≤ Fintype.card W) ∧
    (∃ M : Finset (Fin 8), M.card ≤ 2 ∧
      (∀ v, 2 ≤ firstEight.degree v) ∧ (∀ v ∉ M, 3 ≤ firstEight.degree v) ∧
      (¬ cycleGraph 4 ⊑ firstEight) ∧ cycleGraph 8 ⊑ firstEight) := by
  constructor
  · exact fun _ _ _ contained => contained_order contained
  · refine ⟨{0, 4}, by decide, ?_, ?_, firstEight_no_four, firstEight_has_eight⟩
    · intro v
      rw [firstEight_degrees]
      split <;> decide
    · intro v outside
      have diff : ¬ (v = 0 ∨ v = 4) := by simpa only [Finset.mem_insert, Finset.mem_singleton] using outside
      rw [firstEight_degrees, if_neg diff]

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.firstEight_degrees
#print axioms Erdos64.SmallWitness.firstEight_no_four
#print axioms Erdos64.SmallWitness.firstEight_has_eight
#print axioms Erdos64.SmallWitness.first_order_for_eight
