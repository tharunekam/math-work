import SmallSquareOrders

namespace Erdos64.SmallWitness.DefectCount

open SimpleGraph
open W402.ShortCycleBound.DefectCount

private def neighbors9 : Nat → List Nat
  | 0 => [1, 7, 8]
  | 1 => [0, 2, 3]
  | 2 => [1, 3, 6]
  | 3 => [1, 2, 4]
  | 4 => [3, 5, 8]
  | 5 => [4, 6, 7]
  | 6 => [2, 5, 7]
  | 7 => [0, 5, 6]
  | 8 => [0, 4]
  | _ => []

private theorem valid9 : validGraph neighbors9 9 = true := by decide +kernel

def expandedPrism : SimpleGraph (Fin 9) := graphOfList neighbors9 9 valid9

instance : DecidableRel expandedPrism.Adj := graphOfListDecidable _ _ valid9

private def cycle9 : Fin 8 → Fin 9 := ![0,1,2,3,4,5,6,7]

theorem expandedPrism_degrees (v : Fin 9) : expandedPrism.degree v = if v = 8 then 2 else 3 := by
  have counts : ∀ v : Fin 9, (neighbors9 v.val).length = if v = 8 then 2 else 3 := by decide +kernel
  simpa only [expandedPrism, degree_graphOfList] using counts v

theorem expandedPrism_avoids_four : ¬ cycleGraph 4 ⊑ expandedPrism := by
  intro copy
  have test : search neighbors9 9 3 = false := by decide +kernel
  have answer := (search_iff neighbors9 9 3).mpr (route_of_copy4 _ _ valid9 copy)
  exact (by decide : false ≠ true) (test.symm.trans answer)

theorem expandedPrism_contains_eight : cycleGraph 8 ⊑ expandedPrism := by
  have distinct : ∀ i j : Fin 8, cycle9 i = cycle9 j → i = j := by decide +kernel
  have edges : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → expandedPrism.Adj (cycle9 i) (cycle9 j) := by decide +kernel
  exact ⟨⟨⟨cycle9, fun {i j} => edges i j⟩, fun {i j} => distinct i j⟩⟩

private def neighbors10 : Nat → List Nat
  | 0 => [1, 5, 4]
  | 1 => [0, 2, 6]
  | 2 => [1, 3, 7]
  | 3 => [2, 4, 8]
  | 4 => [3, 0, 9]
  | 5 => [0, 7, 8]
  | 6 => [1, 8, 9]
  | 7 => [5, 2, 9]
  | 8 => [6, 3, 5]
  | 9 => [7, 4, 6]
  | _ => []

private theorem valid10 : validGraph neighbors10 10 = true := by decide +kernel

def petersen : SimpleGraph (Fin 10) := graphOfList neighbors10 10 valid10

instance : DecidableRel petersen.Adj := graphOfListDecidable _ _ valid10

private def cycle10 : Fin 8 → Fin 10 := ![0,1,2,3,4,9,7,5]

theorem petersen_degrees (v : Fin 10) : petersen.degree v = 3 := by
  have counts : ∀ v : Fin 10, (neighbors10 v.val).length = 3 := by decide +kernel
  simpa only [petersen, degree_graphOfList] using counts v

theorem petersen_avoids_four : ¬ cycleGraph 4 ⊑ petersen := by
  intro copy
  have test : search neighbors10 10 3 = false := by decide +kernel
  have answer := (search_iff neighbors10 10 3).mpr (route_of_copy4 _ _ valid10 copy)
  exact (by decide : false ≠ true) (test.symm.trans answer)

theorem petersen_contains_eight : cycleGraph 8 ⊑ petersen := by
  have distinct : ∀ i j : Fin 8, cycle10 i = cycle10 j → i = j := by decide +kernel
  have edges : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → petersen.Adj (cycle10 i) (cycle10 j) := by decide +kernel
  exact ⟨⟨⟨cycle10, fun {i j} => edges i j⟩, fun {i j} => distinct i j⟩⟩

/-- For zero, one, or two degree exceptions, a square-free graph containing an eight-cycle
has at least ten, nine, or eight vertices, respectively. -/
theorem minimum_order {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) {k : ℕ} (limit : k ≤ 2) (few : M.card ≤ k)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (noFour : ¬ cycleGraph 4 ⊑ G) (eight : cycleGraph 8 ⊑ G) :
    10 - k ≤ Fintype.card V := by
  have alternatives : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases alternatives with rfl | rfl | rfl
  · have empty : M = ∅ := Finset.card_eq_zero.mp (by omega)
    exact no_mark_order G (fun v => ordinary v (by simp [empty])) noFour eight
  · obtain ⟨copy⟩ := eight
    by_cases has : M.Nonempty
    · obtain ⟨z,hz⟩ := has
      exact one_mark_order G z floor (fun v ne => ordinary v (fun hv =>
        ne (Finset.card_le_one.mp few v hv z hz))) noFour ⟨copy⟩
    · exact one_mark_order G (copy 0) floor (fun v _ => ordinary v (fun hv => has ⟨v,hv⟩)) noFour ⟨copy⟩
  · exact contained_order eight

/-- The Petersen graph and expanded prism attain the two new bounds. -/
theorem attestations :
    ((∀ v, petersen.degree v = 3) ∧ (¬ cycleGraph 4 ⊑ petersen) ∧ cycleGraph 8 ⊑ petersen) ∧
    ((∀ v, expandedPrism.degree v = if v = 8 then 2 else 3) ∧
      (¬ cycleGraph 4 ⊑ expandedPrism) ∧ cycleGraph 8 ⊑ expandedPrism) ∧
    (∃ M : Finset (Fin 8), M.card ≤ 2 ∧
      (∀ v, 2 ≤ firstEight.degree v) ∧ (∀ v ∉ M, 3 ≤ firstEight.degree v) ∧
      (¬ cycleGraph 4 ⊑ firstEight) ∧ cycleGraph 8 ⊑ firstEight) :=
  ⟨⟨petersen_degrees, petersen_avoids_four, petersen_contains_eight⟩,
   ⟨expandedPrism_degrees, expandedPrism_avoids_four, expandedPrism_contains_eight⟩,
   first_order_for_eight.2⟩

end Erdos64.SmallWitness.DefectCount

#print axioms Erdos64.SmallWitness.DefectCount.minimum_order
#print axioms Erdos64.SmallWitness.DefectCount.attestations
