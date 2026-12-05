import W390FiveTrace

/-! A sixteen-vertex example attaining the four-column shattering bound. -/

namespace W390FourSharp

open W390FiveTrace

private def rowMask : Fin 16 → ℕ :=
  ![0, 49152, 41472, 63344, 35336, 52744, 43528, 65280,
    32904, 54524, 41640, 61680, 35464, 52428, 43690, 32766]

def graph (i j : Fin 16) : Bool := (rowMask i).testBit j.val

theorem graph_symmetric : ∀ i j, graph i j = graph j i := by decide +kernel

theorem graph_loopless : ∀ i, graph i i = false := by decide +kernel

/- The decision procedure short-circuits as soon as a required edge is absent. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem no_matching_rows : ∀ a b c d : Fin 16,
    ¬ (graph a b = true ∧ graph c d = true ∧ graph a c = false ∧ graph a d = false ∧
       graph b c = false ∧ graph b d = false) := by
  intro a
  fin_cases a <;> decide +kernel

theorem graph_avoids_matching : AvoidsMatching graph := no_matching_rows

/- Check the two peripheral vertices only after the four clique vertices pass. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem no_split_rows : ∀ a b c d : Fin 16,
    (graph a b = true ∧ graph a c = true ∧ graph a d = true ∧ graph b c = true ∧
      graph b d = true ∧ graph c d = true) →
    ∀ x y : Fin 16,
      ¬ (graph x y = false ∧ graph x a = true ∧ graph x b = true ∧ graph x c = false ∧
         graph x d = false ∧ graph y a = false ∧ graph y b = false ∧ graph y c = true ∧
         graph y d = true) := by
  intro a
  fin_cases a <;> decide +kernel

theorem graph_avoids_split : AvoidsSplit graph := by
  intro a b c d x y h
  obtain ⟨hab, hac, had, hbc, hbd, hcd, rest⟩ := h
  exact no_split_rows a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩ x y rest

def columns : Finset (Fin 16) := {14, 13, 11, 7}

theorem card_columns : columns.card = 4 := by decide +kernel

private def row (p q r s : Bool) : Fin 16 :=
  ⟨p.toNat + 2 * q.toNat + 4 * r.toNat + 8 * s.toNat,
   by cases p <;> cases q <;> cases r <;> cases s <;> decide⟩

private theorem row_columns : ∀ p q r s : Bool,
    graph (row p q r s) 14 = p ∧ graph (row p q r s) 13 = q ∧
    graph (row p q r s) 11 = r ∧ graph (row p q r s) 7 = s := by decide +kernel

/-- Row number encodes the selected columns in the order 14, 13, 11, 7. -/
theorem columns_shattered :
    ∀ T : Finset (Fin 16), T ⊆ columns → ∃ x : Fin 16,
      ∀ v ∈ columns, graph x v = decide (v ∈ T) := by
  intro T _
  let p := decide ((14 : Fin 16) ∈ T)
  let q := decide ((13 : Fin 16) ∈ T)
  let r := decide ((11 : Fin 16) ∈ T)
  let s := decide ((7 : Fin 16) ∈ T)
  obtain ⟨h14, h13, h11, h7⟩ := row_columns p q r s
  refine ⟨row p q r s, ?_⟩
  intro v hv
  simp only [columns, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h14
  · exact h13
  · exact h11
  · exact h7

/-- This graph attains four and every shattered family in it has cardinality at most four. -/
theorem sharp :
    (∃ S : Finset (Fin 16), S.card = 4 ∧
      ∀ T : Finset (Fin 16), T ⊆ S → ∃ x : Fin 16, ∀ v ∈ S, graph x v = decide (v ∈ T)) ∧
    (∀ S : Finset (Fin 16),
      (∀ T : Finset (Fin 16), T ⊆ S → ∃ x : Fin 16, ∀ v ∈ S, graph x v = decide (v ∈ T)) →
      S.card ≤ 4) := by
  refine ⟨⟨columns, card_columns, columns_shattered⟩, ?_⟩
  intro S hS
  by_contra! h
  exact five_columns_forbidden graph_symmetric graph_avoids_matching graph_avoids_split
    (show 5 ≤ S.card by omega) hS

end W390FourSharp
