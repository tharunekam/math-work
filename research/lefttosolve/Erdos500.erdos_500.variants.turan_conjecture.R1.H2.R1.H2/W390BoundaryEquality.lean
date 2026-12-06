import W390WeightedBoundary

/-! Equality profiles and the first gap for the weighted one-light boundary of the nine-vertex witness. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The eight possible ordered row profiles at the minimum boundary cost. -/
abbrev EqualProfile (a b c d : Fin 1024) :=
  (a = 72 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 445 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 487 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 658 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 914 ∧ d = 72) ∨
  (a = 492 ∧ b = 658 ∧ c = 914 ∧ d = 126) ∨
  (a = 492 ∧ b = 694 ∧ c = 950 ∧ d = 121) ∨
  (a = 492 ∧ b = 914 ∧ c = 914 ∧ d = 121)

private def row0 : Fin 7 → Fin 1024 := ![72,420,445,487,492,840,932]
private def row1 : Fin 3 → Fin 1024 := ![658,694,914]
private def row2 : Fin 5 → Fin 1024 := ![438,658,822,914,950]
private def row3 : Fin 5 → Fin 1024 := ![57,72,121,126,127]

private theorem screen0 : ∀ m : Fin 1024, RowLegal m → rowCost 0 m < 124089408 →
    ∃ i : Fin 7, row0 i = m := by decide +kernel

private theorem screen1 : ∀ m : Fin 1024, RowLegal m → rowCost 1 m < 124089408 →
    ∃ i : Fin 3, row1 i = m := by decide +kernel

private theorem screen2 : ∀ m : Fin 1024, RowLegal m → rowCost 2 m < 124089408 →
    ∃ i : Fin 5, row2 i = m := by decide +kernel

private theorem screen3 : ∀ m : Fin 1024, RowLegal m → rowCost 3 m < 124089408 →
    ∃ i : Fin 5, row3 i = m := by decide +kernel

private abbrev fourCost (a b c d : Fin 1024) := rowCost 0 a + rowCost 1 b + rowCost 2 c + rowCost 3 d

private theorem screened_costs : ∀ (i : Fin 7) (j : Fin 3) (k l : Fin 5),
    122974560 ≤ fourCost (row0 i) (row1 j) (row2 k) (row3 l) →
    fourCost (row0 i) (row1 j) (row2 k) (row3 l) < 124089408 →
    fourCost (row0 i) (row1 j) (row2 k) (row3 l) = 122974560 ∧
      EqualProfile (row0 i) (row1 j) (row2 k) (row3 l) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals decide +kernel

private theorem classify_below_next (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H)
    (cheap : (∑ t ∈ boundaryEdits H, boundaryWeight t) < 124089408) :
    (∑ t ∈ boundaryEdits H, boundaryWeight t) = 122974560 ∧
      EqualProfile (rowMask (W390FaceLaw.bit H) 0) (rowMask (W390FaceLaw.bit H) 1)
        (rowMask (W390FaceLaw.bit H) 2) (rowMask (W390FaceLaw.bit H) 3) := by
  let e := W390FaceLaw.bit H
  let m := rowMask e
  have law : W390LinkVC.CleanLaw e := W390FaceLaw.law_of_clean_samples H hH Finset.univ
    ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun i : Vertex => i) Finset.mem_univ
  have sumEq : (∑ t ∈ boundaryEdits H, boundaryWeight t) = fourCost (m 0) (m 1) (m 2) (m 3) := by
    simpa only [Fin.sum_univ_four] using cost_eq_rows H hH
  have lower := minimum_boundary_cost H hH hc fixed
  rw [sumEq] at cheap lower
  have small : rowCost 0 (m 0) + rowCost 1 (m 1) + rowCost 2 (m 2) + rowCost 3 (m 3) < 124089408 := cheap
  obtain ⟨i, hi⟩ := screen0 (m 0) (clean_row H law fixed 0) (by omega)
  obtain ⟨j, hj⟩ := screen1 (m 1) (clean_row H law fixed 1) (by omega)
  obtain ⟨k, hk⟩ := screen2 (m 2) (clean_row H law fixed 2) (by omega)
  obtain ⟨l, hl⟩ := screen3 (m 3) (clean_row H law fixed 3) (by omega)
  have classified := screened_costs i j k l
  rw [hi, hj, hk, hl] at classified
  exact ⟨sumEq.trans (classified lower cheap).1, (classified lower cheap).2⟩

/-- A minimizer has one of the eight enumerated ordered profiles. -/
theorem equal_profile_of_graph (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H)
    (cost : (∑ t ∈ boundaryEdits H, boundaryWeight t) = 122974560) :
    EqualProfile (rowMask (W390FaceLaw.bit H) 0) (rowMask (W390FaceLaw.bit H) 1)
      (rowMask (W390FaceLaw.bit H) 2) (rowMask (W390FaceLaw.bit H) 3) :=
  (classify_below_next H hH hc fixed (by rw [cost]; decide)).2

/-- Any strictly greater one-light boundary cost is already at least 124089408. -/
theorem boundary_cost_gap (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H) :
    (∑ t ∈ boundaryEdits H, boundaryWeight t) = 122974560 ∨
      124089408 ≤ ∑ t ∈ boundaryEdits H, boundaryWeight t := by
  by_cases cheap : (∑ t ∈ boundaryEdits H, boundaryWeight t) < 124089408
  · exact Or.inl (classify_below_next H hH hc fixed cheap).1
  · exact Or.inr (le_of_not_gt cheap)

end W390WeightedBoundary
