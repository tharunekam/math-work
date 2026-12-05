import Mathlib
import Archive.Wiedijk100Theorems.FriendshipGraphs
import W18Defect
import OrderDefinition

/-!
At the equality case of the two-step count the zero-codegree graph of W18
has degree zero. Every pair of distinct vertices therefore has a unique
common neighbor. The regular case of the friendship theorem rules out degree
at least three.
-/

namespace W68MooreOrder

open SimpleGraph

theorem contains_fourCycle_at_moore_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (regular : G.IsRegularOfDegree k) (order : Fintype.card V = k * (k - 1) + 1) :
    (cycleGraph 4).IsContained G := by
  classical
  by_contra free
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have friend : Theorems100.Friendship G := by
    intro v w ne
    have budget := W18Defect.regular_defect_degree_of_c4free G free regular v
    simp only [order, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one] at budget
    have zeroZ : ((W18Defect.defectGraph G).degree v : ℤ) = 0 := by
      nlinarith only [budget]
    have zero : (W18Defect.defectGraph G).degree v = 0 := by exact_mod_cast zeroZ
    have covered : G.commonNeighbors v w ≠ ∅ := by
      intro empty
      have edge : (W18Defect.defectGraph G).Adj v w := ⟨ne, empty⟩
      have positive := Finset.card_pos.mpr
        ⟨w, ((W18Defect.defectGraph G).mem_neighborFinset v w).mpr edge⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, zero] at positive
      exact (Nat.lt_irrefl 0) positive
    have pos : 0 < Fintype.card (G.commonNeighbors v w) := by
      rw [← Set.toFinset_card, Finset.card_pos]
      simpa using Set.nonempty_iff_ne_empty.mpr covered
    exact Nat.le_antisymm (W18Counting.card_commonNeighbors_le_one G free ne) pos
  exact friend.false_of_three_le_degree regular hk

theorem not_hasOrder_moore {k : ℕ} (hk : 3 ≤ k) :
    ¬ W68RegularOrder.HasOrder k (k * (k - 1) + 1) := by
  classical
  rintro ⟨G, regular, free⟩
  exact free (contains_fourCycle_at_moore_order G hk (fun v => regular v) (Fintype.card_fin _))

#print axioms W68MooreOrder.contains_fourCycle_at_moore_order
#print axioms W68MooreOrder.not_hasOrder_moore

end W68MooreOrder
