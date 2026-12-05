import W390BoundaryEquality
import W390MiddleCases
import W390WeightedMinimum

/-! The secondary gap at exact minimum boundary cost. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

/-- At primary cost 122974560, every clean graph either attains the secondary optimum
or pays at least 421538112 on triples containing exactly one heavy vertex. -/
theorem secondary_cost_gap (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H) (cost : layerCost H 2 = 122974560) :
    layerCost H 1 = 353551860 ∨ 421538112 ≤ layerCost H 1 := by
  let e := W390FaceLaw.bit H
  have law : W390LinkVC.CleanLaw e := W390FaceLaw.law_of_clean_samples H hH Finset.univ
    ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun i : Vertex => i) Finset.mem_univ
  have profile := equal_profile_of_graph H hH hc fixed cost
  rw [middle_cost_eq_rows H hH, sum_six]
  change MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2)
    (middleMask e 3) (middleMask e 4) (middleMask e 5))
  rcases profile with h | h | h | h | h | h | h | h
  · exact profile_gap_0 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_1 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_2 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_3 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_4 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_5 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_6 e law h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact profile_gap_7 e law h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Independent lower bound for the secondary cost at the primary minimum. -/
theorem secondary_minimum (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H) (cost : layerCost H 2 = 122974560) :
    353551860 ≤ layerCost H 1 := by
  rcases secondary_cost_gap H hH hc fixed cost with h | h
  · exact h.ge
  · exact Nat.le_trans (by decide : 353551860 ≤ 421538112) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The same attainer realizes each of the three lower coefficients. -/
theorem minimizing_layers :
    layerCost minimizingGraph 0 = 420681960 ∧ layerCost minimizingGraph 1 = 353551860 ∧
    layerCost minimizingGraph 2 = 122974560 ∧ layerCost minimizingGraph 3 = 0 := by decide +kernel

end W390WeightedBoundary
