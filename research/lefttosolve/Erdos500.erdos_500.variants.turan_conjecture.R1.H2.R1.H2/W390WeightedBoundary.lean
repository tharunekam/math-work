import W390BoundaryProfiles
import W390BoundaryNoExtension

/-! Exact lower bound for the weighted one-light/two-heavy edits. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

/-- Any clean uniform three-graph agreeing with the witness on all-heavy triples pays at
least this much on its changed one-light/two-heavy triples. -/
theorem minimum_boundary_cost (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (fixed : HeavyFixed H) :
    122974560 ≤ ∑ t ∈ boundaryEdits H, boundaryWeight t := by
  classical
  rw [cost_eq_rows H hH]
  by_contra! tooCheap
  let e := W390FaceLaw.bit H
  let m := rowMask e
  have law : W390LinkVC.CleanLaw e := W390FaceLaw.law_of_clean_samples H hH Finset.univ
    ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun i : Vertex => i) Finset.mem_univ
  have small : rowCost 0 (m 0) + rowCost 1 (m 1) + rowCost 2 (m 2) + rowCost 3 (m 3) < 122974560 := by
    simpa only [Fin.sum_univ_four] using tooCheap
  have options := short_profile
    (row_options_0 (m 0) (clean_row H law fixed 0) (by omega))
    (row_options_1 (m 1) (clean_row H law fixed 1) (by omega))
    (row_options_2 (m 2) (clean_row H law fixed 2) (by omega))
    (row_options_3 (m 3) (clean_row H law fixed 3) (by omega))
    small
  rcases options with h | h | h | h | h | h | h | h | h | h | h | h
  · exact excluded_0 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_1 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_2 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_3 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_4 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_5 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_6 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_7 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_8 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_9 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_10 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact excluded_11 H law fixed h.1 h.2.1 h.2.2.1 h.2.2.2

end W390WeightedBoundary
