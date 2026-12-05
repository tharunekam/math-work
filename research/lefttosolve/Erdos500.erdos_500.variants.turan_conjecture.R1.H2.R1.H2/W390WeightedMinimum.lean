import W390WeightedBoundary

/-! An explicit minimizer for the weighted boundary on the nine-point witness. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

/-- The clean minimizer has three insertions and three deletions. -/
def minimizingGraph : Graph :=
  (witness \ {triple 1 3 4, triple 2 3 4, triple 3 4 5}) ∪
    {triple 0 2 3, triple 3 4 6, triple 3 4 7}

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem minimizing_uniform : minimizingGraph ⊆ Finset.univ.powersetCard 3 := by decide +kernel

theorem minimizing_fixed : HeavyFixed minimizingGraph := by decide +kernel

private def completeFours : Finset (Finset Vertex) :=
  (Finset.univ.powersetCard 4).filter (fun T => T.powersetCard 3 ⊆ minimizingGraph)

theorem minimizing_clean : W390Structure.Clean minimizingGraph := by
  constructor
  · rintro ⟨S, hS, all⟩
    have present : S ∈ completeFours := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, all⟩
    have empty : completeFours = ∅ := by decide +kernel
    rw [empty] at present
    exact Finset.notMem_empty _ present
  · intro S hs hone
    have present : S ∈ W390.singleFour minimizingGraph := W390.mem_singleFour.mpr ⟨hs, hone⟩
    have empty : W390.singleFour minimizingGraph = ∅ := by decide +kernel
    rw [empty] at present
    exact Finset.notMem_empty _ present

theorem minimizing_boundary : boundaryEdits minimizingGraph =
    {triple 3 4 5, triple 3 4 6, triple 3 4 7} := by decide +kernel

theorem minimizing_cost : (∑ t ∈ boundaryEdits minimizingGraph, boundaryWeight t) = 122974560 := by
  decide +kernel

/-- A minimum over all clean uniform graphs that agree on the all-heavy triples. -/
theorem exact_minimum : IsLeast {c : ℕ | ∃ H : Graph, H ⊆ Finset.univ.powersetCard 3 ∧
    W390Structure.Clean H ∧ HeavyFixed H ∧ c = ∑ t ∈ boundaryEdits H, boundaryWeight t} 122974560 := by
  refine ⟨⟨minimizingGraph, minimizing_uniform, minimizing_clean, minimizing_fixed, minimizing_cost.symm⟩, ?_⟩
  rintro _ ⟨H, hH, hc, fixed, rfl⟩
  exact minimum_boundary_cost H hH hc fixed

end W390WeightedBoundary
