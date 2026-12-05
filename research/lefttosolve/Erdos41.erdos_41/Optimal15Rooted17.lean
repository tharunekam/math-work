module
prelude
public import Optimal15RootedBase

@[expose] public section
namespace Erdos41.Optimal15Rooted

/-- Exact minimax cost at depth 17, conditional on the fifteen prescribed entries. -/
theorem sharp_17 : attains [3818,4565] 2 1909 2048 16 ∧ lower 2 1909 2048 := by
  constructor
  · exact ⟨by decide, by decide,
      SortedTripleMask.b3_of_pass _ (by decide +kernel),
      by decide, by decide, by decide, by decide⟩
  · apply lower_of_empty _ _ _ (by decide)
    decide +kernel

end Erdos41.Optimal15Rooted
#print axioms Erdos41.Optimal15Rooted.sharp_17
