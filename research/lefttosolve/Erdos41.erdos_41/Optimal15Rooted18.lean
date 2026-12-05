module
prelude
public import Optimal15RootedBase

@[expose] public section
namespace Erdos41.Optimal15Rooted

/-- Exact minimax cost at depth 18, conditional on the fifteen prescribed entries. -/
theorem sharp_18 : attains [3818,5151,6074] 3 303 289 17 ∧ lower 3 303 289 := by
  constructor
  · exact ⟨by decide, by decide,
      SortedTripleMask.b3_of_pass _ (by decide +kernel),
      by decide, by decide, by decide, by decide⟩
  · apply lower_of_empty _ _ _ (by decide)
    decide +kernel

end Erdos41.Optimal15Rooted
#print axioms Erdos41.Optimal15Rooted.sharp_18
