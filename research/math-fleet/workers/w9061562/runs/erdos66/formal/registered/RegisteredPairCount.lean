module

public import PairCount
public import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

@[expose] public section

namespace Erdos66.PairCount

open Finset
open scoped Classical

/-- Finite pair bounds for the representation count in the registered problem. -/
theorem sumRep_sandwich (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ range (N + 1), AdditiveCombinatorics.sumRep A n) ≤ (initial A N).card ^ 2 ∧
    (initial A N).card ^ 2 ≤ ∑ n ∈ range (2 * N + 1), AdditiveCombinatorics.sumRep A n := by
  simpa only [AdditiveCombinatorics.sumRep_def, pairs] using count_sandwich A N

end Erdos66.PairCount

#print axioms Erdos66.PairCount.count_sandwich
#print axioms Erdos66.PairCount.sumRep_sandwich
