import DenseSixRetained
import AmalgamationTransport
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem six_status : ∀ j : Id, 5359≤j.val → j.val≤5469 → sites j=6 ∧ kept j=true := by decide +kernel
theorem six_classified (d : Colouring 6 4) (actual : Realizable d) : HasRepresentative Kept d := by
  obtain ⟨j,lo,hi,embed⟩ := Erdos132.DenseSixRetained.physical d actual
  obtain ⟨order,tag⟩ := six_status j lo hi
  exact ⟨codes j,⟨j,order,rfl,tag⟩,embed⟩
end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.six_classified
