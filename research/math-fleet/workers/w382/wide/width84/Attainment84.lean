import Extrema
import Sparse33Logic

namespace Erdos142Interval90.Width84Witness
open FourTermInterval

def witness : Nat := 17426985044766671112121581

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem attained : ∃ s : Nat → Bool, Free s 84 ∧ count s 0 84 = 39 := by
  refine ⟨witness.testBit, ?_, ?_⟩
  · exact Erdos142Interval90.SparseMidpoint.free_of_clean
      (n := 84) (word := witness) (by decide +kernel)
  · decide +kernel

#print axioms attained
end Erdos142Interval90.Width84Witness
