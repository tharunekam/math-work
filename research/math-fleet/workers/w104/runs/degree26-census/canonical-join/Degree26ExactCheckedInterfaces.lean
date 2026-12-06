import Degree26UpperCore
import Degree26Normalization
import Degree26NegativeIndex
import Degree26Chart

namespace MathFleet.W104.Degree26
open OMA.S_oeis_a401119 MathFleet.W104.Degree26Chart
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

/-- Instantiate the independently checked conditional interface with the actual
    ambient negative-key index and the exact arithmetic chart. No census
    hypotheses remain. This candidate is not accepted until a fresh reimport. -/
theorem dimension_twenty_six_exact_checked_interfaces : a 26 = 25 := by
  apply Degree26UpperCore.exact_of_checked_interfaces
  · intro d hd hu hf
    exact Degree26Normalization.normalize_slot (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2 hu hf
  · exact negativeKey_sound
  · intro s hs t ht
    have hs' : s ∈ seeds := by
      rw [show seeds = MathFleet.W104.BaseThirteen.survivors by decide +kernel]
      exact hs
    exact ⟨tag (word s) t, all_seeds s t hs' ht⟩

#print axioms dimension_twenty_six_exact_checked_interfaces
end MathFleet.W104.Degree26
