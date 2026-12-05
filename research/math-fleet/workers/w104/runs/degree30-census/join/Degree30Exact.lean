import Degree30Upper
import Degree30Normalization
import Degree30Lower

namespace MathFleet.W104.Degree30
open OMA.S_oeis_a401119

theorem dimension_thirty_exact : a 30=17 := by
  apply le_antisymm
  · apply Degree30Upper.upper_of_normalization
    intro d hd hu hf
    exact Degree30Normalization.normalize_slot (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2 hu hf
  · exact canonical_lower

#print axioms dimension_thirty_exact
end MathFleet.W104.Degree30
