import Prefix1191
import PrefixConditions

namespace FourTermInterval.NeighborPacking.Pilot1191

/-- A complete low-bit bucket for the target 47 decomposition. -/
theorem checkedPrefix {s : Nat → Bool} (free : Free s 58)
    (dense : 17 ≤ count s 0 32) (bits : Extrema.mask s 0 12 = 1191) :
    count s 0 58 ≤ 30 := by
  have nbits := known_prefix_count bits
  have size : count (1191 : Nat).testBit 0 12 = 6 := by decide +kernel
  have split : count s 0 32 = count s 0 12 + count s 12 20 := count_append s 0 12 20
  exact upper58 free bits (known_prefix_yes bits (by decide +kernel)) (by omega)

#print axioms checkedPrefix
end FourTermInterval.NeighborPacking.Pilot1191
