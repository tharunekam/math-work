import VerifiedExact24
import Classification46

namespace Erdos142Interval90

open FourTermInterval FourTermInterval.Extrema FourTermInterval.AffineCover
open FourTermInterval.DensitySweep.ExactExtrema24

private theorem covers_of_mask {s : Nat → Bool} {m : Nat} {xs : List Nat}
    (hm : mask s 0 45 = m)
    (verified : xs.all (fun i => decide (i < 45) && m.testBit i) = true) :
    Classification46.Covered s xs := by
  intro i hi
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified i hi)
  have relation := mask_testBit s 0 45 i (of_decide_eq_true both.1)
  simpa only [hm, Nat.zero_add, both.2] using relation.symm

/-- A progression-free selection of 90 positions contains at most 46 points.
A 24-point half must have one of two masks, each imposing a loss on the
opposite half. The classification includes all 96 disjoint cases. -/
theorem upper90_le46 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 46 := by
  refine Classification46.upper46 ?_ free
  intro v hv _ _
  rcases all24 hv with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (covers_of_mask h (by decide +kernel)))
  · exact Or.inr (Or.inr (covers_of_mask h (by decide +kernel)))

#print axioms upper90_le46

end Erdos142Interval90
