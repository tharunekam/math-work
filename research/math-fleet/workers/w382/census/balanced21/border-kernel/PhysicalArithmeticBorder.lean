import ArithmeticBorder

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval FourTermInterval.Extrema

/-- Every bit emitted by the arithmetic three-site scan is a genuinely empty
site in the facing word of a progression-free 90-site board. -/
theorem physical_border_omission {s : Nat → Bool} {l r j : Nat}
    (free : Free s 90) (left : mask s 0 45 = l)
    (right : mask (Orientation.reflect 90 s) 0 45 = r) (small : j < 22)
    (hit : (borderUnion l (List.range 22)).testBit j = true) :
    r.testBit (44-j) = false := by
  have bounded : l < 2^45 := left ▸ TruthColumns.mask_bounded s 0 45
  have forced := (borderUnion_iff bounded).mp hit
  have clear : (!(forbids l j && r.testBit (44-j))) = true :=
    List.all_eq_true.mp (forward free left right) j (List.mem_range.mpr small)
  simpa only [forced,Bool.true_and,Bool.not_eq_true'] using clear

#print axioms physical_border_omission
end Erdos142Interval90.BalancedCrossing
