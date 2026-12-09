import Mathlib

namespace Erdos552

-- Scalar exchange in the opposite-order transportation argument.
theorem transport_exchange (a b c d m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hm : 0 ≤ m) :
    m * (a*d+b*c) ≤ m * (a*c+b*d) := by
  have h := mul_nonneg hm (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  nlinarith

-- A lower bound on a product of the positive and negative class weights.
theorem transport_cross_product (a : ℝ) (ha : -3 ≤ a) :
    -27 ≤ 9*a := by linarith

-- Exact algebraic finite endgame; r is the order-rounding remainder.
theorem transport_histogram_gap (t r : ℚ) :
    (833/250*t+14273/1000)^2 -
      ((833/250)^2*(t^2+5571/1000*t+r)+16493/500*t+97101/1000+
        54*((401/125000)*t+(401/1000)*(r-1-4*(2563/1000-1)))) =
      6596881/62500000*t+263652337/1000000-511816/15625*r := by
  ring

-- Positive exact contradiction with a conservative square-root error bound.
theorem transport_histogram_exclusion (t r e : ℚ)
    (ht : 1000000000000 ≤ t) (hr : r < 2000) (he : e ≤ t/10000) :
    0 < 6596881/62500000*t+263652337/1000000-511816/15625*r-54*e := by
  linarith

end Erdos552

#print axioms Erdos552.transport_exchange
#print axioms Erdos552.transport_cross_product
#print axioms Erdos552.transport_histogram_gap
#print axioms Erdos552.transport_histogram_exclusion
