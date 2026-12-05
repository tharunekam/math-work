import SingerFiniteMargin
import Singer707Interval

namespace W91.SingerAllOrders

/-- At every prime-power order q, the integer crop of a cyclic Singer ruler
retains all q+1 marks after removing floor(1.5001 M/(q+1)) sites, M=q²+q+1. -/
theorem prime_power_interval {q : ℕ} (hq : IsPrimePow q) :
    q+1 ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 ((q^2+q+1)-15001*(q^2+q+1)/(10000*(q+1)))) := by
  by_cases h : q≤10000000
  · exact W91.SingerFiniteMargin.prime_power_interval_finite hq h
  · exact W91.Singer707Interval.prime_power_interval hq (by omega)

end W91.SingerAllOrders
