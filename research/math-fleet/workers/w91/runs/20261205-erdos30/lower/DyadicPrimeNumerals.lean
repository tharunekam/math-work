import DyadicDropCount

namespace W91.DyadicDropCount

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- At least 464 distinct roots from 4096 through 67108863 violate exact doubling. -/
theorem at_least_464_strict_drops : 464 ≤ (drops 4096).card := by
  have h := prime_count_le_drops 12 (by decide)
  have hp : ((Finset.Ioc (2^12) (2*2^12)).filter Nat.Prime).card = 464 := by decide +kernel
  rw [hp] at h
  exact h

end W91.DyadicDropCount
