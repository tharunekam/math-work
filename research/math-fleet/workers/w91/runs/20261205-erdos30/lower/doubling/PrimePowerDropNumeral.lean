import PrimePowerDropCount

namespace W91.PrimePowerDropCount

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
/-- Of the integers from 4096 through 67108863, at least 947 are
strict doubling failures. The finite calculation counts only prime-power
starting indices; the implication to failures is the general shell theorem. -/
theorem at_least_947 : 947 ≤ (W91.DyadicDropCount.drops 4096).card := by
  have h := covered_le_drops 12 (by decide)
  have hc : (covered (2^12)).card = 947 := by decide +kernel
  rw [hc] at h
  exact h

end W91.PrimePowerDropCount
