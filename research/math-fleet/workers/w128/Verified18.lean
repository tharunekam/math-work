import IntervalSearch

namespace FourTermInterval

set_option maxHeartbeats 0

/-- Every selection from 18 consecutive positions containing 12 points contains a 4-AP. -/
theorem upper18 {chosen : Nat → Bool} (h : Free chosen 18) : count chosen 0 18 ≤ 11 :=
  upper_of_search (by decide +kernel) h

#print axioms upper18
end FourTermInterval
