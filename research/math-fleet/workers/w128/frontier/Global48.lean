import Bound45
import WindowBound90

namespace FourTermInterval

/-- Two independently checked 45-position windows cover the full interval of length 90. -/
theorem upper90_le48 {s : Nat → Bool} (h : Free s 90) : count s 0 90 ≤ 48 :=
  upper_of_equal_windows Sharded45.bound h 0 2 (by decide)

#print axioms upper90_le48

end FourTermInterval
