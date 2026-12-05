import Bound32
import Dual51Row

namespace FourTermInterval

/-- A verified 32-position bound and a rational interval certificate give the global bound 51. -/
theorem upper90_le51 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 51 :=
  AffineCover.Dual51Row.upperBound (fun _ h => Sharded32.bound h) free

#print axioms upper90_le51

end FourTermInterval
