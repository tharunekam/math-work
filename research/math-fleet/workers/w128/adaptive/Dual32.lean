import Compact32

namespace FourTermInterval.AffineCover.Dual32

theorem upperBound {s : Nat → Bool} (free : Free s 32) : count s 0 32 ≤ 18 :=
  Compact32.upperBound free

#print axioms upperBound

end FourTermInterval.AffineCover.Dual32
