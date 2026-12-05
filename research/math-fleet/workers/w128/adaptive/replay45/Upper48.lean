import AdaptiveSharp45
import Dual32
import WindowBound90

namespace FourTermInterval.AffineCover.AdaptiveUpper48

theorem width45 {s : Nat → Bool} (h : Free s 45) : count s 0 45 ≤ 24 :=
  AdaptiveSharp45.upperAfter32 (fun _ => Dual32.upperBound) h

theorem width90 {s : Nat → Bool} (h : Free s 90) : count s 0 90 ≤ 48 :=
  upper_of_equal_windows width45 h 0 2 (by decide)

#print axioms width45
#print axioms width90

end FourTermInterval.AffineCover.AdaptiveUpper48
