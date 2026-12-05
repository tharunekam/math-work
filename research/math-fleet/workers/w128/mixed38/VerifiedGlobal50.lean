import MixedGlobal50
import Mixed38

namespace FourTermInterval.Mixed38

/-- A four-term-progression-free selection of 90 positions contains at most 50 points. -/
theorem upper90_le50 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 50 :=
  upper50_of_incompatible (fun _ => incompatible) free

#print axioms upper90_le50

end FourTermInterval.Mixed38
