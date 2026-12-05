import WindowBound90

namespace FourTermInterval

set_option maxHeartbeats 0 in
/-- Exhausting the pure interval search rules out 14 chosen positions among 22. -/
theorem upper22 {chosen : Nat → Bool} (free : Free chosen 22) : count chosen 0 22 ≤ 13 :=
  upper_of_search (by decide +kernel) free

theorem upper90_le54 {chosen : Nat → Bool} (free : Free chosen 90) :
    count chosen 0 90 ≤ 54 :=
  upper90_of_block22 upper22 free

theorem mask90_le54 (x : BitVec 90) (free : Free x.getLsbD 90) :
    count x.getLsbD 0 90 ≤ 54 :=
  upper90_le54 free

#print axioms upper22
#print axioms upper90_le54
#print axioms mask90_le54

end FourTermInterval
