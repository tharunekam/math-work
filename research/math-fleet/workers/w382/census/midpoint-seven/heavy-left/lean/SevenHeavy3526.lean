import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3526
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity22022143405335 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22022143405335) (back : RightContains s 3526) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34704409759174 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22313865290203 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22313865290203) (back : RightContains s 3526) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34432887033286 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3526 21 [22022143405335, 22313865290203])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3526)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity22022143405335 free front back
    omega
  · have cap := capacity22313865290203 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3526
