import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3477
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity19134499043511 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 19134499043511) (back : RightContains s 3477) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34462834625941 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23177293609323 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23177293609323) (back : RightContains s 3477) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35064314465685 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3477 21 [19134499043511, 23177293609323])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3477)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity19134499043511 free front back
    omega
  · have cap := capacity23177293609323 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3477
