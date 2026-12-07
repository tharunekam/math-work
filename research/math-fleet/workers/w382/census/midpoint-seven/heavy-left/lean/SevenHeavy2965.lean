import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2965
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity23176286973291 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23176286973291) (back : RightContains s 2965) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35169943686037 19
    [[34, 35, 36, 37], [38, 39, 40, 41]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23177293609323 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23177293609323) (back : RightContains s 2965) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35169541163925 19
    [[17, 26], [27, 43], [34, 35, 36, 37]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2965 21 [23176286973291, 23177293609323])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2965)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity23176286973291 free front back
    omega
  · have cap := capacity23177293609323 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2965
