import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3530
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity10457830249117 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 10457830249117) (back : RightContains s 3530) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34673807871434 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13251143828407 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13251143828407) (back : RightContains s 3530) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35000027712970 19
    [[19, 28], [21, 39], [20, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13352742972875 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13352742972875) (back : RightContains s 3530) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35085621398986 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3530 21 [10457830249117, 13251143828407, 13352742972875])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3530)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have cap := capacity10457830249117 free front back
    omega
  · have cap := capacity13251143828407 free front back
    omega
  · have cap := capacity13352742972875 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3530
