import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2894
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity13352742972875 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13352742972875) (back : RightContains s 2894) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35081301265230 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity27525165094631 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 27525165094631) (back : RightContains s 2894) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34250216704846 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2894 21 [13352742972875, 27525165094631])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2894)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity13352742972875 free front back
    omega
  · have cap := capacity27525165094631 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2894
