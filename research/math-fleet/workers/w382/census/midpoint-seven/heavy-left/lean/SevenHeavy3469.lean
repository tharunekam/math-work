import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3469
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity14348099525869 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14348099525869) (back : RightContains s 3469) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34809199988109 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14416280258743 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14416280258743) (back : RightContains s 3469) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35150297566605 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3469 21 [14348099525869, 14416280258743])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3469)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity14348099525869 free front back
    omega
  · have cap := capacity14416280258743 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3469
