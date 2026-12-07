import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3491
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity24208372410843 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24208372410843) (back : RightContains s 3491) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34415858163107 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24801574460653 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24801574460653) (back : RightContains s 3491) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34535362530723 19
    [[18, 29]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3491 21 [24208372410843, 24801574460653])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3491)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity24208372410843 free front back
    omega
  · have cap := capacity24801574460653 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3491
