import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3637
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity22138907014567 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22138907014567) (back : RightContains s 3637) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34370878443061 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3637 21 [22138907014567])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3637)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity22138907014567 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3637
