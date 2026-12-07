import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2899
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity22486605598101 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22486605598101) (back : RightContains s 2899) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34575963130707 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2899 21 [22486605598101])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2899)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity22486605598101 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2899
