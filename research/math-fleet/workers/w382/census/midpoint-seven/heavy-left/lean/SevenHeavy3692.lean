import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3692
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity8145452089783 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 8145452089783) (back : RightContains s 3692) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35161452580460 19
    [[18, 31], [21, 33], [22, 35], [23, 36], [24, 38], [27, 43], [39, 40, 41, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3692 21 [8145452089783])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3692)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity8145452089783 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3692
