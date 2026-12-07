import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2489
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity14432648837959 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14432648837959) (back : RightContains s 2489) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34603814357433 19
    [[20, 42], [35, 36, 37, 38]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2489 21 [14432648837959])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2489)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity14432648837959 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2489
