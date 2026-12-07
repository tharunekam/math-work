import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3257
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity15670035093223 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15670035093223) (back : RightContains s 3257) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34177202261177 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15670035101383 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15670035101383) (back : RightContains s 3257) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34211563048121 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3257 21 [15670035093223, 15670035101383])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3257)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity15670035093223 free front back
    omega
  · have cap := capacity15670035101383 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3257
