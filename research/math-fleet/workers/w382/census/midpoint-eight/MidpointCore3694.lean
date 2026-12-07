import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3694
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity393393399579 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 393393399579) (back : RightContains s 3694) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34359943925358 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3694 20 [393393399579])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3694)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have bound := capacity393393399579 free front back
  omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3694
