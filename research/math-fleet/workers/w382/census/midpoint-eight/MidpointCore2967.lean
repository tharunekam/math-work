import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C2967
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity5503702336439 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 5503702336439) (back : RightContains s 2967) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34635857791895 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 2967 20 [5503702336439])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2967)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have bound := capacity5503702336439 free front back
  omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C2967
