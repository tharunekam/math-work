import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C1851
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity8858169469165 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 8858169469165) (back : RightContains s 1851) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35065203541819 19
    [[14, 38]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 1851 20 [8858169469165])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1851)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have bound := capacity8858169469165 free front back
  omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C1851
