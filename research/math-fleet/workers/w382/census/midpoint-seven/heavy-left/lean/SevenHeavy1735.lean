import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C1735
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity8006252757943 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 8006252757943) (back : RightContains s 1735) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34936807491271 19
    [[27, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 1735 21 [8006252757943])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1735)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst word
  have cap := capacity8006252757943 free front back
  omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C1735
