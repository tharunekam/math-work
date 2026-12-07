import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3470
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity16012505515879 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 16012505515879) (back : RightContains s 3470) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34216662273422 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity16012505515886 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 16012505515886) (back : RightContains s 3470) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34689242893710 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3470 21 [16012505515879, 16012505515886])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3470)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity16012505515879 free front back
    omega
  · have cap := capacity16012505515886 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3470
