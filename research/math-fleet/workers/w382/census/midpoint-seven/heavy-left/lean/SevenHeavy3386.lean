import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3386
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity11547887028027 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 11547887028027) (back : RightContains s 3386) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34413997985082 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15946798388893 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15946798388893) (back : RightContains s 3386) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34681860918586 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3386 21 [11547887028027, 15946798388893])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3386)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity11547887028027 free front back
    omega
  · have cap := capacity15946798388893 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3386
