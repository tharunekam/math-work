import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3641
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity22138907014567 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22138907014567) (back : RightContains s 3641) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34370744225337 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28629065288155 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28629065288155) (back : RightContains s 3641) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34372086664761 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3641 21 [22138907014567, 28629065288155])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3641)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity22138907014567 free front back
    omega
  · have cap := capacity28629065288155 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3641
