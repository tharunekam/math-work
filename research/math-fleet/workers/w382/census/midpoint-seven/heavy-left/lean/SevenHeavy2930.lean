import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2930
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity17846537140407 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17846537140407) (back : RightContains s 2930) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34231024098162 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26404234422509 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26404234422509) (back : RightContains s 2930) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34241644108658 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2930 21 [17846537140407, 26404234422509])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2930)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity17846537140407 free front back
    omega
  · have cap := capacity26404234422509 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2930
