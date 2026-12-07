import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3781
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity24221166130102 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24221166130102) (back : RightContains s 3781) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34703369375429 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24740948355547 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24740948355547) (back : RightContains s 3781) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34398594404037 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25346951447479 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25346951447479) (back : RightContains s 3781) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35047606357701 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25411179892967 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25411179892967) (back : RightContains s 3781) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35081510981317 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3781 21 [24221166130102, 24740948355547, 25346951447479, 25411179892967])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3781)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have cap := capacity24221166130102 free front back
    omega
  · have cap := capacity24740948355547 free front back
    omega
  · have cap := capacity25346951447479 free front back
    omega
  · have cap := capacity25411179892967 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3781
