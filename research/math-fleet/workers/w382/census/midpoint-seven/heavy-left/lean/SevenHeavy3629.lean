import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3629
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity13610162075047 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13610162075047) (back : RightContains s 3629) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34371885141549 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22138907014567 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22138907014567) (back : RightContains s 3629) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34370744225325 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26573927405213 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26573927405213) (back : RightContains s 3629) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34222953737773 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26587794336217 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26587794336217) (back : RightContains s 3629) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34395172113965 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26587794598353 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26587794598353) (back : RightContains s 3629) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34462817586733 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3629 21 [13610162075047, 22138907014567, 26573927405213, 26587794336217, 26587794598353])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3629)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · have cap := capacity13610162075047 free front back
    omega
  · have cap := capacity22138907014567 free front back
    omega
  · have cap := capacity26573927405213 free front back
    omega
  · have cap := capacity26587794336217 free front back
    omega
  · have cap := capacity26587794598353 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3629
