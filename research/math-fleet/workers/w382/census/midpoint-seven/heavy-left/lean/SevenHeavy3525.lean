import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3525
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity19134499043511 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 19134499043511) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34462884957637 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23143589156583 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23143589156583) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35084069514693 19
    [[13, 31], [23, 35], [24, 41]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24221166130102 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24221166130102) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34704443125189 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24760975169255 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24760975169255) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34464159763909 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24760975693469 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24760975693469) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34618241715653 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25292756227815 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25292756227815) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34772592102853 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25311167164635 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25311167164635) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34416109817285 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25359339754407 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25359339754407) (back : RightContains s 3525) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34841848450501 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3525 21 [19134499043511, 23143589156583, 24221166130102, 24760975169255, 24760975693469, 25292756227815, 25311167164635, 25359339754407])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3525)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity19134499043511 free front back
    omega
  · have cap := capacity23143589156583 free front back
    omega
  · have cap := capacity24221166130102 free front back
    omega
  · have cap := capacity24760975169255 free front back
    omega
  · have cap := capacity24760975693469 free front back
    omega
  · have cap := capacity25292756227815 free front back
    omega
  · have cap := capacity25311167164635 free front back
    omega
  · have cap := capacity25359339754407 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3525
