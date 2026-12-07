import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3793
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity2876291182027 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2876291182027) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34368481922769 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3871417133851 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3871417133851) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34914933673681 19
    [[20, 30]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14308919845303 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14308919845303) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35048677969617 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15401140428013 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15401140428013) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34497177849553 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25385942694251 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25385942694251) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35099446873809 19
    [[25, 39], [20, 43], [35, 38, 41, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25385942707531 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25385942707531) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35090051632849 19
    [[25, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28636443143737 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28636443143737) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34360812146385 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28867310721595 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28867310721595) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34399802363601 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28867310721691 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28867310721691) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34400070799057 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28867335512733 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28867335512733) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34228406718161 19
    [[18, 27]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity29690497620205 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 29690497620205) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34499593244369 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity29696372249837 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 29696372249837) (back : RightContains s 3793) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34233045225169 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3793 21 [2876291182027, 3871417133851, 14308919845303, 15401140428013, 25385942694251, 25385942707531, 28636443143737, 28867310721595, 28867310721691, 28867335512733, 29690497620205, 29696372249837])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3793)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity2876291182027 free front back
    omega
  · have cap := capacity3871417133851 free front back
    omega
  · have cap := capacity14308919845303 free front back
    omega
  · have cap := capacity15401140428013 free front back
    omega
  · have cap := capacity25385942694251 free front back
    omega
  · have cap := capacity25385942707531 free front back
    omega
  · have cap := capacity28636443143737 free front back
    omega
  · have cap := capacity28867310721595 free front back
    omega
  · have cap := capacity28867310721691 free front back
    omega
  · have cap := capacity28867335512733 free front back
    omega
  · have cap := capacity29690497620205 free front back
    omega
  · have cap := capacity29696372249837 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3793
