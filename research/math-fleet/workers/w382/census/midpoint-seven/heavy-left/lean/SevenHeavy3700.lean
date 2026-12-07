import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3700
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity2961081172919 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2961081172919) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34638946537076 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4059519058871 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4059519058871) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34776485990004 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4060591752119 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4060591752119) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34638912818804 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17719827747751 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17719827747751) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34084995804788 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22066913063275 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22066913063275) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34376919354996 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23097705214315 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23097705214315) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34379066773108 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23097721895131 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23097721895131) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34401078480500 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23162129723755 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23162129723755) (back : RightContains s 3700) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34376927678068 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3700 21 [2961081172919, 4059519058871, 4060591752119, 17719827747751, 22066913063275, 23097705214315, 23097721895131, 23162129723755])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3700)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity2961081172919 free front back
    omega
  · have cap := capacity4059519058871 free front back
    omega
  · have cap := capacity4060591752119 free front back
    omega
  · have cap := capacity17719827747751 free front back
    omega
  · have cap := capacity22066913063275 free front back
    omega
  · have cap := capacity23097705214315 free front back
    omega
  · have cap := capacity23097721895131 free front back
    omega
  · have cap := capacity23162129723755 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3700
