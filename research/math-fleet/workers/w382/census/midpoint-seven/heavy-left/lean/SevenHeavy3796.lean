import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3796
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity3991873323959 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3991873323959) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34635692642004 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4060591752119 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4060591752119) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34635690577620 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4060592800679 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4060592800679) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34790309367508 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7979287063003 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7979287063003) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34360946331348 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7979421272539 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7979421272539) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34359872589524 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17907253961179 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17907253961179) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34377119633108 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23097721895131 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23097721895131) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34398930996948 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23114683623739 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23114683623739) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34926675136212 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23179108133179 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23179108133179) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34926675103444 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23179477828462 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23179477828462) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34789608394452 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23179603642222 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23179603642222) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34789273898708 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25296610932955 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25296610932955) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34400004738772 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25296745142491 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25296745142491) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34398930996948 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25309748423131 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25309748423131) (back : RightContains s 3796) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34943988141780 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3796 21 [3991873323959, 4060591752119, 4060592800679, 7979287063003, 7979421272539, 17907253961179, 23097721895131, 23114683623739, 23179108133179, 23179477828462, 23179603642222, 25296610932955, 25296745142491, 25309748423131])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3796)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity3991873323959 free front back
    omega
  · have cap := capacity4060591752119 free front back
    omega
  · have cap := capacity4060592800679 free front back
    omega
  · have cap := capacity7979287063003 free front back
    omega
  · have cap := capacity7979421272539 free front back
    omega
  · have cap := capacity17907253961179 free front back
    omega
  · have cap := capacity23097721895131 free front back
    omega
  · have cap := capacity23114683623739 free front back
    omega
  · have cap := capacity23179108133179 free front back
    omega
  · have cap := capacity23179477828462 free front back
    omega
  · have cap := capacity23179603642222 free front back
    omega
  · have cap := capacity25296610932955 free front back
    omega
  · have cap := capacity25296745142491 free front back
    omega
  · have cap := capacity25309748423131 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3796
