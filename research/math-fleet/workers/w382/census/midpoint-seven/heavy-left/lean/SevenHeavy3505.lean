import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3505
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity18157897110199 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18157897110199) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34187939941809 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22692845655783 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22692845655783) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34400607669681 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953453261495 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953453261495) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34467112553905 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990067869 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990067869) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34260954123697 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990084327 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990084327) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34121434795441 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990099639 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990099639) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34187939679665 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990099687 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990099687) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34121367686577 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990117021 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990117021) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34261021232561 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990129309 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990129309) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34260954123697 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990132381 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990132381) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34261222559153 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26953990132405 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26953990132405) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34325647068593 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26987175702073 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26987175702073) (back : RightContains s 3505) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34360946331057 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3505 21 [18157897110199, 22692845655783, 26953453261495, 26953990067869, 26953990084327, 26953990099639, 26953990099687, 26953990117021, 26953990129309, 26953990132381, 26953990132405, 26987175702073])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3505)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity18157897110199 free front back
    omega
  · have cap := capacity22692845655783 free front back
    omega
  · have cap := capacity26953453261495 free front back
    omega
  · have cap := capacity26953990067869 free front back
    omega
  · have cap := capacity26953990084327 free front back
    omega
  · have cap := capacity26953990099639 free front back
    omega
  · have cap := capacity26953990099687 free front back
    omega
  · have cap := capacity26953990117021 free front back
    omega
  · have cap := capacity26953990129309 free front back
    omega
  · have cap := capacity26953990132381 free front back
    omega
  · have cap := capacity26953990132405 free front back
    omega
  · have cap := capacity26987175702073 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3505
