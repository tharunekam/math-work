import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2955
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity15437962240439 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15437962240439) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34670192368523 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15437962244279 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15437962244279) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34669655509899 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15437962244519 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15437962244519) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34806595324811 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15439572857261 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15439572857261) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35098653100939 19
    [[22, 35], [25, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15439574873319 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15439574873319) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35082010119051 19
    [[14, 27], [22, 35], [25, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15439574873511 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15439574873511) (back : RightContains s 2955) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35081473231755 19
    [[22, 35]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2955 21 [15437962240439, 15437962244279, 15437962244519, 15439572857261, 15439574873319, 15439574873511])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2955)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity15437962240439 free front back
    omega
  · have cap := capacity15437962244279 free front back
    omega
  · have cap := capacity15437962244519 free front back
    omega
  · have cap := capacity15439572857261 free front back
    omega
  · have cap := capacity15439574873319 free front back
    omega
  · have cap := capacity15439574873511 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2955
