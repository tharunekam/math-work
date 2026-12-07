import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2874
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity2812424035565 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2812424035565) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34502077713210 19
    [[18, 32]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity2812424050925 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2812424050925) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34514424564538 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3894755794157 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3894755794157) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34502077713210 19
    [[18, 32]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3894755809517 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3894755809517) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34514961435450 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3911667227885 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3911667227885) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35086193265466 19
    [[18, 32], [20, 35], [17, 40]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3911667243245 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3911667243245) (back : RightContains s 2874) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35098573671226 19
    [[18, 25]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2874 21 [2812424035565, 2812424050925, 3894755794157, 3894755809517, 3911667227885, 3911667243245])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2874)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity2812424035565 free front back
    omega
  · have cap := capacity2812424050925 free front back
    omega
  · have cap := capacity3894755794157 free front back
    omega
  · have cap := capacity3894755809517 free front back
    omega
  · have cap := capacity3911667227885 free front back
    omega
  · have cap := capacity3911667243245 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2874
