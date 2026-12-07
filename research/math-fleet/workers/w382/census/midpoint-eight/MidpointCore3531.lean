import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3531
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity9348863772475 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9348863772475) (back : RightContains s 3531) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34411311549899 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity9417582200631 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9417582200631) (back : RightContains s 3531) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34213743316427 19
    [[14, 18]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity9899593506029 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9899593506029) (back : RightContains s 3531) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34772626705867 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3531 20 [9348863772475, 9417582200631, 9899593506029])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3531)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have bound := capacity9348863772475 free front back
    omega
  · have bound := capacity9417582200631 free front back
    omega
  · have bound := capacity9899593506029 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3531
