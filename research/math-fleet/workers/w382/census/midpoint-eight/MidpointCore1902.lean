import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C1902
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity393393399579 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 393393399579) (back : RightContains s 1902) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34943992432494 19
    [[15, 22]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity594488549815 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 594488549815) (back : RightContains s 1902) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35056254977902 19
    [[24, 39], [21, 23, 25, 27], [29, 33, 37, 41], [38, 40, 42, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity2489856888540 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2489856888540) (back : RightContains s 1902) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35046933432174 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity2888068846263 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 2888068846263) (back : RightContains s 1902) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35055523137390 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 1902 20 [393393399579, 594488549815, 2489856888540, 2888068846263])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1902)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have bound := capacity393393399579 free front back
    omega
  · have bound := capacity594488549815 free front back
    omega
  · have bound := capacity2489856888540 free front back
    omega
  · have bound := capacity2888068846263 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C1902
