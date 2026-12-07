import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C2931
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity17640399688347 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17640399688347) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34534423792499 19
    [[20, 35], [26, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17649805388571 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17649805388571) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34920231635827 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17709001700051 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17709001700051) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34609451502451 19
    [[20, 35], [26, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18703299714285 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18703299714285) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34224446901107 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18707652864183 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18707652864183) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34299609123699 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18723608014139 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18723608014139) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34918101158771 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18723608046906 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18723608046906) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34986803858291 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18833748450395 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18833748450395) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34621832039283 19
    [[26, 43], [25, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18842137101773 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18842137101773) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35128906648435 19
    [[15, 42], [26, 43], [25, 44], [36, 37, 38, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18842401342925 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18842401342925) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34570527345523 19
    [[15, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18842405471693 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18842405471693) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34570531539827 19
    [[15, 22], [26, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18842405536205 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18842405536205) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34589854698355 19
    [[15, 31], [26, 43], [32, 34, 36, 38]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity18844613680365 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 18844613680365) (back : RightContains s 2931) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34501740727155 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 2931 20 [17640399688347, 17649805388571, 17709001700051, 18703299714285, 18707652864183, 18723608014139, 18723608046906, 18833748450395, 18842137101773, 18842401342925, 18842405471693, 18842405536205, 18844613680365])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2931)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have bound := capacity17640399688347 free front back
    omega
  · have bound := capacity17649805388571 free front back
    omega
  · have bound := capacity17709001700051 free front back
    omega
  · have bound := capacity18703299714285 free front back
    omega
  · have bound := capacity18707652864183 free front back
    omega
  · have bound := capacity18723608014139 free front back
    omega
  · have bound := capacity18723608046906 free front back
    omega
  · have bound := capacity18833748450395 free front back
    omega
  · have bound := capacity18842137101773 free front back
    omega
  · have bound := capacity18842401342925 free front back
    omega
  · have bound := capacity18842405471693 free front back
    omega
  · have bound := capacity18842405536205 free front back
    omega
  · have bound := capacity18844613680365 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C2931
