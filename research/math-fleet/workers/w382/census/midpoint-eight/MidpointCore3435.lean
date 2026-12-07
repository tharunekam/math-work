import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3435
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity9348863772475 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9348863772475) (back : RightContains s 3435) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34413727452523 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity9572547910301 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9572547910301) (back : RightContains s 3435) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35017447181675 19
    [[23, 40], [25, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3435 20 [9348863772475, 9572547910301])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3435)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have bound := capacity9348863772475 free front back
    omega
  · have bound := capacity9572547910301 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3435
