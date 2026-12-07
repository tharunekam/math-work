import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3790
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity4429957360919 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4429957360919) (back : RightContains s 3790) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34636092935886 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4722753940795 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4722753940795) (back : RightContains s 3790) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34368464883406 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3790 20 [4429957360919, 4722753940795])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3790)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have bound := capacity4429957360919 free front back
    omega
  · have bound := capacity4722753940795 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3790
