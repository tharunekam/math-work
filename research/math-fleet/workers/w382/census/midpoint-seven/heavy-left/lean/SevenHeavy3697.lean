import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3697
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity15412279388635 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15412279388635) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34398930996849 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15417377582539 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15417377582539) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35055674199665 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15485560219879 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15485560219879) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35094328774257 19
    [[24, 37]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28628931267223 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28628931267223) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34157472517745 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28636443135547 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28636443135547) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34360879484529 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28636443143227 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28636443143227) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34369603636849 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28636443143707 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28636443143707) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34395776093809 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28636443143737 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28636443143737) (back : RightContains s 3697) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34360879484529 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3697 21 [15412279388635, 15417377582539, 15485560219879, 28628931267223, 28636443135547, 28636443143227, 28636443143707, 28636443143737])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3697)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity15412279388635 free front back
    omega
  · have cap := capacity15417377582539 free front back
    omega
  · have cap := capacity15485560219879 free front back
    omega
  · have cap := capacity28628931267223 free front back
    omega
  · have cap := capacity28636443135547 free front back
    omega
  · have cap := capacity28636443143227 free front back
    omega
  · have cap := capacity28636443143707 free front back
    omega
  · have cap := capacity28636443143737 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3697
