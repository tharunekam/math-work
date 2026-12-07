import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3387
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity9348863772475 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9348863772475) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34413995887931 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13201079185767 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13201079185767) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34376112934203 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13208874673463 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13208874673463) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34714209488187 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13208874673467 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13208874673467) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34920770571579 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13208874673965 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13208874673965) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34774205336891 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13216610527707 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13216610527707) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34364033338683 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13280499370167 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13280499370167) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34477866749243 19
    [[32, 35, 38, 41]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity13286670133479 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13286670133479) (back : RightContains s 3387) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35094211333435 19
    [[25, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3387 20 [9348863772475, 13201079185767, 13208874673463, 13208874673467, 13208874673965, 13216610527707, 13280499370167, 13286670133479])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3387)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have bound := capacity9348863772475 free front back
    omega
  · have bound := capacity13201079185767 free front back
    omega
  · have bound := capacity13208874673463 free front back
    omega
  · have bound := capacity13208874673467 free front back
    omega
  · have bound := capacity13208874673965 free front back
    omega
  · have bound := capacity13216610527707 free front back
    omega
  · have bound := capacity13280499370167 free front back
    omega
  · have bound := capacity13286670133479 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3387
