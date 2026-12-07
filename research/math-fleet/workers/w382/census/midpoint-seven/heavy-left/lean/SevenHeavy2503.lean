import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2503
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity13473809674459 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 13473809674459) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34605423921607 19
    [[26, 29, 32, 35]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14299795358647 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14299795358647) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34704510159303 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14573321107639 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14573321107639) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34601665857991 19
    [[15, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14573321107687 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14573321107687) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34601665825223 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14573321205979 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14573321205979) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34604887050695 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14573321236699 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14573321236699) (back : RightContains s 2503) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34605423921607 19
    [[26, 29, 32, 35]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2503 21 [13473809674459, 14299795358647, 14573321107639, 14573321107687, 14573321205979, 14573321236699])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2503)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity13473809674459 free front back
    omega
  · have cap := capacity14299795358647 free front back
    omega
  · have cap := capacity14573321107639 free front back
    omega
  · have cap := capacity14573321107687 free front back
    omega
  · have cap := capacity14573321205979 free front back
    omega
  · have cap := capacity14573321236699 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2503
