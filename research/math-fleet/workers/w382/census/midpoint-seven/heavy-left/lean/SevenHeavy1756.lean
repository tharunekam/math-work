import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C1756
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity7979287063003 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7979287063003) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35013782406876 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7979421272539 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7979421272539) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34943989188316 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17907253961179 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17907253961179) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34965396981468 19
    [[16, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22305032036827 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22305032036827) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35104991741660 19
    [[20, 41], [23, 42], [31, 34, 37, 40]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24193244650039 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24193244650039) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35048816379612 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24193244650043 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24193244650043) (back : RightContains s 1756) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35052037605084 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 1756 21 [7979287063003, 7979421272539, 17907253961179, 22305032036827, 24193244650039, 24193244650043])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1756)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity7979287063003 free front back
    omega
  · have cap := capacity7979421272539 free front back
    omega
  · have cap := capacity17907253961179 free front back
    omega
  · have cap := capacity22305032036827 free front back
    omega
  · have cap := capacity24193244650039 free front back
    omega
  · have cap := capacity24193244650043 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C1756
