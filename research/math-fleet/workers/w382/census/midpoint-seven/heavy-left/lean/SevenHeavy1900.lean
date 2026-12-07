import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C1900
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity7294168421047 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7294168421047) (back : RightContains s 1900) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35059819677548 19
    [[20, 32]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7569180525495 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7569180525495) (back : RightContains s 1900) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35008564692844 19
    [[20, 32], [24, 38]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity8112812103325 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 8112812103325) (back : RightContains s 1900) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35094781757292 19
    [[26, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 1900 21 [7294168421047, 7569180525495, 8112812103325])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1900)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have cap := capacity7294168421047 free front back
    omega
  · have cap := capacity7569180525495 free front back
    omega
  · have cap := capacity8112812103325 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C1900
