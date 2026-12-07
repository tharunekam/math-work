import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C1483
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity9975447871927 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 9975447871927) (back : RightContains s 1483) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35017944204747 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity12098616761581 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 12098616761581) (back : RightContains s 1483) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35047503562187 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 1483 21 [9975447871927, 12098616761581])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 1483)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have cap := capacity9975447871927 free front back
    omega
  · have cap := capacity12098616761581 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C1483
