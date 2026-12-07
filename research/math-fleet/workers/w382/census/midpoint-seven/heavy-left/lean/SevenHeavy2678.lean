import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2678
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity26433221088925 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26433221088925) (back : RightContains s 2678) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34164392856182 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437461530269 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437461530269) (back : RightContains s 2678) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34162773854838 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26450396763805 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26450396763805) (back : RightContains s 2678) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34155802921590 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2678 21 [26433221088925, 26437461530269, 26450396763805])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2678)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have cap := capacity26433221088925 free front back
    omega
  · have cap := capacity26437461530269 free front back
    omega
  · have cap := capacity26450396763805 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2678
