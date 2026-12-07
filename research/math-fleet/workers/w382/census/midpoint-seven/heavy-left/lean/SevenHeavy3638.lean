import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3638
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity26437461530269 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437461530269) (back : RightContains s 3638) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34085867097654 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437462038173 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437462038173) (back : RightContains s 3638) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34090162064950 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26450396763805 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26450396763805) (back : RightContains s 3638) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34087351881270 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26452099918291 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26452099918291) (back : RightContains s 3638) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34394165251638 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26497175892187 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26497175892187) (back : RightContains s 3638) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34416176926262 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3638 21 [26437461530269, 26437462038173, 26450396763805, 26452099918291, 26497175892187])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3638)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · have cap := capacity26437461530269 free front back
    omega
  · have cap := capacity26437462038173 free front back
    omega
  · have cap := capacity26450396763805 free front back
    omega
  · have cap := capacity26452099918291 free front back
    omega
  · have cap := capacity26497175892187 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3638
