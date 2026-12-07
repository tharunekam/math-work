import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3674
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity26437461530269 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437461530269) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34085397343834 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26443687980317 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26443687980317) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34677836525146 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26450389134151 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26450389134151) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34171868155482 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26450396763805 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26450396763805) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34087016345178 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26506164722119 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26506164722119) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34173578915418 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26506164722375 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26506164722375) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34173444697690 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26506164722503 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26506164722503) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34173478252122 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26506164722567 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26506164722567) (back : RightContains s 3674) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34173444697690 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3674 21 [26437461530269, 26443687980317, 26450389134151, 26450396763805, 26506164722119, 26506164722375, 26506164722503, 26506164722567])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3674)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity26437461530269 free front back
    omega
  · have cap := capacity26443687980317 free front back
    omega
  · have cap := capacity26450389134151 free front back
    omega
  · have cap := capacity26450396763805 free front back
    omega
  · have cap := capacity26506164722119 free front back
    omega
  · have cap := capacity26506164722375 free front back
    omega
  · have cap := capacity26506164722503 free front back
    omega
  · have cap := capacity26506164722567 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3674
