import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C2929
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity14851384554727 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14851384554727) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34501480680305 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14851384554733 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14851384554733) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34518928984945 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14982404124110 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14982404124110) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35120014691185 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity22074890500279 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 22074890500279) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34299743054705 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23240183612877 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23240183612877) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35128906615665 19
    [[25, 39], [26, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23240447854029 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23240447854029) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34570527312753 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23240451982797 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23240451982797) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34570531507057 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity23240452047309 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 23240452047309) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34589854665585 19
    [[26, 43]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437457375899 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437457375899) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34463421565809 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437457560503 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437457560503) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34162174110577 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity26437457633947 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 26437457633947) (back : RightContains s 2929) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34463421598577 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 2929 21 [14851384554727, 14851384554733, 14982404124110, 22074890500279, 23240183612877, 23240447854029, 23240451982797, 23240452047309, 26437457375899, 26437457560503, 26437457633947])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 2929)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity14851384554727 free front back
    omega
  · have cap := capacity14851384554733 free front back
    omega
  · have cap := capacity14982404124110 free front back
    omega
  · have cap := capacity22074890500279 free front back
    omega
  · have cap := capacity23240183612877 free front back
    omega
  · have cap := capacity23240447854029 free front back
    omega
  · have cap := capacity23240451982797 free front back
    omega
  · have cap := capacity23240452047309 free front back
    omega
  · have cap := capacity26437457375899 free front back
    omega
  · have cap := capacity26437457560503 free front back
    omega
  · have cap := capacity26437457633947 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C2929
