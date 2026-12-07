import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3676
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity1206568846007 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 1206568846007) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34647504326236 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity3506546213815 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 3506546213815) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34649113103964 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17716405721659 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17716405721659) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34909498478172 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity17907253961179 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 17907253961179) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34379669769820 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity24327691966183 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 24327691966183) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34118148034140 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25427170039527 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25427170039527) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34118147509852 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity25427203592935 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 25427203592935) (back : RightContains s 3676) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34118147509852 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3676 21 [1206568846007, 3506546213815, 17716405721659, 17907253961179, 24327691966183, 25427170039527, 25427203592935])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3676)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity1206568846007 free front back
    omega
  · have cap := capacity3506546213815 free front back
    omega
  · have cap := capacity17716405721659 free front back
    omega
  · have cap := capacity17907253961179 free front back
    omega
  · have cap := capacity24327691966183 free front back
    omega
  · have cap := capacity25427170039527 free front back
    omega
  · have cap := capacity25427203592935 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3676
