import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3800
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity6350145700711 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 6350145700711) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35110298783448 19
    [[16, 21], [17, 31], [23, 40], [22, 33, 44], [35, 37, 39, 41], [30, 34, 38, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity12442042198199 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 12442042198199) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34717831270104 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14314800999709 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14314800999709) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34668976017112 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14588336842094 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14588336842094) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34935267266264 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15138361050990 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15138361050990) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34832757296856 19
    [[21, 33]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity16225364109787 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 16225364109787) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34912715411160 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity16225498319323 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 16225498319323) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34911675223768 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity16225624206650 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 16225624206650) (back : RightContains s 3800) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35005191425752 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3800 21 [6350145700711, 12442042198199, 14314800999709, 14588336842094, 15138361050990, 16225364109787, 16225498319323, 16225624206650])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3800)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity6350145700711 free front back
    omega
  · have cap := capacity12442042198199 free front back
    omega
  · have cap := capacity14314800999709 free front back
    omega
  · have cap := capacity14588336842094 free front back
    omega
  · have cap := capacity15138361050990 free front back
    omega
  · have cap := capacity16225364109787 free front back
    omega
  · have cap := capacity16225498319323 free front back
    omega
  · have cap := capacity16225624206650 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3800
