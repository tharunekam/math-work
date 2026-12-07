import MidpointPacking

namespace Erdos142Interval90.MidpointEight.C3534
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity4429957360919 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4429957360919) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34704411856334 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4719565321757 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4719565321757) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34463367171534 19
    [[23, 36]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472270791 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472270791) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34370610007502 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472368091 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472368091) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34359872851406 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472368955 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472368955) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34428592328142 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472369003 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472369003) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34362024529358 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472369099 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472369099) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34362020335054 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472398811 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472398811) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34364167556558 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity4791472399819 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 4791472399819) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34366315040206 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity6081895663335 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 6081895663335) (back : RightContains s 3534) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35151891533262 19
    [[17, 28], [35, 36, 37, 38], [39, 40, 41, 42]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (covered : Alternatives 3534 20 [4429957360919, 4719565321757, 4791472270791, 4791472368091, 4791472368955, 4791472369003, 4791472369099, 4791472398811, 4791472399819, 6081895663335])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3534)
    (left : 20 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := covered free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have bound := capacity4429957360919 free front back
    omega
  · have bound := capacity4719565321757 free front back
    omega
  · have bound := capacity4791472270791 free front back
    omega
  · have bound := capacity4791472368091 free front back
    omega
  · have bound := capacity4791472368955 free front back
    omega
  · have bound := capacity4791472369003 free front back
    omega
  · have bound := capacity4791472369099 free front back
    omega
  · have bound := capacity4791472398811 free front back
    omega
  · have bound := capacity4791472399819 free front back
    omega
  · have bound := capacity6081895663335 free front back
    omega

#print axioms excluded
end Erdos142Interval90.MidpointEight.C3534
