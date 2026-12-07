import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3723
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity15534590543671 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15534590543671) (back : RightContains s 3723) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34637837504139 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15534590543675 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15534590543675) (back : RightContains s 3723) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34912715411083 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15534590547511 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15534590547511) (back : RightContains s 3723) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34638374375051 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15534590547515 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15534590547515) (back : RightContains s 3723) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34917547249291 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3723 21 [15534590543671, 15534590543675, 15534590547511, 15534590547515])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3723)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have cap := capacity15534590543671 free front back
    omega
  · have cap := capacity15534590543675 free front back
    omega
  · have cap := capacity15534590547511 free front back
    omega
  · have cap := capacity15534590547515 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3723
