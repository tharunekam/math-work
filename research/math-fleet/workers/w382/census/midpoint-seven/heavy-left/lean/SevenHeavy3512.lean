import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3512
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity7085136069559 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7085136069559) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34843496811960 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7562951181239 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7562951181239) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34711959244216 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity7981875861223 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 7981875861223) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34841043144120 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity11547887028027 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 11547887028027) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34411851025848 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity12647431165499 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 12647431165499) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34411825335736 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity12656013481703 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 12656013481703) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34121378172344 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity14855319176119 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 14855319176119) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34982653463992 19
    [[17, 23]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15946798388893 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15946798388893) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34673270984120 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15958574126006 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15958574126006) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34843192724920 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15958842540983 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15958842540983) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34153850473912 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15958842544823 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15958842544823) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34188210212280 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15958842545063 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15958842545063) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34155997957560 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity15958842545078 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 15958842545078) (back : RightContains s 3512) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34703606287800 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3512 21 [7085136069559, 7562951181239, 7981875861223, 11547887028027, 12647431165499, 12656013481703, 14855319176119, 15946798388893, 15958574126006, 15958842540983, 15958842544823, 15958842545063, 15958842545078])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3512)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity7085136069559 free front back
    omega
  · have cap := capacity7562951181239 free front back
    omega
  · have cap := capacity7981875861223 free front back
    omega
  · have cap := capacity11547887028027 free front back
    omega
  · have cap := capacity12647431165499 free front back
    omega
  · have cap := capacity12656013481703 free front back
    omega
  · have cap := capacity14855319176119 free front back
    omega
  · have cap := capacity15946798388893 free front back
    omega
  · have cap := capacity15958574126006 free front back
    omega
  · have cap := capacity15958842540983 free front back
    omega
  · have cap := capacity15958842544823 free front back
    omega
  · have cap := capacity15958842545063 free front back
    omega
  · have cap := capacity15958842545078 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3512
