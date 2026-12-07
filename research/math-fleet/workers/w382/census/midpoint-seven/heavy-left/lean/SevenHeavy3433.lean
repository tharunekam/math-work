import MidpointPacking

namespace Erdos142Interval90.SevenHeavy.C3433
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem capacity27163727321751 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 27163727321751) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35154449927529 19
    [[23, 35]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity27163727321755 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 27163727321755) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35154986798441 19
    [[23, 35], [36, 37, 38, 39]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity27163727321757 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 27163727321757) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35154449927529 19
    [[23, 35]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257549526 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257549526) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34673270984041 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257742231 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257742231) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34157891685737 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257746071 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257746071) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34192234646889 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257746311 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257746311) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34157874908521 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257746326 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257746326) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34707764940137 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28603257807574 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28603257807574) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 34673287761257 19
    [] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem capacity28793642277047 {s : Nat → Bool} (free : Free s 90)
    (front : Contains s 45 28793642277047) (back : RightContains s 3433) :
    count s 45 45 ≤ 19 := by
  exact MidpointPacking.upper free (by decide) front back 35163610549609 19
    [[23, 35], [18, 38], [25, 42], [29, 33, 37, 41], [32, 36, 40, 44]] [] (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)

theorem excluded (coverage : Alternatives 3433 21 [27163727321751, 27163727321755, 27163727321757, 28603257549526, 28603257742231, 28603257746071, 28603257746311, 28603257746326, 28603257807574, 28793642277047])
    {s : Nat → Bool} (free : Free s 90) (back : RightContains s 3433)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨word, member, front⟩ := coverage free back left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cap := capacity27163727321751 free front back
    omega
  · have cap := capacity27163727321755 free front back
    omega
  · have cap := capacity27163727321757 free front back
    omega
  · have cap := capacity28603257549526 free front back
    omega
  · have cap := capacity28603257742231 free front back
    omega
  · have cap := capacity28603257746071 free front back
    omega
  · have cap := capacity28603257746311 free front back
    omega
  · have cap := capacity28603257746326 free front back
    omega
  · have cap := capacity28603257807574 free front back
    omega
  · have cap := capacity28793642277047 free front back
    omega

#print axioms excluded
end Erdos142Interval90.SevenHeavy.C3433
