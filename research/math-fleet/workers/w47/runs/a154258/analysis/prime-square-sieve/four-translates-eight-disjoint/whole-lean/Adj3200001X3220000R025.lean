import AdjacentEightKernel
import Adj3200001X3220000P225

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203461 : List Entry := [⟨2,5,4,10262162378509⟩,⟨3,2,6,10262162378459⟩,⟨11,9,7,10262162378329⟩,⟨27,22,3,10262162360833⟩,⟨2,8,5,10262162378477⟩,⟨3,11,9,10262162377279⟩,⟨11,15,2,10262162377921⟩,⟨27,4,12,10262162357809⟩]
private theorem at3203461 : Packed 3203461 :=
  packed_of_table table3203461 (by decide +kernel) ⟨p10262162378509,p10262162378459,p10262162378329,p10262162360833,p10262162378477,p10262162377279,p10262162377921,p10262162357809,True.intro⟩ (by decide +kernel)

theorem span3203461 {m : ℕ} (lo : 3203461 ≤ m) (hi : m < 3203467) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203461
  · simpa only [same] using at3203461
  · exact False.elim (no_prime_in_gap (start:=3203462) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203467 : List Entry := [⟨2,8,7,10262200819901⟩,⟨3,6,5,10262200820059⟩,⟨11,10,9,10262200818889⟩,⟨27,11,6,10262200819963⟩,⟨2,16,2,10262200819103⟩,⟨3,18,11,10262200809587⟩,⟨11,20,3,10262200813331⟩,⟨27,14,12,10262200799003⟩]
private theorem at3203467 : Packed 3203467 :=
  packed_of_table table3203467 (by decide +kernel) ⟨p10262200819901,p10262200820059,p10262200818889,p10262200819963,p10262200819103,p10262200809587,p10262200813331,p10262200799003,True.intro⟩ (by decide +kernel)

theorem span3203467 {m : ℕ} (lo : 3203467 ≤ m) (hi : m < 3203477) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203467
  · simpa only [same] using at3203467
  · exact False.elim (no_prime_in_gap (start:=3203468) (ds:=[2,3,2,67,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203477 : List Entry := [⟨2,7,8,10262264889077⟩,⟨3,5,6,10262264889463⟩,⟨11,9,7,10262264889337⟩,⟨27,12,4,10262264889403⟩,⟨2,28,11,10262264563799⟩,⟨3,15,10,10262264885897⟩,⟨11,18,5,10262264886931⟩,⟨27,2,9,10262264888399⟩]
private theorem at3203477 : Packed 3203477 :=
  packed_of_table table3203477 (by decide +kernel) ⟨p10262264889077,p10262264889463,p10262264889337,p10262264889403,p10262264563799,p10262264885897,p10262264886931,p10262264888399,True.intro⟩ (by decide +kernel)

theorem span3203477 {m : ℕ} (lo : 3203477 ≤ m) (hi : m < 3203483) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203477
  · simpa only [same] using at3203477
  · exact False.elim (no_prime_in_gap (start:=3203478) (ds:=[2,53,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203483 : List Entry := [⟨2,2,7,10262303331121⟩,⟨3,11,6,10262303331139⟩,⟨11,13,12,10262303310331⟩,⟨27,15,10,10262303327681⟩,⟨2,4,11,10262303323367⟩,⟨3,17,9,10262303328539⟩,⟨11,24,5,10262303284907⟩,⟨27,19,3,10262303327131⟩]
private theorem at3203483 : Packed 3203483 :=
  packed_of_table table3203483 (by decide +kernel) ⟨p10262303331121,p10262303331139,p10262303310331,p10262303327681,p10262303323367,p10262303328539,p10262303284907,p10262303327131,True.intro⟩ (by decide +kernel)

theorem span3203483 {m : ℕ} (lo : 3203483 ≤ m) (hi : m < 3203503) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203483
  · simpa only [same] using at3203483
  · exact False.elim (no_prime_in_gap (start:=3203484) (ds:=[2,5,2,3,2,461,2,271,2,3,2,5,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3203503 : List Entry := [⟨2,5,4,10262431470997⟩,⟨3,9,5,10262431470953⟩,⟨11,15,2,10262431470409⟩,⟨27,11,6,10262431470883⟩,⟨2,8,7,10262431470821⟩,⟨3,19,3,10262431466827⟩,⟨11,12,10,10262431467851⟩,⟨27,14,9,10262431469503⟩]
private theorem at3203503 : Packed 3203503 :=
  packed_of_table table3203503 (by decide +kernel) ⟨p10262431470997,p10262431470953,p10262431470409,p10262431470883,p10262431470821,p10262431466827,p10262431467851,p10262431469503,True.intro⟩ (by decide +kernel)

theorem span3203503 {m : ℕ} (lo : 3203503 ≤ m) (hi : m < 3203507) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203503
  · simpa only [same] using at3203503
  · exact False.elim (no_prime_in_gap (start:=3203504) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203507 : List Entry := [⟨2,7,7,10262457098869⟩,⟨3,2,3,10262457099047⟩,⟨11,12,5,10262457098891⟩,⟨27,6,8,10262457098627⟩,⟨2,4,11,10262457091127⟩,⟨3,15,10,10262457095417⟩,⟨11,8,9,10262457097883⟩,⟨27,18,2,10262457096491⟩]
private theorem at3203507 : Packed 3203507 :=
  packed_of_table table3203507 (by decide +kernel) ⟨p10262457098869,p10262457099047,p10262457098891,p10262457098627,p10262457091127,p10262457095417,p10262457097883,p10262457096491,True.intro⟩ (by decide +kernel)

theorem span3203507 {m : ℕ} (lo : 3203507 ≤ m) (hi : m < 3203527) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203507
  · simpa only [same] using at3203507
  · exact False.elim (no_prime_in_gap (start:=3203508) (ds:=[2,23,2,3,2,251,2,5,2,3,2,11,2,269,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203527 : List Entry := [⟨2,2,7,10262585239561⟩,⟨3,15,5,10262585239097⟩,⟨11,9,10,10262585236681⟩,⟨27,12,4,10262585239603⟩,⟨2,16,11,10262585230823⟩,⟨3,19,3,10262585235547⟩,⟨11,23,6,10262585211019⟩,⟨27,6,8,10262585239307⟩]
private theorem at3203527 : Packed 3203527 :=
  packed_of_table table3203527 (by decide +kernel) ⟨p10262585239561,p10262585239097,p10262585236681,p10262585239603,p10262585230823,p10262585235547,p10262585211019,p10262585239307,True.intro⟩ (by decide +kernel)

theorem span3203527 {m : ℕ} (lo : 3203527 ≤ m) (hi : m < 3203539) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203527
  · simpa only [same] using at3203527
  · exact False.elim (no_prime_in_gap (start:=3203528) (ds:=[2,3,2,17,2,19,2,3,2,61,2]) (by decide +kernel) (by omega) hi prime)

private def table3203539 : List Entry := [⟨2,5,4,10262662124509⟩,⟨3,12,8,10262662123939⟩,⟨11,2,6,10262662124467⟩,⟨27,15,2,10262662123937⟩,⟨2,16,7,10262662123367⟩,⟨3,21,5,10262662113553⟩,⟨11,9,10,10262662121473⟩,⟨27,11,9,10262662123303⟩]
private theorem at3203539 : Packed 3203539 :=
  packed_of_table table3203539 (by decide +kernel) ⟨p10262662124509,p10262662123939,p10262662124467,p10262662123937,p10262662123367,p10262662113553,p10262662121473,p10262662123303,True.intro⟩ (by decide +kernel)

theorem span3203539 {m : ℕ} (lo : 3203539 ≤ m) (hi : m < 3203549) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203539
  · simpa only [same] using at3203539
  · exact False.elim (no_prime_in_gap (start:=3203540) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203549 : List Entry := [⟨2,7,8,10262726194949⟩,⟨3,9,7,10262726195201⟩,⟨11,15,2,10262726194801⟩,⟨27,11,9,10262726194183⟩,⟨2,16,10,10262726191391⟩,⟨3,14,3,10262726195023⟩,⟨11,31,12,10262724828407⟩,⟨27,17,6,10262726193767⟩]
private theorem at3203549 : Packed 3203549 :=
  packed_of_table table3203549 (by decide +kernel) ⟨p10262726194949,p10262726195201,p10262726194801,p10262726194183,p10262726191391,p10262726195023,p10262724828407,p10262726193767,True.intro⟩ (by decide +kernel)

theorem span3203549 {m : ℕ} (lo : 3203549 ≤ m) (hi : m < 3203569) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203549
  · simpa only [same] using at3203549
  · exact False.elim (no_prime_in_gap (start:=3203550) (ds:=[2,13,2,3,2,5,2,7,2,3,2,167,2,11,2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)

private def table3203569 : List Entry := [⟨2,10,2,10262854337707⟩,⟨3,6,5,10262854337731⟩,⟨11,16,3,10262854336781⟩,⟨27,5,9,10262854336627⟩,⟨2,20,7,10262854330829⟩,⟨3,19,6,10262854333519⟩,⟨11,9,13,10262854283449⟩,⟨27,21,10,10262854323817⟩]
private theorem at3203569 : Packed 3203569 :=
  packed_of_table table3203569 (by decide +kernel) ⟨p10262854337707,p10262854337731,p10262854336781,p10262854336627,p10262854330829,p10262854333519,p10262854283449,p10262854323817,True.intro⟩ (by decide +kernel)

theorem span3203569 {m : ℕ} (lo : 3203569 ≤ m) (hi : m < 3203573) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203569
  · simpa only [same] using at3203569
  · exact False.elim (no_prime_in_gap (start:=3203570) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
