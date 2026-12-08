import AdjacentEightKernel
import Adj3200001X3220000P264
import Adj3200001X3220000P265

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210413 : List Entry := [⟨2,2,4,10306751630561⟩,⟨3,9,2,10306751630537⟩,⟨11,12,7,10306751630267⟩,⟨27,18,5,10306751627987⟩,⟨2,22,8,10306751612419⟩,⟨3,11,3,10306751630479⟩,⟨11,17,9,10306751627827⟩,⟨27,3,10,10306751627569⟩]
private theorem at3210413 : Packed 3210413 :=
  packed_of_table table3210413 (by decide +kernel) ⟨p10306751630561,p10306751630537,p10306751630267,p10306751627987,p10306751612419,p10306751630479,p10306751627827,p10306751627569,True.intro⟩ (by decide +kernel)

theorem span3210413 {m : ℕ} (lo : 3210413 ≤ m) (hi : m < 3210419) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210413
  · simpa only [same] using at3210413
  · exact False.elim (no_prime_in_gap (start:=3210414) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210419 : List Entry := [⟨2,5,4,10306790155549⟩,⟨3,3,5,10306790155537⟩,⟨11,12,2,10306790155427⟩,⟨27,7,6,10306790155511⟩,⟨2,10,13,10306790101219⟩,⟨3,14,3,10306790155183⟩,⟨11,13,12,10306790134603⟩,⟨27,6,7,10306790155411⟩]
private theorem at3210419 : Packed 3210419 :=
  packed_of_table table3210419 (by decide +kernel) ⟨p10306790155549,p10306790155537,p10306790155427,p10306790155511,p10306790101219,p10306790155183,p10306790134603,p10306790155411,True.intro⟩ (by decide +kernel)

theorem span3210419 {m : ℕ} (lo : 3210419 ≤ m) (hi : m < 3210457) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210419
  · simpa only [same] using at3210419
  · exact False.elim (no_prime_in_gap (start:=3210420) (ds:=[2,443,2,3,2,5,2,11,2,3,2,7,2,17,2,3,2,757,2,67,2,3,2,113,2,5,2,3,2,11,2,349,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210457 : List Entry := [⟨2,5,4,10307034148837⟩,⟨3,14,3,10307034148471⟩,⟨11,3,8,10307034148417⟩,⟨27,21,11,10307034130009⟩,⟨2,16,2,10307034147863⟩,⟨3,17,6,10307034147191⟩,⟨11,2,9,10307034147703⟩,⟨27,26,15,10307033655383⟩]
private theorem at3210457 : Packed 3210457 :=
  packed_of_table table3210457 (by decide +kernel) ⟨p10307034148837,p10307034148471,p10307034148417,p10307034130009,p10307034147863,p10307034147191,p10307034147703,p10307033655383,True.intro⟩ (by decide +kernel)

theorem span3210457 {m : ℕ} (lo : 3210457 ≤ m) (hi : m < 3210463) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210457
  · simpa only [same] using at3210457
  · exact False.elim (no_prime_in_gap (start:=3210458) (ds:=[2,3,2,227,2]) (by decide +kernel) (by omega) hi prime)

private def table3210463 : List Entry := [⟨2,14,8,10307072673553⟩,⟨3,5,6,10307072674303⟩,⟨11,15,4,10307072673761⟩,⟨27,13,3,10307072674159⟩,⟨2,16,2,10307072673383⟩,⟨3,3,7,10307072674201⟩,⟨11,7,9,10307072673211⟩,⟨27,6,11,10307072666467⟩]
private theorem at3210463 : Packed 3210463 :=
  packed_of_table table3210463 (by decide +kernel) ⟨p10307072673553,p10307072674303,p10307072673761,p10307072674159,p10307072673383,p10307072674201,p10307072673211,p10307072666467,True.intro⟩ (by decide +kernel)

theorem span3210463 {m : ℕ} (lo : 3210463 ≤ m) (hi : m < 3210469) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210463
  · simpa only [same] using at3210463
  · exact False.elim (no_prime_in_gap (start:=3210464) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3210469 : List Entry := [⟨2,19,8,10307111195341⟩,⟨3,6,4,10307111199947⟩,⟨11,8,6,10307111199887⟩,⟨27,5,9,10307111198827⟩,⟨2,2,11,10307111192041⟩,⟨3,13,3,10307111199727⟩,⟨11,15,7,10307111199193⟩,⟨27,3,10,10307111196961⟩]
private theorem at3210469 : Packed 3210469 :=
  packed_of_table table3210469 (by decide +kernel) ⟨p10307111195341,p10307111199947,p10307111199887,p10307111198827,p10307111192041,p10307111199727,p10307111199193,p10307111196961,True.intro⟩ (by decide +kernel)

theorem span3210469 {m : ℕ} (lo : 3210469 ≤ m) (hi : m < 3210479) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210469
  · simpa only [same] using at3210469
  · exact False.elim (no_prime_in_gap (start:=3210470) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210479 : List Entry := [⟨2,8,5,10307175409397⟩,⟨3,15,10,10307175405809⟩,⟨11,9,4,10307175409409⟩,⟨27,13,6,10307175409171⟩,⟨2,10,8,10307175408947⟩,⟨3,19,3,10307175405259⟩,⟨11,18,2,10307175406867⟩,⟨27,5,9,10307175408307⟩]
private theorem at3210479 : Packed 3210479 :=
  packed_of_table table3210479 (by decide +kernel) ⟨p10307175409397,p10307175405809,p10307175409409,p10307175409171,p10307175408947,p10307175405259,p10307175406867,p10307175408307,True.intro⟩ (by decide +kernel)

theorem span3210479 {m : ℕ} (lo : 3210479 ≤ m) (hi : m < 3210511) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210479
  · simpa only [same] using at3210479
  · exact False.elim (no_prime_in_gap (start:=3210480) (ds:=[2,79,2,3,2,5,2,7,2,3,2,61,2,11,2,3,2,89,2,643,2,3,2,29,2,5,2,3,2,43,2]) (by decide +kernel) (by omega) hi prime)

private def table3210511 : List Entry := [⟨2,25,7,10307380805929⟩,⟨3,6,4,10307380881107⟩,⟨11,9,5,10307380881073⟩,⟨27,5,6,10307380881079⟩,⟨2,23,14,10307380710337⟩,⟨3,14,9,10307380879591⟩,⟨11,15,2,10307380880521⟩,⟨27,18,11,10307380870643⟩]
private theorem at3210511 : Packed 3210511 :=
  packed_of_table table3210511 (by decide +kernel) ⟨p10307380805929,p10307380881107,p10307380881073,p10307380881079,p10307380710337,p10307380879591,p10307380880521,p10307380870643,True.intro⟩ (by decide +kernel)

theorem span3210511 {m : ℕ} (lo : 3210511 ≤ m) (hi : m < 3210517) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210511
  · simpa only [same] using at3210511
  · exact False.elim (no_prime_in_gap (start:=3210512) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210517 : List Entry := [⟨2,4,2,10307419407287⟩,⟨3,15,5,10307419406657⟩,⟨11,2,9,10307419406143⟩,⟨27,11,6,10307419407163⟩,⟨2,7,4,10307419407269⟩,⟨3,17,3,10307419405691⟩,⟨11,18,7,10307419404547⟩,⟨27,13,12,10307419386347⟩]
private theorem at3210517 : Packed 3210517 :=
  packed_of_table table3210517 (by decide +kernel) ⟨p10307419407287,p10307419406657,p10307419406143,p10307419407163,p10307419407269,p10307419405691,p10307419404547,p10307419386347,True.intro⟩ (by decide +kernel)

theorem span3210517 {m : ℕ} (lo : 3210517 ≤ m) (hi : m < 3210521) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210517
  · simpa only [same] using at3210517
  · exact False.elim (no_prime_in_gap (start:=3210518) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210521 : List Entry := [⟨2,13,4,10307445091201⟩,⟨3,10,9,10307445090233⟩,⟨11,15,2,10307445090841⟩,⟨27,2,6,10307445091403⟩,⟨2,7,8,10307445090989⟩,⟨3,9,11,10307445083489⟩,⟨11,16,3,10307445090461⟩,⟨27,21,5,10307445080497⟩]
private theorem at3210521 : Packed 3210521 :=
  packed_of_table table3210521 (by decide +kernel) ⟨p10307445091201,p10307445090233,p10307445090841,p10307445091403,p10307445090989,p10307445083489,p10307445090461,p10307445080497,True.intro⟩ (by decide +kernel)

theorem span3210521 {m : ℕ} (lo : 3210521 ≤ m) (hi : m < 3210533) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210521
  · simpa only [same] using at3210521
  · exact False.elim (no_prime_in_gap (start:=3210522) (ds:=[2,47,2,3,2,37,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210533 : List Entry := [⟨2,7,4,10307522144069⟩,⟨3,10,6,10307522143973⟩,⟨11,12,5,10307522143931⟩,⟨27,9,10,10307522141057⟩,⟨2,14,8,10307522143273⟩,⟨3,3,11,10307522136169⟩,⟨11,15,2,10307522143489⟩,⟨27,8,12,10307522123359⟩]
private theorem at3210533 : Packed 3210533 :=
  packed_of_table table3210533 (by decide +kernel) ⟨p10307522144069,p10307522143973,p10307522143931,p10307522141057,p10307522143273,p10307522136169,p10307522143489,p10307522123359,True.intro⟩ (by decide +kernel)

theorem span3210533 {m : ℕ} (lo : 3210533 ≤ m) (hi : m < 3210551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210533
  · simpa only [same] using at3210533
  · exact False.elim (no_prime_in_gap (start:=3210534) (ds:=[2,5,2,3,2,397,2,251,2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
