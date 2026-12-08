import AdjacentEightKernel
import Adj3200001X3220000P219
import Adj3200001X3220000P220

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202369 : List Entry := [⟨2,13,8,10255167211489⟩,⟨3,12,4,10255167212011⟩,⟨11,15,5,10255167211537⟩,⟨27,2,6,10255167212123⟩,⟨2,20,7,10255167205229⟩,⟨3,19,12,10255167187247⟩,⟨11,26,15,10255166718679⟩,⟨27,7,9,10255167211019⟩]
private theorem at3202369 : Packed 3202369 :=
  packed_of_table table3202369 (by decide +kernel) ⟨p10255167211489,p10255167212011,p10255167211537,p10255167212123,p10255167205229,p10255167187247,p10255166718679,p10255167211019,True.intro⟩ (by decide +kernel)

theorem span3202369 {m : ℕ} (lo : 3202369 ≤ m) (hi : m < 3202379) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202369
  · simpa only [same] using at3202369
  · exact False.elim (no_prime_in_gap (start:=3202370) (ds:=[2,3,2,103,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202379 : List Entry := [⟨2,8,7,10255231259453⟩,⟨3,6,4,10255231259627⟩,⟨11,9,5,10255231259593⟩,⟨27,10,6,10255231259549⟩,⟨2,17,10,10255231255021⟩,⟨3,11,3,10255231259551⟩,⟨11,5,12,10255231238911⟩,⟨27,18,2,10255231257083⟩]
private theorem at3202379 : Packed 3202379 :=
  packed_of_table table3202379 (by decide +kernel) ⟨p10255231259453,p10255231259627,p10255231259593,p10255231259549,p10255231255021,p10255231259551,p10255231238911,p10255231257083,True.intro⟩ (by decide +kernel)

theorem span3202379 {m : ℕ} (lo : 3202379 ≤ m) (hi : m < 3202391) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202379
  · simpa only [same] using at3202379
  · exact False.elim (no_prime_in_gap (start:=3202380) (ds:=[2,7,2,3,2,5,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202391 : List Entry := [⟨2,2,4,10255308116873⟩,⟨3,13,6,10255308116587⟩,⟨11,12,2,10255308116747⟩,⟨27,15,7,10255308116129⟩,⟨2,5,8,10255308116437⟩,⟨3,14,3,10255308116503⟩,⟨11,9,13,10255308062569⟩,⟨27,10,9,10255308115697⟩]
private theorem at3202391 : Packed 3202391 :=
  packed_of_table table3202391 (by decide +kernel) ⟨p10255308116873,p10255308116587,p10255308116747,p10255308116129,p10255308116437,p10255308116503,p10255308062569,p10255308115697,True.intro⟩ (by decide +kernel)

theorem span3202391 {m : ℕ} (lo : 3202391 ≤ m) (hi : m < 3202411) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202391
  · simpa only [same] using at3202391
  · exact False.elim (no_prime_in_gap (start:=3202392) (ds:=[2,19,2,3,2,11,2,67,2,3,2,107,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3202411 : List Entry := [⟨2,5,4,10255436212909⟩,⟨3,15,5,10255436212289⟩,⟨11,16,3,10255436211941⟩,⟨27,7,6,10255436212871⟩,⟨2,8,7,10255436212733⟩,⟨3,21,2,10255436201977⟩,⟨11,10,9,10255436211721⟩,⟨27,11,12,10255436192123⟩]
private theorem at3202411 : Packed 3202411 :=
  packed_of_table table3202411 (by decide +kernel) ⟨p10255436212909,p10255436212289,p10255436211941,p10255436212871,p10255436212733,p10255436201977,p10255436211721,p10255436192123,True.intro⟩ (by decide +kernel)

theorem span3202411 {m : ℕ} (lo : 3202411 ≤ m) (hi : m < 3202429) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202411
  · simpa only [same] using at3202411
  · exact False.elim (no_prime_in_gap (start:=3202412) (ds:=[2,3,2,5,2,419,2,3,2,139,2,7,2,3,2,829,2]) (by decide +kernel) (by omega) hi prime)

private def table3202429 : List Entry := [⟨2,2,7,10255551499873⟩,⟨3,3,8,10255551499601⟩,⟨11,7,9,10255551498883⟩,⟨27,15,10,10255551496433⟩,⟨2,16,5,10255551499031⟩,⟨3,19,3,10255551495859⟩,⟨11,25,15,10255551052927⟩,⟨27,21,2,10255551489121⟩]
private theorem at3202429 : Packed 3202429 :=
  packed_of_table table3202429 (by decide +kernel) ⟨p10255551499873,p10255551499601,p10255551498883,p10255551496433,p10255551499031,p10255551495859,p10255551052927,p10255551489121,True.intro⟩ (by decide +kernel)

theorem span3202429 {m : ℕ} (lo : 3202429 ≤ m) (hi : m < 3202453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202429
  · simpa only [same] using at3202429
  · exact False.elim (no_prime_in_gap (start:=3202430) (ds:=[2,3,2,13,2,5,2,3,2,47,2,11,2,3,2,5,2,443,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3202453 : List Entry := [⟨2,4,2,10255705217207⟩,⟨3,15,10,10255705213577⟩,⟨11,9,5,10255705217161⟩,⟨27,6,8,10255705216787⟩,⟨2,7,13,10255705162909⟩,⟨3,19,6,10255705212967⟩,⟨11,20,3,10255705210451⟩,⟨27,21,7,10255705206121⟩]
private theorem at3202453 : Packed 3202453 :=
  packed_of_table table3202453 (by decide +kernel) ⟨p10255705217207,p10255705213577,p10255705217161,p10255705216787,p10255705162909,p10255705212967,p10255705210451,p10255705206121,True.intro⟩ (by decide +kernel)

theorem span3202453 {m : ℕ} (lo : 3202453 ≤ m) (hi : m < 3202471) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202453
  · simpa only [same] using at3202453
  · exact False.elim (no_prime_in_gap (start:=3202454) (ds:=[2,3,2,149,2,13,2,3,2,11,2,5,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3202471 : List Entry := [⟨2,8,5,10255820505797⟩,⟨3,7,6,10255820505767⟩,⟨11,3,8,10255820505409⟩,⟨27,2,9,10255820504711⟩,⟨2,16,7,10255820504687⟩,⟨3,13,3,10255820505607⟩,⟨11,15,4,10255820505233⟩,⟨27,21,11,10255820487001⟩]
private theorem at3202471 : Packed 3202471 :=
  packed_of_table table3202471 (by decide +kernel) ⟨p10255820505797,p10255820505767,p10255820505409,p10255820504711,p10255820504687,p10255820505607,p10255820505233,p10255820487001,True.intro⟩ (by decide +kernel)

theorem span3202471 {m : ℕ} (lo : 3202471 ≤ m) (hi : m < 3202481) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202471
  · simpa only [same] using at3202471
  · exact False.elim (no_prime_in_gap (start:=3202472) (ds:=[2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202481 : List Entry := [⟨2,10,2,10255884555307⟩,⟨3,13,6,10255884555067⟩,⟨11,9,5,10255884555313⟩,⟨27,22,3,10255884537673⟩,⟨2,17,4,10255884553757⟩,⟨3,19,9,10255884550027⟩,⟨11,18,10,10255884549763⟩,⟨27,27,7,10255884358801⟩]
private theorem at3202481 : Packed 3202481 :=
  packed_of_table table3202481 (by decide +kernel) ⟨p10255884555307,p10255884555067,p10255884555313,p10255884537673,p10255884553757,p10255884550027,p10255884549763,p10255884358801,True.intro⟩ (by decide +kernel)

theorem span3202481 {m : ℕ} (lo : 3202481 ≤ m) (hi : m < 3202483) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202481
  · simpa only [same] using at3202481
  · exact False.elim (no_prime_in_gap (start:=3202482) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202483 : List Entry := [⟨2,7,4,10255897365269⟩,⟨3,9,7,10255897365089⟩,⟨11,15,8,10255897364249⟩,⟨27,5,6,10255897365247⟩,⟨2,17,11,10255897355773⟩,⟨3,6,10,10255897362259⟩,⟨11,25,9,10255897289119⟩,⟨27,21,2,10255897354369⟩]
private theorem at3202483 : Packed 3202483 :=
  packed_of_table table3202483 (by decide +kernel) ⟨p10255897365269,p10255897365089,p10255897364249,p10255897365247,p10255897355773,p10255897362259,p10255897289119,p10255897354369,True.intro⟩ (by decide +kernel)

theorem span3202483 {m : ℕ} (lo : 3202483 ≤ m) (hi : m < 3202501) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202483
  · simpa only [same] using at3202483
  · exact False.elim (no_prime_in_gap (start:=3202484) (ds:=[2,3,2,89,2,179,2,3,2,7,2,5,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3202501 : List Entry := [⟨2,5,4,10256012654989⟩,⟨3,15,5,10256012654369⟩,⟨11,9,7,10256012654809⟩,⟨27,12,8,10256012654443⟩,⟨2,4,11,10256012647079⟩,⟨3,10,9,10256012653793⟩,⟨11,18,10,10256012649403⟩,⟨27,17,3,10256012653427⟩]
private theorem at3202501 : Packed 3202501 :=
  packed_of_table table3202501 (by decide +kernel) ⟨p10256012654989,p10256012654369,p10256012654809,p10256012654443,p10256012647079,p10256012653793,p10256012649403,p10256012653427,True.intro⟩ (by decide +kernel)

theorem span3202501 {m : ℕ} (lo : 3202501 ≤ m) (hi : m < 3202513) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202501
  · simpa only [same] using at3202501
  · exact False.elim (no_prime_in_gap (start:=3202502) (ds:=[2,3,2,5,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
