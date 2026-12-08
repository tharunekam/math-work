import AdjacentEightKernel
import Adj3200001X3220000P297
import Adj3200001X3220000P298

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216331 : List Entry := [⟨2,14,4,10344785101177⟩,⟨3,2,3,10344785101559⟩,⟨11,9,5,10344785101513⟩,⟨27,6,8,10344785101139⟩,⟨2,8,14,10344784959413⟩,⟨3,15,2,10344785100953⟩,⟨11,18,7,10344785098819⟩,⟨27,11,9,10344785100343⟩]
private theorem at3216331 : Packed 3216331 :=
  packed_of_table table3216331 (by decide +kernel) ⟨p10344785101177,p10344785101559,p10344785101513,p10344785101139,p10344784959413,p10344785100953,p10344785098819,p10344785100343,True.intro⟩ (by decide +kernel)

theorem span3216331 {m : ℕ} (lo : 3216331 ≤ m) (hi : m < 3216337) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216331
  · simpa only [same] using at3216331
  · exact False.elim (no_prime_in_gap (start:=3216332) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216337 : List Entry := [⟨2,10,5,10344823697491⟩,⟨3,19,6,10344823693327⟩,⟨11,12,7,10344823697267⟩,⟨27,14,9,10344823696063⟩,⟨2,11,4,10344823697473⟩,⟨3,9,11,10344823689617⟩,⟨11,16,3,10344823696589⟩,⟨27,21,14,10344823544521⟩]
private theorem at3216337 : Packed 3216337 :=
  packed_of_table table3216337 (by decide +kernel) ⟨p10344823697491,p10344823693327,p10344823697267,p10344823696063,p10344823697473,p10344823689617,p10344823696589,p10344823544521,True.intro⟩ (by decide +kernel)

theorem span3216337 {m : ℕ} (lo : 3216337 ≤ m) (hi : m < 3216341) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216337
  · simpa only [same] using at3216337
  · exact False.elim (no_prime_in_gap (start:=3216338) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216341 : List Entry := [⟨2,4,2,10344849428279⟩,⟨3,3,4,10344849428273⟩,⟨11,8,3,10344849428267⟩,⟨27,12,8,10344849427723⟩,⟨2,16,10,10344849424271⟩,⟨3,13,6,10344849427987⟩,⟨11,18,11,10344849417787⟩,⟨27,2,9,10344849427151⟩]
private theorem at3216341 : Packed 3216341 :=
  packed_of_table table3216341 (by decide +kernel) ⟨p10344849428279,p10344849428273,p10344849428267,p10344849427723,p10344849424271,p10344849427987,p10344849417787,p10344849427151,True.intro⟩ (by decide +kernel)

theorem span3216341 {m : ℕ} (lo : 3216341 ≤ m) (hi : m < 3216359) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216341
  · simpa only [same] using at3216341
  · exact False.elim (no_prime_in_gap (start:=3216342) (ds:=[2,13,2,3,2,61,2,17,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216359 : List Entry := [⟨2,8,5,10344965216837⟩,⟨3,11,6,10344965216731⟩,⟨11,15,4,10344965216273⟩,⟨27,5,9,10344965215747⟩,⟨2,7,7,10344965216701⟩,⟨3,14,3,10344965216503⟩,⟨11,24,11,10344965162603⟩,⟨27,18,10,10344965211299⟩]
private theorem at3216359 : Packed 3216359 :=
  packed_of_table table3216359 (by decide +kernel) ⟨p10344965216837,p10344965216731,p10344965216273,p10344965215747,p10344965216701,p10344965216503,p10344965162603,p10344965211299,True.intro⟩ (by decide +kernel)

theorem span3216359 {m : ℕ} (lo : 3216359 ≤ m) (hi : m < 3216403) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216359
  · simpa only [same] using at3216359
  · exact False.elim (no_prime_in_gap (start:=3216360) (ds:=[2,29,2,3,2,5,2,7,2,3,2,71,2,37,2,3,2,19,2,373,2,3,2,17,2,5,2,3,2,11,2,1609,2,3,2,5,2,461,2,3,2,863,2]) (by decide +kernel) (by omega) hi prime)

private def table3216403 : List Entry := [⟨2,7,7,10345248258229⟩,⟨3,3,8,10345248257969⟩,⟨11,12,5,10345248258251⟩,⟨27,11,9,10345248257191⟩,⟨2,4,10,10345248255383⟩,⟨3,15,13,10345248203513⟩,⟨11,10,12,10345248237629⟩,⟨27,9,11,10345248250481⟩]
private theorem at3216403 : Packed 3216403 :=
  packed_of_table table3216403 (by decide +kernel) ⟨p10345248258229,p10345248257969,p10345248258251,p10345248257191,p10345248255383,p10345248203513,p10345248237629,p10345248250481,True.intro⟩ (by decide +kernel)

theorem span3216403 {m : ℕ} (lo : 3216403 ≤ m) (hi : m < 3216407) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216403
  · simpa only [same] using at3216403
  · exact False.elim (no_prime_in_gap (start:=3216404) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216407 : List Entry := [⟨2,7,4,10345273989629⟩,⟨3,12,8,10345273989067⟩,⟨11,10,6,10345273989541⟩,⟨27,13,3,10345273989439⟩,⟨2,25,5,10345273914601⟩,⟨3,15,7,10345273988873⟩,⟨11,2,9,10345273988503⟩,⟨27,6,11,10345273981747⟩]
private theorem at3216407 : Packed 3216407 :=
  packed_of_table table3216407 (by decide +kernel) ⟨p10345273989629,p10345273989067,p10345273989541,p10345273989439,p10345273914601,p10345273988873,p10345273988503,p10345273981747,True.intro⟩ (by decide +kernel)

theorem span3216407 {m : ℕ} (lo : 3216407 ≤ m) (hi : m < 3216413) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216407
  · simpa only [same] using at3216407
  · exact False.elim (no_prime_in_gap (start:=3216408) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216413 : List Entry := [⟨2,2,4,10345312586561⟩,⟨3,9,5,10345312586513⟩,⟨11,7,6,10345312586503⟩,⟨27,6,7,10345312586419⟩,⟨2,8,2,10345312586549⟩,⟨3,19,3,10345312582387⟩,⟨11,15,8,10345312585529⟩,⟨27,14,9,10345312585063⟩]
private theorem at3216413 : Packed 3216413 :=
  packed_of_table table3216413 (by decide +kernel) ⟨p10345312586561,p10345312586513,p10345312586503,p10345312586419,p10345312586549,p10345312582387,p10345312585529,p10345312585063,True.intro⟩ (by decide +kernel)

theorem span3216413 {m : ℕ} (lo : 3216413 ≤ m) (hi : m < 3216431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216413
  · simpa only [same] using at3216413
  · exact False.elim (no_prime_in_gap (start:=3216414) (ds:=[2,5,2,3,2,29,2,13,2,3,2,5,2,677,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216431 : List Entry := [⟨2,7,4,10345428377741⟩,⟨3,9,2,10345428377729⟩,⟨11,3,8,10345428377329⟩,⟨27,6,7,10345428377611⟩,⟨2,8,5,10345428377717⟩,⟨3,11,3,10345428377671⟩,⟨11,13,12,10345428356803⟩,⟨27,19,6,10345428373543⟩]
private theorem at3216431 : Packed 3216431 :=
  packed_of_table table3216431 (by decide +kernel) ⟨p10345428377741,p10345428377729,p10345428377329,p10345428377611,p10345428377717,p10345428377671,p10345428356803,p10345428373543,True.intro⟩ (by decide +kernel)

theorem span3216431 {m : ℕ} (lo : 3216431 ≤ m) (hi : m < 3216449) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216431
  · simpa only [same] using at3216431
  · exact False.elim (no_prime_in_gap (start:=3216432) (ds:=[2,11,2,3,2,7,2,307,2,3,2,43,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216449 : List Entry := [⟨2,8,5,10345544169557⟩,⟨3,2,3,10345544169599⟩,⟨11,9,2,10345544169577⟩,⟨27,7,9,10345544168459⟩,⟨2,5,8,10345544169157⟩,⟨3,18,11,10345544159099⟩,⟨11,12,7,10345544169299⟩,⟨27,21,4,10345544158673⟩]
private theorem at3216449 : Packed 3216449 :=
  packed_of_table table3216449 (by decide +kernel) ⟨p10345544169557,p10345544169599,p10345544169577,p10345544168459,p10345544169157,p10345544159099,p10345544169299,p10345544158673,True.intro⟩ (by decide +kernel)

theorem span3216449 {m : ℕ} (lo : 3216449 ≤ m) (hi : m < 3216457) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216449
  · simpa only [same] using at3216449
  · exact False.elim (no_prime_in_gap (start:=3216450) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216457 : List Entry := [⟨2,8,7,10345595632661⟩,⟨3,6,5,10345595632819⟩,⟨11,10,6,10345595632741⟩,⟨27,12,8,10345595632291⟩,⟨2,4,10,10345595629823⟩,⟨3,21,13,10345595567617⟩,⟨11,17,9,10345595630107⟩,⟨27,13,12,10345595611907⟩]
private theorem at3216457 : Packed 3216457 :=
  packed_of_table table3216457 (by decide +kernel) ⟨p10345595632661,p10345595632819,p10345595632741,p10345595632291,p10345595629823,p10345595567617,p10345595630107,p10345595611907,True.intro⟩ (by decide +kernel)

theorem span3216457 {m : ℕ} (lo : 3216457 ≤ m) (hi : m < 3216487) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216457
  · simpa only [same] using at3216457
  · exact False.elim (no_prime_in_gap (start:=3216458) (ds:=[2,3,2,463,2,149,2,3,2,31,2,61,2,3,2,13,2,5,2,3,2,7,2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
