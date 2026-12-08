import AdjacentEightKernel
import Adj3200001X3220000P303
import Adj3200001X3220000P304

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217367 : List Entry := [⟨2,17,5,10351450411069⟩,⟨3,11,6,10351450412539⟩,⟨11,15,8,10351450411649⟩,⟨27,13,9,10351450411327⟩,⟨2,20,7,10351450405757⟩,⟨3,18,11,10351450402187⟩,⟨11,2,12,10351450391963⟩,⟨27,21,2,10351450401769⟩]
private theorem at3217367 : Packed 3217367 :=
  packed_of_table table3217367 (by decide +kernel) ⟨p10351450411069,p10351450412539,p10351450411649,p10351450411327,p10351450405757,p10351450402187,p10351450391963,p10351450401769,True.intro⟩ (by decide +kernel)

theorem span3217367 {m : ℕ} (lo : 3217367 ≤ m) (hi : m < 3217381) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217367
  · simpa only [same] using at3217367
  · exact False.elim (no_prime_in_gap (start:=3217368) (ds:=[2,17,2,3,2,1301,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3217381 : List Entry := [⟨2,4,2,10351540499159⟩,⟨3,3,5,10351540499137⟩,⟨11,6,8,10351540498723⟩,⟨27,2,6,10351540499123⟩,⟨2,14,4,10351540498777⟩,⟨3,9,7,10351540498961⟩,⟨11,7,9,10351540498003⟩,⟨27,13,3,10351540498951⟩]
private theorem at3217381 : Packed 3217381 :=
  packed_of_table table3217381 (by decide +kernel) ⟨p10351540499159,p10351540499137,p10351540498723,p10351540499123,p10351540498777,p10351540498961,p10351540498003,p10351540498951,True.intro⟩ (by decide +kernel)

theorem span3217381 {m : ℕ} (lo : 3217381 ≤ m) (hi : m < 3217391) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217381
  · simpa only [same] using at3217381
  · exact False.elim (no_prime_in_gap (start:=3217382) (ds:=[2,3,2,5,2,463,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217391 : List Entry := [⟨2,7,7,10351604846701⟩,⟨3,13,6,10351604846587⟩,⟨11,12,2,10351604846747⟩,⟨27,18,5,10351604844299⟩,⟨2,14,4,10351604846497⟩,⟨3,17,9,10351604844131⟩,⟨11,3,8,10351604846449⟩,⟨27,19,12,10351604821991⟩]
private theorem at3217391 : Packed 3217391 :=
  packed_of_table table3217391 (by decide +kernel) ⟨p10351604846701,p10351604846587,p10351604846747,p10351604844299,p10351604846497,p10351604844131,p10351604846449,p10351604821991,True.intro⟩ (by decide +kernel)

theorem span3217391 {m : ℕ} (lo : 3217391 ≤ m) (hi : m < 3217399) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217391
  · simpa only [same] using at3217391
  · exact False.elim (no_prime_in_gap (start:=3217392) (ds:=[2,41,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3217399 : List Entry := [⟨2,5,4,10351656325189⟩,⟨3,3,5,10351656325177⟩,⟨11,10,6,10351656325093⟩,⟨27,6,7,10351656325051⟩,⟨2,4,11,10351656317279⟩,⟨3,18,2,10351656322619⟩,⟨11,15,8,10351656324161⟩,⟨27,2,9,10351656324071⟩]
private theorem at3217399 : Packed 3217399 :=
  packed_of_table table3217399 (by decide +kernel) ⟨p10351656325189,p10351656325177,p10351656325093,p10351656325051,p10351656317279,p10351656322619,p10351656324161,p10351656324071,True.intro⟩ (by decide +kernel)

theorem span3217399 {m : ℕ} (lo : 3217399 ≤ m) (hi : m < 3217421) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217399
  · simpa only [same] using at3217399
  · exact False.elim (no_prime_in_gap (start:=3217400) (ds:=[2,3,2,7,2,5,2,3,2,13,2,103,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217421 : List Entry := [⟨2,10,2,10351797891187⟩,⟨3,19,6,10351797886999⟩,⟨11,16,3,10351797890261⟩,⟨27,13,9,10351797889879⟩,⟨2,20,11,10351797876557⟩,⟨3,21,7,10351797880129⟩,⟨11,18,8,10351797888227⟩,⟨27,9,10,10351797888209⟩]
private theorem at3217421 : Packed 3217421 :=
  packed_of_table table3217421 (by decide +kernel) ⟨p10351797891187,p10351797886999,p10351797890261,p10351797889879,p10351797876557,p10351797880129,p10351797888227,p10351797888209,True.intro⟩ (by decide +kernel)

theorem span3217421 {m : ℕ} (lo : 3217421 ≤ m) (hi : m < 3217429) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217421
  · simpa only [same] using at3217421
  · exact False.elim (no_prime_in_gap (start:=3217422) (ds:=[2,11,2,3,2,283,2]) (by decide +kernel) (by omega) hi prime)

private def table3217429 : List Entry := [⟨2,2,4,10351849370033⟩,⟨3,3,5,10351849370017⟩,⟨11,15,7,10351849369273⟩,⟨27,5,6,10351849369999⟩,⟨2,8,2,10351849370021⟩,⟨3,11,3,10351849369951⟩,⟨11,24,11,10351849315763⟩,⟨27,7,9,10351849368899⟩]
private theorem at3217429 : Packed 3217429 :=
  packed_of_table table3217429 (by decide +kernel) ⟨p10351849370033,p10351849370017,p10351849369273,p10351849369999,p10351849370021,p10351849369951,p10351849315763,p10351849368899,True.intro⟩ (by decide +kernel)

theorem span3217429 {m : ℕ} (lo : 3217429 ≤ m) (hi : m < 3217453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217429
  · simpa only [same] using at3217429
  · exact False.elim (no_prime_in_gap (start:=3217430) (ds:=[2,3,2,79,2,5,2,3,2,89,2,19,2,3,2,5,2,23,2,3,2,1103,2]) (by decide +kernel) (by omega) hi prime)

private def table3217453 : List Entry := [⟨2,4,2,10352003807207⟩,⟨3,9,5,10352003807153⟩,⟨11,7,6,10352003807143⟩,⟨27,10,3,10352003807177⟩,⟨2,2,8,10352003806769⟩,⟨3,12,4,10352003807059⟩,⟨11,13,12,10352003786251⟩,⟨27,6,10,10352003804203⟩]
private theorem at3217453 : Packed 3217453 :=
  packed_of_table table3217453 (by decide +kernel) ⟨p10352003807207,p10352003807153,p10352003807143,p10352003807177,p10352003806769,p10352003807059,p10352003786251,p10352003804203,True.intro⟩ (by decide +kernel)

theorem span3217453 {m : ℕ} (lo : 3217453 ≤ m) (hi : m < 3217477) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217453
  · simpa only [same] using at3217453
  · exact False.elim (no_prime_in_gap (start:=3217454) (ds:=[2,3,2,163,2,7,2,3,2,29,2,5,2,3,2,631,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3217477 : List Entry := [⟨2,7,10,10352158242493⟩,⟨3,5,3,10352158245523⟩,⟨11,9,4,10352158245497⟩,⟨27,2,6,10352158245491⟩,⟨2,19,8,10352158240909⟩,⟨3,11,9,10352158244287⟩,⟨11,18,5,10352158242931⟩,⟨27,6,11,10352158237627⟩]
private theorem at3217477 : Packed 3217477 :=
  packed_of_table table3217477 (by decide +kernel) ⟨p10352158242493,p10352158245523,p10352158245497,p10352158245491,p10352158240909,p10352158244287,p10352158242931,p10352158237627,True.intro⟩ (by decide +kernel)

theorem span3217477 {m : ℕ} (lo : 3217477 ≤ m) (hi : m < 3217481) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217477
  · simpa only [same] using at3217477
  · exact False.elim (no_prime_in_gap (start:=3217478) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217481 : List Entry := [⟨2,7,7,10352183985181⟩,⟨3,14,3,10352183984983⟩,⟨11,9,5,10352183985313⟩,⟨27,5,9,10352183984227⟩,⟨2,10,8,10352183984867⟩,⟨3,6,10,10352183982331⟩,⟨11,15,2,10352183984761⟩,⟨27,17,6,10352183983727⟩]
private theorem at3217481 : Packed 3217481 :=
  packed_of_table table3217481 (by decide +kernel) ⟨p10352183985181,p10352183984983,p10352183985313,p10352183984227,p10352183984867,p10352183982331,p10352183984761,p10352183983727,True.intro⟩ (by decide +kernel)

theorem span3217481 {m : ℕ} (lo : 3217481 ≤ m) (hi : m < 3217519) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217481
  · simpa only [same] using at3217481
  · exact False.elim (no_prime_in_gap (start:=3217482) (ds:=[2,37,2,3,2,7,2,11,2,3,2,23,2,5,2,3,2,821,2,7,2,3,2,5,2,71,2,3,2,11,2,13,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3217519 : List Entry := [⟨2,2,4,10352428515353⟩,⟨3,7,3,10352428515347⟩,⟨11,15,2,10352428514761⟩,⟨27,6,7,10352428515211⟩,⟨2,16,10,10352428511351⟩,⟨3,5,12,10352428494623⟩,⟨11,12,13,10352428460939⟩,⟨27,11,9,10352428514143⟩]
private theorem at3217519 : Packed 3217519 :=
  packed_of_table table3217519 (by decide +kernel) ⟨p10352428515353,p10352428515347,p10352428514761,p10352428515211,p10352428511351,p10352428494623,p10352428460939,p10352428514143,True.intro⟩ (by decide +kernel)

theorem span3217519 {m : ℕ} (lo : 3217519 ≤ m) (hi : m < 3217537) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217519
  · simpa only [same] using at3217519
  · exact False.elim (no_prime_in_gap (start:=3217520) (ds:=[2,3,2,491,2,5,2,3,2,7,2,647,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
