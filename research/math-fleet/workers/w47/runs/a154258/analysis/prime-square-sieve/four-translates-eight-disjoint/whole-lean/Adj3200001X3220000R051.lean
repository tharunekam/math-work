import AdjacentEightKernel
import Adj3200001X3220000P246
import Adj3200001X3220000P247

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207361 : List Entry := [⟨2,10,5,10287164584243⟩,⟨3,13,3,10287164584087⟩,⟨11,12,2,10287164584187⟩,⟨27,5,9,10287164583187⟩,⟨2,14,4,10287164583937⟩,⟨3,3,10,10287164581297⟩,⟨11,9,7,10287164584129⟩,⟨27,6,11,10287164576419⟩]
private theorem at3207361 : Packed 3207361 :=
  packed_of_table table3207361 (by decide +kernel) ⟨p10287164584243,p10287164584087,p10287164584187,p10287164583187,p10287164583937,p10287164581297,p10287164584129,p10287164576419,True.intro⟩ (by decide +kernel)

theorem span3207361 {m : ℕ} (lo : 3207361 ≤ m) (hi : m < 3207367) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207361
  · simpa only [same] using at3207361
  · exact False.elim (no_prime_in_gap (start:=3207362) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207367 : List Entry := [⟨2,2,4,10287203072681⟩,⟨3,11,6,10287203072539⟩,⟨11,10,9,10287203071489⟩,⟨27,9,7,10287203072513⟩,⟨2,7,2,10287203072677⟩,⟨3,19,3,10287203068507⟩,⟨11,18,5,10287203070091⟩,⟨27,3,8,10287203072273⟩]
private theorem at3207367 : Packed 3207367 :=
  packed_of_table table3207367 (by decide +kernel) ⟨p10287203072681,p10287203072539,p10287203071489,p10287203072513,p10287203072677,p10287203068507,p10287203070091,p10287203072273,True.intro⟩ (by decide +kernel)

theorem span3207367 {m : ℕ} (lo : 3207367 ≤ m) (hi : m < 3207377) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207367
  · simpa only [same] using at3207367
  · exact False.elim (no_prime_in_gap (start:=3207368) (ds:=[2,3,2,19,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207377 : List Entry := [⟨2,11,4,10287267220033⟩,⟨3,3,7,10287267219961⟩,⟨11,9,10,10287267217081⟩,⟨27,2,6,10287267220091⟩,⟨2,20,5,10287267213341⟩,⟨3,18,13,10287267163259⟩,⟨11,13,12,10287267199171⟩,⟨27,6,8,10287267219707⟩]
private theorem at3207377 : Packed 3207377 :=
  packed_of_table table3207377 (by decide +kernel) ⟨p10287267220033,p10287267219961,p10287267217081,p10287267220091,p10287267213341,p10287267163259,p10287267199171,p10287267219707,True.intro⟩ (by decide +kernel)

theorem span3207377 {m : ℕ} (lo : 3207377 ≤ m) (hi : m < 3207397) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207377
  · simpa only [same] using at3207377
  · exact False.elim (no_prime_in_gap (start:=3207378) (ds:=[2,7,2,3,2,277,2,5,2,3,2,41,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207397 : List Entry := [⟨2,4,5,10287395515583⟩,⟨3,11,3,10287395515519⟩,⟨11,12,7,10287395515307⟩,⟨27,5,6,10287395515567⟩,⟨2,13,8,10287395514937⟩,⟨3,21,4,10287395504657⟩,⟨11,24,2,10287395469251⟩,⟨27,7,9,10287395514467⟩]
private theorem at3207397 : Packed 3207397 :=
  packed_of_table table3207397 (by decide +kernel) ⟨p10287395515583,p10287395515519,p10287395515307,p10287395515567,p10287395514937,p10287395504657,p10287395469251,p10287395514467,True.intro⟩ (by decide +kernel)

theorem span3207397 {m : ℕ} (lo : 3207397 ≤ m) (hi : m < 3207431) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207397
  · simpa only [same] using at3207397
  · exact False.elim (no_prime_in_gap (start:=3207398) (ds:=[2,3,2,53,2,1061,2,3,2,7,2,19,2,3,2,11,2,5,2,3,2,23,2,7,2,3,2,5,2,373,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207431 : List Entry := [⟨2,5,4,10287613619749⟩,⟨3,9,7,10287613619561⟩,⟨11,10,3,10287613619713⟩,⟨27,21,5,10287613608817⟩,⟨2,8,10,10287613616717⟩,⟨3,14,9,10287613618231⟩,⟨11,2,6,10287613619707⟩,⟨27,22,12,10287613581341⟩]
private theorem at3207431 : Packed 3207431 :=
  packed_of_table table3207431 (by decide +kernel) ⟨p10287613619749,p10287613619561,p10287613619713,p10287613608817,p10287613616717,p10287613618231,p10287613619707,p10287613581341,True.intro⟩ (by decide +kernel)

theorem span3207431 {m : ℕ} (lo : 3207431 ≤ m) (hi : m < 3207433) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207431
  · simpa only [same] using at3207431
  · exact False.elim (no_prime_in_gap (start:=3207432) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207433 : List Entry := [⟨2,2,4,10287626449481⟩,⟨3,17,6,10287626447831⟩,⟨11,3,8,10287626449057⟩,⟨27,13,3,10287626449279⟩,⟨2,8,7,10287626449301⟩,⟨3,18,2,10287626446907⟩,⟨11,15,11,10287626440969⟩,⟨27,14,12,10287626428403⟩]
private theorem at3207433 : Packed 3207433 :=
  packed_of_table table3207433 (by decide +kernel) ⟨p10287626449481,p10287626447831,p10287626449057,p10287626449279,p10287626449301,p10287626446907,p10287626440969,p10287626428403,True.intro⟩ (by decide +kernel)

theorem span3207433 {m : ℕ} (lo : 3207433 ≤ m) (hi : m < 3207437) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207433
  · simpa only [same] using at3207433
  · exact False.elim (no_prime_in_gap (start:=3207434) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207437 : List Entry := [⟨2,10,5,10287652108891⟩,⟨3,3,8,10287652108529⟩,⟨11,2,9,10287652107823⟩,⟨27,5,6,10287652108927⟩,⟨2,8,7,10287652108781⟩,⟨3,17,3,10287652107371⟩,⟨11,18,13,10287652052107⟩,⟨27,12,4,10287652108843⟩]
private theorem at3207437 : Packed 3207437 :=
  packed_of_table table3207437 (by decide +kernel) ⟨p10287652108891,p10287652108529,p10287652107823,p10287652108927,p10287652108781,p10287652107371,p10287652052107,p10287652108843,True.intro⟩ (by decide +kernel)

theorem span3207437 {m : ℕ} (lo : 3207437 ≤ m) (hi : m < 3207439) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207437
  · simpa only [same] using at3207437
  · exact False.elim (no_prime_in_gap (start:=3207438) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207439 : List Entry := [⟨2,2,7,10287664938553⟩,⟨3,3,8,10287664938281⟩,⟨11,15,4,10287664938113⟩,⟨27,7,9,10287664937579⟩,⟨2,10,10,10287664935643⟩,⟨3,19,6,10287664934479⟩,⟨11,18,5,10287664936123⟩,⟨27,21,2,10287664927801⟩]
private theorem at3207439 : Packed 3207439 :=
  packed_of_table table3207439 (by decide +kernel) ⟨p10287664938553,p10287664938281,p10287664938113,p10287664937579,p10287664935643,p10287664934479,p10287664936123,p10287664927801,True.intro⟩ (by decide +kernel)

theorem span3207439 {m : ℕ} (lo : 3207439 ≤ m) (hi : m < 3207443) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207439
  · simpa only [same] using at3207439
  · exact False.elim (no_prime_in_gap (start:=3207440) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207443 : List Entry := [⟨2,8,7,10287690598061⟩,⟨3,6,5,10287690598219⟩,⟨11,2,9,10287690597103⟩,⟨27,3,10,10287690595249⟩,⟨2,7,8,10287690597797⟩,⟨3,10,3,10287690598193⟩,⟨11,13,12,10287690577291⟩,⟨27,19,6,10287690594031⟩]
private theorem at3207443 : Packed 3207443 :=
  packed_of_table table3207443 (by decide +kernel) ⟨p10287690598061,p10287690598219,p10287690597103,p10287690595249,p10287690597797,p10287690598193,p10287690577291,p10287690594031,True.intro⟩ (by decide +kernel)

theorem span3207443 {m : ℕ} (lo : 3207443 ≤ m) (hi : m < 3207461) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207443
  · simpa only [same] using at3207443
  · exact False.elim (no_prime_in_gap (start:=3207444) (ds:=[2,5,2,3,2,7,2,13,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207461 : List Entry := [⟨2,7,4,10287806066501⟩,⟨3,13,6,10287806066227⟩,⟨11,8,3,10287806066507⟩,⟨27,24,8,10287806019739⟩,⟨2,10,5,10287806066443⟩,⟨3,5,9,10287806065363⟩,⟨11,15,2,10287806065921⟩,⟨27,3,13,10287806012257⟩]
private theorem at3207461 : Packed 3207461 :=
  packed_of_table table3207461 (by decide +kernel) ⟨p10287806066501,p10287806066227,p10287806066507,p10287806019739,p10287806066443,p10287806065363,p10287806065921,p10287806012257,True.intro⟩ (by decide +kernel)

theorem span3207461 {m : ℕ} (lo : 3207461 ≤ m) (hi : m < 3207473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207461
  · simpa only [same] using at3207461
  · exact False.elim (no_prime_in_gap (start:=3207462) (ds:=[2,7,2,3,2,193,2,241,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
